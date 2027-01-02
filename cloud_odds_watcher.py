# -*- coding: utf-8 -*-
"""
JCZQ Full-Board Event-Driven Cloud Odds Watcher & Root-Cause Investigator (V2.0)
================================================================================
Core Rules (per user specification 2026-12-19):
1. Full-Board Auto-Discovery: Automatically discovers ALL active JCZQ matches on sale from
   China Sporttery / 500.com and pairs them with live Pinnacle (SteamWatch) + DraftKings (ESPN)
   using the complete 350+ club CN_TEAM_ALIASES dictionary.
2. Strictly Silent When Unchanged ("没有调整不用发邮件"):
   - On the first poll of a new day / new match, silently records the opening/morning baseline
     without sending any email.
   - On every 10-minute poll (`--mode auto`), ONLY triggers an email when external sharp odds
     (1X2 devigged probability / price, Asian Handicap line, or Over/Under line) genuinely adjust.
   - Zero static repeat emails, zero fixed-clock spam when external odds have not moved.
3. Automatic 4-Dimensional Root-Cause Investigation ("外盘调整要查一下原因发给我"):
   Whenever external odds adjust on any match, automatically investigates and reports:
   - [Dim 1 · 盘口性质与五维基本面锚定]: Fetches live season + Home/Away records & last-4-match real
     possession/shot stats from ESPN to distinguish "overpriced opener returning to fair value"
     (e.g. Fri007 West Brom lesson) vs "genuine break past fundamental strength".
   - [Dim 2 · 双庄共振与大小球/亚盘联动]: Checks Pinnacle vs DraftKings sync + O/U & AH co-movement.
   - [Dim 3 · 官宣11v11首发对比上轮主力 & ESPN伤停表]: Diffs official starting XI against last round's
     starters (if within T-60 window) or extracts listed injuries/absences.
   - [Dim 4 · 近48h一手权威媒体伤停/发布会快讯 & 竞彩时间差检测]: Multi-query EN + ZH sports news search
     (strictly blocking SEO prediction spam sites) + checks whether China Sporttery lags behind.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.header import Header
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.utils import formataddr, parsedate_to_datetime
import html as html_lib
import json
import math
import os
from pathlib import Path
import re
import smtplib
import ssl
import statistics
from typing import Any, Dict, List, Optional, Sequence, Tuple
import urllib.parse
import xml.etree.ElementTree as ET

import requests

CST = timezone(timedelta(hours=8))
ROOT_DIR = Path(__file__).resolve().parent
CONFIG_PATH = ROOT_DIR / "watch_config.json"
STATE_PATH = ROOT_DIR / "state" / "watch_state.json"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    )
}

SEO_SPAM_BLACKLIST = (
    "mightytips",
    "forebet",
    "footballpredictions",
    "betora",
    "sportsgambler",
    "tufutbolero",
    "tu futbolero",
    "mylineups",
    "tips.gg",
    "starting11",
    "starting 11",
    "betmines",
    "missesnextmatch",
    "betinf",
    "scoresahead",
    "freesupertips",
    "betimate",
    "vitibet",
    "windrawwin",
    "predictz",
    "zulubet",
    "statarea",
    "oddspedia",
    "oddschecker",
    "scores24",
    "squawka",
    "footystats",
    "livescore",
    "flashscore",
    "aiscore",
    "predictions today",
    "sofascore prediction",
    "彩票预测",
    "红单推荐",
    "精准推荐",
)

TEAM_NICKNAMES: Dict[str, Tuple[str, ...]] = {
    "nottingham forest": ("tricky trees", "nottm forest", "forest"),
    "manchester united": ("man utd", "man united", "red devils"),
    "manchester city": ("man city",),
    "tottenham hotspur": ("spurs", "tottenham"),
    "wolverhampton wanderers": ("wolves",),
    "crystal palace": ("palace", "eagles"),
    "brighton & hove albion": ("brighton", "seagulls"),
    "everton": ("toffees",),
    "newcastle united": ("newcastle", "magpies"),
    "west ham united": ("west ham", "hammers"),
    "arsenal": ("gunners",),
    "chelsea": ("blues",),
    "liverpool": ("reds",),
    "fiorentina": ("viola",),
    "atalanta": ("la dea", "bergamaschi"),
    "napoli": ("partenopei", "azzurri"),
    "juventus": ("juve", "bianconeri"),
    "internazionale": ("inter", "nerazzurri"),
    "ac milan": ("milan", "rossoneri"),
    "bologna": ("rossoblu",),
    "torino": ("granata", "il toro"),
    "cagliari": ("isolani",),
    "venezia": ("lagunari",),
    "monza": ("biancorossi",),
    "barcelona": ("barca", "blaugrana"),
    "atletico madrid": ("atletico", "atleti"),
    "atlético madrid": ("atletico", "atleti"),
    "borussia dortmund": ("dortmund", "bvb"),
    "borussia mönchengladbach": ("gladbach", "monchengladbach"),
    "borussia monchengladbach": ("gladbach",),
    "schalke 04": ("schalke", "royal blues"),
    "nec nijmegen": ("nec", "nijmegen"),
    "ado den haag": ("ado", "den haag"),
}

STRONG_SQUAD_CAUSE_RE = re.compile(
    r"\b(?:leave\s+out|left\s+out|excluded\s+from|omitted\s+from|dropped\s+from|"
    r"ruled\s+out|out\s+of\s+(?:the\s+)?squad|sidelined|unavailable|"
    r"miss(?:es|ing)?\s+(?:the\s+|out\s+on\s+)?(?:match|game|clash|trip|visit|tie|fixture|rest|against|vs)|"
    r"suspend(?:ed|sion)|red\s+card|sent\s+off|ban(?:ned)?|"
    r"injur(?:y|ed|ies)|hamstring|knee\s+injur|ankle\s+injur|calf\s+injur|groin|thigh\s+injur|"
    r"shoulder\s+injur|acl|fracture|muscle\s+fatigue|concussion|illness|flu|sick|knock|"
    r"late\s+fitness|fitness\s+test|doubt(?:ful)?\s+(?:for|to\s+face)|"
    r"rested\s+for|rotated\s+out|benched|"
    r"sacked|dismissed|parts?\s+company|caretaker|interim\s+(?:manager|boss|coach|head\s+coach))\b",
    re.I,
)

REAL_RETURN_RE = re.compile(
    r"\b(?:return(?:s|ed|ing)?\s+(?:to\s+(?:the\s+)?(?:squad|starting|xi|line[- ]?up|team|matchday)|from\s+(?:injur|suspend|ban|sideline|illness))|"
    r"back\s+in\s+(?:the\s+)?(?:squad|training|line[- ]?up|starting)|"
    r"fit\s+(?:to\s+(?:start|play|face)|again)|cleared\s+to\s+play|injury\s+boost|passes?\s+fitness\s+test)\b",
    re.I,
)

NON_CAUSE_TITLE_RE = re.compile(
    r"(?:where\s+to\s+watch|how\s+to\s+watch|live\s+stream(?:ing)?|streaming\s+details?|tv\s+channel|"
    r"watch\s+.{0,40}\blive\b|on\s+tv\b|kick[- ]?off\s+time|"
    r"\bpredictions?\b|\bpredicting\b.{0,35}(?:\bxi\b|line[- ]?ups?)|\bbetting\s+tips?\b|\bbest\s+bets?\b|\bbetting\s+picks?\b|"
    r"\bodds\s*(?:,|&|\||and|$)|\bpicks?\s*(?:,|&|\||and|$)|"
    r"\bpreview\s*[\|\-:]|\|\s*preview\b|probable\s+(?:line[- ]?ups?|xi)|possible\s+(?:line[- ]?ups?|xi)|"
    r"predicted\s+(?:line[- ]?ups?|xi|starting)|line[- ]?ups?\s*,\s*predictions?|"
    r"^(?:serie\s+a|la\s+liga|premier\s+league|bundesliga|ligue\s+1)?\s*[:\-]?\s*official\s+line[- ]?ups?\b|"
    r"\bconfirmed\s+line[- ]?ups?\b|\blive\s+score\b|\bscores?\s*[-–]\s*|\bhighlights?\b|\breplay\b|"
    r"\btransfer\s+(?:chase|race|saga|target|bid|talks?|deadline|window|news|rumou?rs?)\b|"
    r"\btalks\s+expected\b|\bconsider(?:s|ing)?\s+[A-Z]\w+\s+after\b|"
    r"\bend(?:s|ing)?\s+chase\b|\bjanuary\s+(?:move|transfer|window|signing)\b|"
    r"\bnews,\s*rumou?rs?\s*(?:and|&)\s*updates?\b|\bmental\s+struggle|\bopens?\s+up\s+on\b|"
    r"\b(?:betting|odds)\s+suspended\b|\bnext\s+[\w\s]{1,25}\bmanager\s+(?:odds|betting)\b|"
    r"\bsearch\s+query\b|电视频道|直播|哪里可以观看|投注技巧|预测阵容|实时比分|转会传闻|谣言和更新|心理斗争)",
    re.I,
)

_TR_CACHE: Dict[str, str] = {}

BOILERPLATE_SENT_RE = re.compile(
    r"(?:scheduled\s+to\s+kick[- ]?off|kick[- ]?off\s+at\s+\d|takes?\s+place\s+at|"
    r"how\s+to\s+watch|where\s+to\s+watch|live\s+on\s+|tv\s+channel|stream(?:ing)?\s+online|"
    r"search\s+query|sign\s+in|subscribe|all\s+rights\s+reserved|copyright|cookie|"
    r"betting\s+sites?|free\s+bets?|promo\s+code|bonus\s+code|gambleaware|"
    r"international\s+break|transfer\s+rumou?rs?|transfer\s+window|january\s+transfer|"
    r"league\s+matchday\s+for|former\s+.{0,30}\bmanager\b.{0,30}\bbrings?\s+his\b|"
    r"will\s+face\s+.{0,40}\bon\s+(?:monday|tuesday|wednesday|thursday|friday|saturday|sunday)\b|"
    r"welcomes?\s+.{0,40}\bto\s+(?:the\s+)?[A-Z])",
    re.I,
)

MONTH_MAP = {
    "jan": 1, "january": 1, "feb": 2, "february": 2, "mar": 3, "march": 3,
    "apr": 4, "april": 4, "may": 5, "jun": 6, "june": 6, "jul": 7, "july": 7,
    "aug": 8, "august": 8, "sep": 9, "sept": 9, "september": 9,
    "oct": 10, "october": 10, "nov": 11, "november": 11, "dec": 12, "december": 12,
}

ESPN_STATUS_ZH = {
    "out": "缺阵",
    "injured": "伤缺",
    "suspended": "停赛",
    "day-to-day": "存疑",
    "questionable": "出战成疑",
    "doubtful": "大概率缺阵",
    "probable": "有望复出",
}

# Chinese league keyword -> (ESPN league slug, SteamWatch path or "")
LEAGUE_ROUTE_MAP: Tuple[Tuple[str, str, str], ...] = (
    ("欧冠", "uefa.champions", "/league/champions-league"),
    ("欧罗巴", "uefa.europa", "/league/europa-league"),
    ("欧联", "uefa.europa", "/league/europa-league"),
    ("欧协", "uefa.europa.conf", "/league/conference-league"),
    ("英超", "eng.1", "/league/premier-league"),
    ("英冠", "eng.2", "/league/championship"),
    ("英甲", "eng.3", ""),
    ("英乙", "eng.4", ""),
    ("英锦", "eng.trophy", ""),
    ("足总杯", "eng.fa", ""),
    ("英联杯", "eng.league_cup", ""),
    ("西甲", "esp.1", "/league/la-liga"),
    ("西乙", "esp.2", ""),
    ("国王杯", "esp.copa_del_rey", ""),
    ("意甲", "ita.1", "/league/serie-a"),
    ("意乙", "ita.2", ""),
    ("意超杯", "ita.super_cup", ""),
    ("意大利超级杯", "ita.super_cup", ""),
    ("西超杯", "esp.super_cup", ""),
    ("德超杯", "ger.super_cup", ""),
    ("法超杯", "fra.super_cup", ""),
    ("社区盾", "eng.charity", ""),
    ("欧超杯", "uefa.super_cup", ""),
    ("希腊杯", "gre.cup", ""),
    ("意杯", "ita.coppa_italia", ""),
    ("意大利杯", "ita.coppa_italia", ""),
    ("德甲", "ger.1", "/league/bundesliga"),
    ("德乙", "ger.2", ""),
    ("德国杯", "ger.dfb_pokal", ""),
    ("法甲", "fra.1", "/league/ligue-1"),
    ("法乙", "fra.2", ""),
    ("法国杯", "fra.coupe_de_france", ""),
    ("荷甲", "ned.1", ""),
    ("荷乙", "ned.2", ""),
    ("荷兰杯", "ned.cup", ""),
    ("荷杯", "ned.cup", ""),
    ("葡超", "por.1", ""),
    ("葡甲", "por.2", ""),
    ("比甲", "bel.1", ""),
    ("比乙", "bel.2", ""),
    ("苏超", "sco.1", ""),
    ("苏冠", "sco.2", ""),
    ("土超", "tur.1", ""),
    ("奥甲", "aut.1", ""),
    ("丹超", "den.1", ""),
    ("挪超", "nor.1", ""),
    ("瑞典超", "swe.1", ""),
    ("瑞超", "swe.1", ""),
    ("瑞士超", "sui.1", ""),
    ("瑞士甲", "sui.2", ""),
    ("希腊超", "gre.1", ""),
    ("罗甲", "rou.1", ""),
    ("波兰甲", "pol.1", ""),
    ("芬超", "fin.1", ""),
    ("沙特", "ksa.1", ""),
    ("美职", "usa.1", ""),
    ("巴甲", "bra.1", ""),
    ("巴西杯", "bra.copa_do_brasil", ""),
    ("解放者杯", "conmebol.libertadores", ""),
    ("南球杯", "conmebol.sudamericana", ""),
    ("阿甲", "arg.1", ""),
    ("墨超", "mex.1", ""),
    ("韩职", "kor.1", ""),
    ("K1", "kor.1", ""),
    ("J1", "jpn.1", ""),
    ("J2", "jpn.2", ""),
    ("日职", "jpn.1", ""),
    ("日乙", "jpn.2", ""),
    ("日联", "jpn.league_cup", ""),
    ("亚冠", "afc.champions", ""),
    ("欧国联", "uefa.nations", "/league/nations-league"),
    ("澳超", "aus.1", ""),
    ("洲际杯", "fifa.intercontinental_cup", ""),
)

# Complete Chinese -> English team keyword map (synced with jczq-model/ext_odds_feeder.py)
CN_TEAM_ALIASES: Dict[str, Tuple[str, ...]] = {
    '利物浦': ('liverpool',),
    '波尔图': ('porto',),
    '多特蒙德': ('dortmund',),
    '国际米兰': ('inter', 'internazionale'),
    '贝蒂斯': ('betis',),
    '科莫': ('como',),
    '埃因霍温': ('psv', 'eindhoven'),
    '马竞': ('atletico', 'atlético'),
    '马德里竞技': ('atletico', 'atlético'),
    '林茨': ('lask', 'linz'),
    '费内巴切': ('fenerbahce', 'fenerbahçe'),
    '朗斯': ('lens',),
    '博德闪耀': ('bodo', 'bodø', 'glimt'),
    '斯图加特': ('stuttgart',),
    '里尔': ('lille',),
    '阿森纳': ('arsenal',),
    '皇马': ('real madrid',),
    '皇家马德里': ('real madrid',),
    '巴萨': ('barcelona',),
    '巴塞罗那': ('barcelona',),
    '曼城': ('manchester city', 'man city'),
    '拜仁': ('bayern',),
    '罗马': ('roma',),
    '里斯本': ('sporting',),
    '那不勒斯': ('napoli',),
    '布鲁日': ('brugge',),
    '维拉': ('aston villa',),
    '巴黎圣曼': ('saint-germain', 'psg'),
    '巴黎圣日耳曼': ('saint-germain', 'psg'),
    '巴黎FC': ('paris fc',),
    '大巴黎': ('saint-germain', 'psg'),
    '曼联': ('manchester united', 'man utd'),
    '莱红牛': ('leipzig',),
    '莱比锡': ('leipzig',),
    '比利亚雷': ('villarreal',),
    '马赛': ('marseille',),
    '塞尔塔': ('celta',),
    '比亚韦': ('jagiellonia', 'bialystok', 'białystok'),
    '乔治罗尼亚': ('jagiellonia', 'bialystok'),
    '水晶宫': ('crystal palace',),
    '安德莱': ('anderlecht',),
    '霍芬海姆': ('hoffenheim',),
    '阿尔克马': (' az ', 'alkmaar'),
    '格风暴': ('sturm', 'graz'),
    '格拉茨': ('sturm', 'graz'),
    'AC米兰': ('milan',),
    '桑德兰': ('sunderland',),
    '里昂': ('lyon',),
    '圣吉联合': ('union', 'gilloise'),
    '勒沃库森': ('leverkusen',),
    '贝西克塔': ('besiktas', 'beşiktaş'),
    '伯恩茅斯': ('bournemouth',),
    '比尔森': ('plzen', 'plzeň'),
    '雷恩': ('rennes', 'rennais'),
    '萨格勒布': ('dinamo zagreb', 'zagreb'),
    '采列': ('celje',),
    '奥林匹亚': ('olympiakos', 'olympiacos'),
    '奥莫尼亚': ('omonia', 'omonoia'),
    '凯尔特人': ('celtic',),
    '奈梅亨': ('nijmegen', ' nec '),
    '弗赖堡': ('freiburg',),
    '帕纳辛纳': ('panathinaikos',),
    '哥本哈根': ('copenhagen', 'københavn'),
    '卢加诺': ('lugano',),
    '赫塔费': ('getafe',),
    '中日德兰': ('midtjylland',),
    '布兰': ('brann',),
    '布拉加': ('braga',),
    '特拉布宗': ('trabzonspor',),
    '亚特兰大': ('atalanta',),
    '本菲卡': ('benfica',),
    '皇家社会': ('real sociedad',),
    '萨尔茨堡': ('salzburg',),
    '布拉格斯巴达': ('sparta prague', 'sparta'),
    '波兹南': ('lech', 'poznan'),
    '费伦茨': ('ferencvaros', 'ferencváros'),
    '圣特赖登': ('truiden', 'truidense'),
    '圣图尔登': ('truiden', 'truidense'),
    '阿贾克斯': ('ajax',),
    '哈茨': ('hearts',),
    '哈伊杜克': ('hajduk',),
    '北西兰': ('nordsjaelland', 'nordsjælland'),
    '奥胡斯': (' agf ', 'aarhus'),
    '特温特': ('twente',),
    '图恩': ('thun',),
    '根特': ('gent',),
    '切尔西': ('chelsea',),
    '热刺': ('tottenham', 'spurs'),
    '埃弗顿': ('everton',),
    '诺丁汉': ('nottingham', 'forest'),
    '西汉姆': ('west ham',),
    '狼队': ('wolverhampton', 'wolves'),
    '伍尔弗汉普顿': ('wolverhampton', 'wolves'),
    '布莱顿': ('brighton',),
    '富勒姆': ('fulham',),
    '布伦特': ('brentford',),
    '纽卡斯尔': ('newcastle united', 'newcastle'),
    '利兹联': ('leeds',),
    '伊普斯': ('ipswich',),
    '莱斯特城': ('leicester',),
    '南安普敦': ('southampton',),
    '南安普顿': ('southampton',),
    '伯恩利': ('burnley',),
    '西布罗姆': ('west brom',),
    '西布朗': ('west brom',),
    '谢菲联': ('sheffield united', 'sheff utd'),
    '谢菲尔德联': ('sheffield united', 'sheff utd'),
    '谢菲尔德星期三': ('sheffield wednesday',),
    '考文垂': ('coventry',),
    '赫尔城': ('hull',),
    '伯明翰': ('birmingham',),
    '米尔沃尔': ('millwall',),
    '查尔顿': ('charlton',),
    '沃特福德': ('watford',),
    '卡迪夫': ('cardiff',),
    '斯旺西': ('swansea',),
    '米堡': ('middlesbrough',),
    '米德尔斯堡': ('middlesbrough',),
    '诺维奇': ('norwich',),
    '布莱克本': ('blackburn',),
    '女王巡游': ('queens park', 'qpr'),
    '女王公园巡游者': ('queens park', 'qpr'),
    '女王公园': ("queen's park", 'queens park', 'qpr'),
    '斯托克城': ('stoke',),
    '德比郡': ('derby',),
    '布里斯托': ('bristol city',),
    '普雷斯顿': ('preston',),
    '朴茨茅斯': ('portsmouth',),
    '普利茅斯': ('plymouth',),
    '牛津联': ('oxford',),
    '卢顿': ('luton',),
    '雷克斯': ('wrexham',),
    '雷克瑟姆': ('wrexham',),
    '博尔顿': ('bolton',),
    '彼得堡联': ('peterborough',),
    '林肯城': ('lincoln city',),
    '巴恩斯利': ('barnsley',),
    '哈德斯': ('huddersfield',),
    '雷丁': ('reading',),
    '维冈': ('wigan',),
    '尤文': ('juventus',),
    '佛罗伦萨': ('fiorentina',),
    '拉齐奥': ('lazio',),
    '博洛尼亚': ('bologna',),
    '乌迪内斯': ('udinese',),
    '卡利亚里': ('cagliari',),
    '威尼斯': ('venezia',),
    '维罗纳': ('verona',),
    '萨索洛': ('sassuolo',),
    '帕尔马': ('parma',),
    '热那亚': ('genoa',),
    '蒙扎': ('monza',),
    '都灵': ('torino',),
    '莱切': ('lecce',),
    '恩波利': ('empoli',),
    '弗洛西诺': ('frosinone',),
    '弗罗西诺内': ('frosinone',),
    '巴勒莫': ('palermo',),
    '克雷莫纳': ('cremonese',),
    '比萨': ('pisa',),
    '桑普': ('sampdoria',),
    '切塞纳': ('cesena',),
    '斯佩齐亚': ('spezia',),
    '奥萨苏纳': ('osasuna',),
    '毕尔巴鄂': ('athletic', 'bilbao'),
    '西班牙人': ('espanyol',),
    '巴列卡诺': ('rayo', 'vallecano'),
    '巴伦西亚': ('valencia',),
    '瓦伦西亚': ('valencia',),
    '塞维利亚': ('sevilla',),
    '马略卡': ('mallorca',),
    '阿拉维斯': ('alaves', 'alavés'),
    '赫罗纳': ('girona',),
    '拉斯帕尔马斯': ('las palmas',),
    '巴利亚多利德': ('valladolid',),
    '莱万特': ('levante',),
    '埃尔切': ('elche',),
    '桑坦德': ('racing santander', 'santander'),
    '拉科': ('deportivo', 'coruna', 'coruña'),
    '马拉加': ('malaga', 'málaga'),
    '阿尔梅里亚': ('almeria', 'almería'),
    '格拉纳达': ('granada',),
    '埃瓦尔': ('eibar',),
    '萨拉戈萨': ('zaragoza',),
    '希洪': ('gijon', 'gijón'),
    '奥维耶多': ('oviedo',),
    '加的斯': ('cadiz', 'cádiz'),
    '莱加内斯': ('leganes', 'leganés'),
    '门兴': ('monchengladbach', 'mönchengladbach', 'gladbach'),
    '法兰克福': ('frankfurt',),
    '奥格斯堡': ('augsburg',),
    '科隆': ('cologne', 'köln', 'koln'),
    '不来梅': ('werder', 'bremen'),
    '不莱梅': ('werder', 'bremen'),
    '柏林联合': ('union berlin',),
    '柏林联': ('union berlin',),
    '美因茨': ('mainz',),
    '沃尔夫斯堡': ('wolfsburg',),
    '狼堡': ('wolfsburg',),
    '圣保利': ('st. pauli', 'st pauli'),
    '柏林赫塔': ('hertha',),
    '波鸿': ('bochum',),
    '海登海姆': ('heidenheim',),
    '基尔': ('holstein kiel', ' kiel '),
    '汉堡': ('hamburger', 'hamburg'),
    '沙尔克': ('schalke',),
    '汉诺威': ('hannover',),
    '帕德博恩': ('paderborn',),
    '埃沃斯堡': ('elversberg',),
    '马格德堡': ('magdeburg',),
    '纽伦堡': ('nurnberg', 'nürnberg'),
    '凯泽斯劳滕': ('kaiserslautern',),
    '比勒费尔德': ('bielefeld',),
    '卡尔斯鲁厄': ('karlsruhe', 'karlsruher'),
    '达姆施塔': ('darmstadt',),
    '菲尔特': ('fürth', 'furth', 'greuther'),
    '不伦瑞克': ('braunschweig',),
    '德累斯顿': ('dresden',),
    '奥斯纳': ('osnabrück', 'osnabruck'),
    '科特布斯': ('cottbus',),
    '摩纳哥': ('monaco',),
    '尼斯': (' nice ', 'ogc nice'),
    '斯特拉斯': ('strasbourg',),
    '布雷斯特': ('brest',),
    '勒阿弗尔': ('le havre', 'havre'),
    '欧塞尔': ('auxerre',),
    '图卢兹': ('toulouse',),
    '南特': ('nantes',),
    '兰斯': ('reims',),
    '蒙彼利埃': ('montpellier',),
    '昂热': ('angers',),
    '圣埃蒂安': ('saint-etienne', 'saint-étienne', 'st etienne'),
    '洛里昂': ('lorient',),
    '梅斯': ('metz',),
    '克莱蒙': ('clermont',),
    '费耶诺德': ('feyenoord',),
    '海伦芬': ('heerenveen',),
    '前进之鹰': ('go ahead',),
    '乌德勒支': ('utrecht',),
    '兹沃勒': ('zwolle', 'pec '),
    '格罗宁根': ('groningen',),
    '威廉二世': ('willem ii',),
    '特尔斯达': ('telstar',),
    'SBV精英': ('excelsior',),
    '福图纳': ('fortuna sittard', 'sittard'),
    '鹿斯巴达': ('sparta rotterdam',),
    '鹿特丹斯巴达': ('sparta rotterdam',),
    '海牙': ('den haag', 'ado '),
    '坎布尔': ('cambuur',),
    '赫拉克勒': ('heracles',),
    '福伦丹': ('volendam',),
    '格拉夫': ('graafschap',),
    '布雷达': ('breda', 'nac '),
    '瓦尔韦克': ('waalwijk', 'rkc'),
    '阿尔梅勒': ('almere',),
    '罗达JC': ('roda',),
    '埃门': ('emmen',),
    '芬洛': ('venlo', 'vvv'),
    '登博思': ('den bosch',),
    '邓伯什': ('den bosch',),
    '多德雷赫特': ('dordrecht',),
    '吉维森特': ('gil vicente',),
    '吉尔维森特': ('gil vicente',),
    '阿罗卡': ('arouca',),
    '卡萨皮亚': ('casa pia',),
    '法马利康': ('famalicao', 'famalicão'),
    '吉马良斯': ('guimaraes', 'guimarães', 'vitoria sc'),
    '圣克拉拉': ('santa clara',),
    '摩雷伦斯': ('moreirense',),
    '埃斯托里尔': ('estoril',),
    '里奥阿维': ('rio ave',),
    '葡国民': ('nacional',),
    '亨克': ('genk',),
    '鲁汶': ('leuven',),
    '标准列日': ('standard liege', 'standard liège', 'standard'),
    '沙勒罗瓦': ('charleroi',),
    '安特卫普': ('antwerp',),
    '流浪者': ('rangers',),
    '阿伯丁': ('aberdeen',),
    '希伯尼安': ('hibernian',),
    '邓迪联': ('dundee united',),
    '巴塞尔': ('basel',),
    '年轻人': ('young boys',),
    '苏黎世': ('zurich', 'zürich'),
    '加拉塔萨': ('galatasaray',),
    '贝红星': ('crvena zvezda', 'red star belgrade'),
    '雅典AEK': ('aek athens', 'aek '),
    '塞萨洛尼基': ('paok',),
    '神户胜利': ('vissel', 'kobe'),
    '清水心跳': ('shimizu',),
    '清水鼓动': ('shimizu',),
    '大阪钢巴': ('gamba', 'gosaka'),
    '东京绿茵': ('tokyo verdy', 'verdy', 'tokyov'),
    '广岛三箭': ('hiroshima', 'sanfrecce'),
    '鹿岛鹿角': ('kashima',),
    '磐田喜悦': ('iwata', 'jubilo'),
    '新潟天鹅': ('niigata', 'albirex'),
    '大阪樱花': ('cerezo', 'cosaka'),
    '町田泽维': ('machida',),
    '柏太阳神': ('kashiwa', 'reysol'),
    '浦和红钻': ('urawa',),
    '川崎前锋': ('kawasaki', 'frontale'),
    '横滨水手': ('marinos', 'fmarinos'),
    '横滨FC': ('yokohama fc', 'yokohamafc'),
    'FC东京': ('fc tokyo', 'fctokyo'),
    '东京FC': ('fc tokyo', 'fctokyo'),
    '名古屋鲸': ('nagoya', 'grampus'),
    '福冈黄蜂': ('fukuoka', 'avispa'),
    '京都': ('kyoto', 'sanga'),
    '湘南海洋': ('shonan', 'bellmare'),
    '冈山绿雉': ('okayama', 'fagiano'),
    '水户蜀葵': ('mito', 'hollyhock'),
    '长崎航海': ('nagasaki', 'v-varen'),
    '千叶市原': ('jef united', 'chiba'),
    '仙台七夕': ('vegalta', 'sendai'),
    '大宫松鼠': ('omiya', 'ardija'),
    '鸟栖砂岩': ('sagan', 'tosu'),
    '札幌冈萨多': ('consadole', 'sapporo'),
    '阿德莱德': ('adelaide',),
    '麦克阿瑟': ('macarthur',),
    '珀斯': ('perth',),
    '墨尔本城': ('melbourne city',),
    '墨胜利': ('melbourne victory',),
    '墨尔本胜利': ('melbourne victory',),
    '纽喷气机': ('newcastle jets',),
    '中央海岸': ('central coast', 'mariners'),
    '布里斯班': ('brisbane', 'roar'),
    '悉尼': ('sydney',),
    '奥克兰': ('auckland',),
    '惠灵顿': ('wellington', 'phoenix'),
    '西悉尼': ('western sydney', 'wanderers'),
    '温哥华': ('vancouver', 'whitecaps'),
    '新英格兰': ('new england', 'revolution'),
    '迈阿密': ('inter miami', 'miami'),
    '圣路易斯': ('st. louis', 'st louis'),
    '洛杉矶FC': ('lafc', 'los angeles fc'),
    '洛杉矶银河': ('la galaxy', 'galaxy'),
    '哥伦布': ('columbus', 'crew'),
    '辛辛那提': ('cincinnati',),
    '西雅图': ('seattle', 'sounders'),
    '纽约红牛': ('new york red bulls', 'ny red bulls'),
    '纽约城': ('new york city', 'nycfc'),
    '奥兰多': ('orlando',),
    '亚特兰大联': ('atlanta united',),
    '休斯敦': ('houston', 'dynamo'),
    '全北现代': ('jeonbuk',),
    '蔚山': ('ulsan',),
    '首尔FC': ('fc seoul',),
    '浦项': ('pohang',),
    '仁川联': ('incheon',),
    '大田': ('daejeon',),
    '江原': ('gangwon',),
    '金泉尚武': ('gimcheon',),
    '济州': ('jeju',),
    '维京': (' viking ', 'viking fk'),
    '利勒斯特': ('lillestrom', 'lillestrøm'),
    '罗森博格': ('rosenborg',),
    '莫尔德': ('molde',),
    '马尔默': ('malmo', 'malmö'),
    '哈马比': ('hammarby',),
    '佐加顿斯': ('djurgarden', 'djurgården'),
    '索尔纳': (' aik ', 'solna'),
    '赫尔辛基': ('hjk', 'helsinki'),
    '库奥皮奥': ('kups', 'kuopio'),
    '弗拉门戈': ('flamengo',),
    '弗鲁米嫩': ('fluminense',),
    '帕梅拉斯': ('palmeiras',),
    '帕尔梅拉斯': ('palmeiras',),
    '博塔弗戈': ('botafogo',),
    '科林蒂安': ('corinthians',),
    '格雷米奥': ('gremio', 'grêmio'),
    '桑托斯': ('santos',),
    '圣保罗': ('sao paulo', 'são paulo'),
    '巴西国际': ('internacional',),
    '米竞技': ('atletico mineiro', 'atlético-mg', 'mineiro'),
    '利雅得新月': ('al-hilal', 'al hilal'),
    '利雅得胜利': ('al-nassr', 'al nassr'),
    '吉达国民': ('al-ahli', 'al ahli'),
    '吉达联合': ('al-ittihad', 'al ittihad'),
    '阿韦利诺': ('avellino',),
    '阿雷佐': ('arezzo',),
    '卡坦扎罗': ('catanzaro',),
    '恩特拉': ('entella',),
    '南蒂罗尔': ('sudtirol', 'südtirol'),
    '安道尔': ('andorra',),
    '卡斯特利翁': ('castellon', 'castellón'),
    '特内里费': ('tenerife',),
    '托卢卡': ('toluca',),
    '蓝十字': ('cruz azul',),
    '瓜达拉哈拉': ('guadalajara', 'chivas'),
    '首尔衣恋': ('seoul e-land', 'e-land'),
    '光州': ('gwangju',),
    '库普斯': ('kups', 'kuopio'),
    '索非亚中央陆军': ('cska sofia', 'cska 1948', 'cska'),
    '索非亚列夫斯基': ('levski',),
    '利勒斯特伦': ('lillestrom', 'lillestrøm'),
    '米亚尔比': ('mjallby', 'mjällby'),
    '帕福斯': ('pafos', 'paphos'),
    '阿拉木图': ('kairat', 'almaty'),
    '克拉约瓦': ('craiova',),
    '阿拉拉特': ('ararat',),
    '红色小鬼': ('red imps', 'lincoln red'),
    '艾斯卡迪斯': ('escaldes',),
    '亚布洛内茨': ('jablonec',),
    '克里特': (' ofi ', 'crete'),
    '托里什恩斯': ('torreense',),
    '巴尼亚卢卡': ('borac', 'banja luka'),
    '里加': ('riga',),
    '布洛涅': ('boulogne',),
    '罗德兹': ('rodez',),
    '甘冈': ('guingamp',),
    '第戎': ('dijon',),
    '拉瓦勒': ('laval',),
    '敦刻尔克': ('dunkerque',),
    '南锡': ('nancy',),
    '阿讷西': ('annecy',),
    '奥斯': (' oss', 'top oss'),
    'FC埃因霍温': ('fc eindhoven',),
    'PSV埃因霍温青年': ('jong psv',),
    '乌德勒支青年': ('jong fc utrecht', 'jong utrecht'),
    '阿尔克马尔青年': ('jong az',),
    '阿贾克斯青年': ('jong ajax',),
    '马斯特里赫特': ('maastricht', 'mvv'),
    '赫拉克勒斯': ('heracles',),
    '格拉夫夏普': ('graafschap',),
    '阿尔梅勒城': ('almere',),
    '卢斯特瑙': ('lustenau',),
    '哈特贝格': ('hartberg',),
    '阿尔瓦塞特': ('albacete',),
    '阿布罗斯': ('arbroath',),
    '帕尔蒂克': ('partick',),
    '维塞乌': ('viseu',),
    '华沙莱吉亚': ('legia',),
    '什切青': ('pogon', 'szczecin'),
    '神户胜利船': ('vissel', 'kobe'),
    '町田泽维亚': ('machida',),
    '京都不死鸟': ('kyoto', 'sanga'),
    '布鲁日NXT': ('club nxt',),
    '科特赖克': ('kortrijk',),
    '本菲卡B队': ('benfica b',),
    '波尔图B队': ('porto b',),
    '皇家社会B队': ('real sociedad b',),
    '布莱克浦': ('blackpool',),
    '伯顿': ('burton',),
    '罗瑟汉姆': ('rotherham',),
    '斯托克波特': ('stockport',),
    '米尔顿凯恩斯': ('milton keynes', 'mk dons'),
    '威科姆': ('wycombe',),
    '唐卡斯特': ('doncaster',),
    '莱顿东方': ('leyton orient',),
    '曼斯菲尔德': ('mansfield',),
    '温布尔登': ('wimbledon',),
    '布拉德福德': ('bradford',),
    '布罗姆利': ('bromley',),
    '诺茨郡': ('notts county',),
    '北安普顿': ('northampton',),
    '埃克塞特': ('exeter',),
    '阿克灵顿': ('accrington',),
    '切斯特菲尔德': ('chesterfield',),
    '吉林汉姆': ('gillingham',),
    '切尔滕汉姆': ('cheltenham',),
    '格里姆斯比': ('grimsby',),
    '巴尼特': ('barnet',),
    '维尔港': ('port vale',),
    '罗奇代尔': ('rochdale',),
    '斯文登': ('swindon',),
    '特兰米尔': ('tranmere',),
    '沃尔索尔': ('walsall',),
    '什鲁斯伯里': ('shrewsbury',),
    '约克城': ('york city', ' york '),
    '克劳利': ('crawley',),
    '纽波特': ('newport',),
    '奥德汉姆': ('oldham',),
    '科尔切斯特': ('colchester',),
    '弗利特伍德': ('fleetwood',),
    '贝内文托': ('benevento',),
    '摩德纳': ('modena',),
    '阿斯科利': ('ascoli',),
    '卡拉拉': ('carrarese',),
    '斯塔比亚': ('juve stabia', 'stabia'),
    '曼托瓦': ('mantova',),
    '维琴察': ('vicenza',),
    '帕多瓦': ('padova',),
    '巴里': (' bari ',),
    '雷吉亚纳': ('reggiana',),
    '萨勒尼塔纳': ('salernitana',),
    '布雷西亚': ('brescia',),
    '奇塔代拉': ('cittadella',),
    '布尔戈斯': ('burgos',),
    '科尔多瓦': ('cordoba', 'córdoba'),
    '米兰德斯': ('mirandes', 'mirandés'),
    '萨瓦德尔': ('sabadell',),
    '休达': ('ceuta',),
    '乌尔姆': (' ulm ', 'ssv ulm'),
    '明斯特': ('münster', 'munster', 'preussen'),
    '雷根斯堡': ('regensburg',),
    '卡昂': ('caen',),
    '巴斯蒂亚': ('bastia',),
    '亚眠': ('amiens',),
    '波城': ('pau fc', ' pau '),
    '格勒诺布尔': ('grenoble',),
    '圣旺红星': ('red star',),
    '特鲁瓦': ('troyes',),
    '勒芒': ('le mans',),
    '海尔蒙德': ('helmond',),
    '阿维卡': ('alverca',),
    '阿马多拉': ('estrela', 'amadora'),
    '圣克拉拉': ('santa clara',),
    '维泽拉': ('vizela',),
    '佩纳菲耶尔': ('penafiel',),
    '沙维什': ('chaves',),
    '马德拉国民': ('nacional',),
    '梅赫伦': ('mechelen',),
    '色格拉': ('cercle',),
    '韦斯特洛': ('westerlo',),
    '登德尔': ('dender',),
    '欧本': ('eupen',),
    '邓迪FC': ('dundee fc', ' dundee '),
    '基尔马诺克': ('kilmarnock',),
    '圣约翰斯通': ('st johnstone', 'st. johnstone'),
    '马瑟韦尔': ('motherwell',),
    '圣米伦': ('st mirren', 'st. mirren'),
    '福尔柯克': ('falkirk',),
    '利文斯顿': ('livingston',),
    '邓弗姆林': ('dunfermline',),
    '艾尔联': ('ayr united', ' ayr '),
    '摩顿': ('morton',),
    '因弗内斯': ('inverness',),
    '草蜢': ('grasshopper',),
    '卢塞恩': ('luzern', 'lucerne'),
    '圣加仑': ('st. gallen', 'st gallen'),
    '洛桑': ('lausanne',),
    '塞尔维特': ('servette',),
    '锡永': ('sion',),
    '温特图尔': ('winterthur',),
    '瓦杜兹': ('vaduz',),
    '阿劳': ('aarau',),
    '贝尔格莱德红星': ('crvena zvezda', 'red star belgrade'),
    'PAOK': ('paok',),
    '阿特罗米托斯': ('atromitos',),
    '沃洛斯': ('volos',),
    '布加勒斯特星': ('fcsb', 'steaua'),
    '克卢日': ('cluj',),
    '法鲁尔': ('farul',),
    '塞普西': ('sepsi',),
    '佩特罗鲁': ('petrolul',),
    '博托沙尼': ('botosani',),
    '斯拉维亚': ('slavia',),
    '布拉迪斯': ('slovan bratislava', 'bratislava'),
    '富山胜利': ('kataller', 'toyama'),
    '山形山神': ('montedio', 'yamagata'),
    '甲府风林': ('ventforet', 'kofu'),
    '德岛漩涡': ('vortis', 'tokushima'),
    '达拉斯': ('fc dallas', 'dallas'),
    '盐湖城': ('salt lake',),
    '明尼苏达': ('minnesota',),
    '波特兰': ('portland', 'timbers'),
    '夏洛特': ('charlotte',),
    '纳什维尔': ('nashville',),
    '费城联合': ('philadelphia',),
    '多伦多': ('toronto',),
    '蒙特利尔': ('montreal', 'montréal'),
    '芝加哥': ('chicago fire',),
    '科罗拉多': ('colorado', 'rapids'),
    '堪萨斯': ('kansas city',),
    '奥斯汀': ('austin',),
    '圣何塞': ('san jose',),
    '圣迭戈': ('san diego',),
    '华盛顿': ('d.c. united', 'dc united'),
    '水原': ('suwon',),
    '安养': ('anyang',),
    '埃夫斯堡': ('elfsborg',),
    '巴竞技': ('athletico paranaense', 'athletico-pr', 'paranaense'),
    '巴伊亚': ('bahia',),
    '克鲁塞罗': ('cruzeiro',),
    '瓦斯科': ('vasco',),
    '福塔雷萨': ('fortaleza',),
    '布拉干蒂诺': ('bragantino',),
}


def devig_power(odds: Sequence[float]) -> List[float]:
    raw = [1.0 / max(float(o), 1.01) for o in odds]
    if sum(raw) <= 1.000001:
        s0 = sum(raw)
        return [r / s0 for r in raw]
    lo, hi = 1.0, 4.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if sum(r ** mid for r in raw) > 1.0:
            lo = mid
        else:
            hi = mid
    k = 0.5 * (lo + hi)
    ps = [r ** k for r in raw]
    s = sum(ps)
    return [p / s for p in ps]


def american_to_decimal(val: Any) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip().upper()
    if not s or s in ("NONE", "N/A", "—", "--"):
        return None
    if s in ("EVEN", "EV"):
        return 2.0
    try:
        v = float(s)
    except ValueError:
        return None
    if abs(v) < 100.0:
        return round(v, 4) if v > 1.01 else None
    return round(1.0 + v / 100.0, 4) if v > 0 else round(1.0 + 100.0 / abs(v), 4)


def parse_cst(dt_str: str) -> Optional[datetime]:
    if not dt_str:
        return None
    # Existing state uses "YYYY-MM-DD HH:MM:SS CST" (fixed UTC+8).
    s = dt_str.strip().removesuffix(" CST")
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.strptime(s, fmt).replace(tzinfo=CST)
        except ValueError:
            continue
    return None


def route_league(cn_league: str) -> Tuple[str, str]:
    lg = (cn_league or "").strip()
    for kw, espn_slug, sw_path in LEAGUE_ROUTE_MAP:
        if kw in lg:
            return espn_slug, sw_path
    return "", ""


def is_youth_team(name: str) -> bool:
    s = (name or "").lower()
    return any(tok in s for tok in ("青年", "预备", "b队", "u21", "u23", "jong ", " ii", "club nxt", " b "))


def cn_matches_en(cn_name: str, en_name: str) -> bool:
    cn = (cn_name or "").strip()
    en_raw = (en_name or "").strip()
    if not cn or not en_raw:
        return False
    if is_youth_team(cn) != is_youth_team(en_raw):
        return False
    en = f" {en_raw.lower()} "
    for kw, aliases in CN_TEAM_ALIASES.items():
        if (kw in cn) or (len(cn) >= 3 and kw.startswith(cn)):
            if any(al.lower() in en for al in aliases):
                return True
    return False


def _fresh_response(response: requests.Response) -> bool:
    """Reject stale HTTP caches. A quote's last *change* may legitimately be much older."""
    if response.status_code != 200:
        return False
    headers = getattr(response, "headers", {})
    try:
        if int(headers.get("Age", 0)) >= 600:
            return False
        if headers.get("Date"):
            age = datetime.now(timezone.utc) - parsedate_to_datetime(headers["Date"])
            if abs(age.total_seconds()) >= 600:
                return False
    except (TypeError, ValueError, OverflowError):
        return False
    return True


def _valid_three(values):
    try:
        odds = [float(v) for v in values]
    except (TypeError, ValueError, OverflowError):
        return None
    if len(odds) == 3 and all(math.isfinite(v) and v > 1 for v in odds):
        return odds
    return None


def _official_prices(market):
    odds = _valid_three([market.get(k) for k in ("h", "d", "a")])
    return [round(x, 2) for x in odds] if odds else None


def _handicap(value):
    # An SP ratio cannot establish whether the line is +1, +2, etc.
    try:
        n = float(value)
        return int(n) if n.is_integer() and n != 0 else None
    except (ValueError, TypeError, OverflowError):
        return None


def _line_label(m):
    return f"{m['rq']:+d}" if m.get("rq") is not None else "待核"


def _selling(m):
    return (str(m.get("sellStatus")) != "0" and str(m.get("isHide")) != "1"
            and all(m.get(key) in (None, "", "Selling") for key in ("matchStatus", "poolStatus")))


def _live_pool(m, code):
    prices = m.get(code) or {}
    if not _selling(prices):
        return {}
    pools = [p for p in (m.get("poolList") or []) if str(p.get("poolCode")).lower() == code]
    if pools and not any(_selling(p) for p in pools):
        return {}
    return prices


def discover_live_jczq_board(
    sess: requests.Session,
    cfg: Dict[str, Any],
    state: Optional[Dict[str, Any]] = None,
) -> Tuple[List[Dict[str, Any]], str]:
    """
    Dynamically fetch ALL active JCZQ matches from Sporttery official gateway (fallback 500.com -> watch_config.json).
    Merges any match-specific notes from watch_config.json if present.
    """
    cfg_overrides = {
        m["jczq_num"]: m for m in (cfg.get("all_slate_matches") or []) if m.get("jczq_num")
    }
    discovered: List[Dict[str, Any]] = []
    source_label = ""
    confirmed_empty = ""

    # 1. Official China Sporttery API
    try:
        sp_url = (
            "https://webapi.sporttery.cn/gateway/uniform/football/"
            "getMatchCalculatorV1.qry?poolCode=had,hhad&channel=c"
        )
        r = sess.get(sp_url, timeout=8)
        if _fresh_response(r):
            data = r.json()
            if str(data.get("errorCode", "0")) != "0" or data.get("success") is False:
                raise ValueError("官方开售表请求未成功")
            value = data.get("value") or {}
            if str((value.get("vtoolsConfig") or {}).get("offLineSaleStatus")) == "0":
                return [], "体彩官网停售"
            groups = value.get("matchInfoList")
            if groups == [] or (groups and all(g.get("subMatchList") == [] for g in groups)):
                return [], "体彩官网空盘"
            rows = [m for g in groups or [] for m in g.get("subMatchList") or []]
            if rows and not any(_selling(m) for m in rows):
                return [], "体彩官网停售"
            for sub in (groups or []):
                for m in (sub.get("subMatchList") or []):
                    code = str(m.get("matchNumStr") or "").strip()
                    if not code or not _selling(m):
                        continue
                    lg = str(m.get("leagueAbbName") or m.get("leagueAllName") or "").strip()
                    home_cn = str(m.get("homeTeamAbbName") or m.get("homeTeamAllName") or "").strip()
                    away_cn = str(m.get("awayTeamAbbName") or m.get("awayTeamAllName") or "").strip()
                    m_date = str(m.get("matchDate") or "").strip()
                    m_time = str(m.get("matchTime") or "").strip()
                    ko_cst = f"{m_date} {m_time[:5]}".strip() if (m_date and m_time) else ""
                    had = _live_pool(m, "had")
                    hhad = _live_pool(m, "hhad")
                    spf = _official_prices(had)
                    rq_val = _handicap(hhad.get("goalLine") or m.get("goalLine"))
                    rqspf = _official_prices(hhad) if rq_val is not None else None
                    espn_slug, sw_path = route_league(lg)
                    ov = cfg_overrides.get(code) or {}
                    discovered.append(
                        {
                            "jczq_num": code,
                            "league": lg or ov.get("league", ""),
                            "espn_slug": ov.get("espn_slug") or espn_slug,
                            "steamwatch_path": ov.get("steamwatch_path") or sw_path,
                            "kickoff_cst": ko_cst or ov.get("kickoff_cst", ""),
                            "home_cn": home_cn or ov.get("home_cn", ""),
                            "away_cn": away_cn or ov.get("away_cn", ""),
                            "home_en_keywords": ov.get("home_en_keywords") or [],
                            "away_en_keywords": ov.get("away_en_keywords") or [],
                            "rq": rq_val,
                            "jczq_spf": spf,
                            "jczq_rqspf": rqspf,
                            "fundamental_note": ov.get("fundamental_note", ""),
                        }
                    )
            if discovered:
                source_label = "体彩官网实时全盘"
    except Exception:
        discovered.clear()

    # 2. Fallback: 500.com JCZQ live trade board
    if not discovered:
        try:
            r2 = sess.get("https://trade.500.com/jczq/", timeout=8)
            if _fresh_response(r2):
                html = r2.content.decode("gb18030", errors="ignore")
                rows = re.findall(r'<tr[^>]*class="[^"]*bet-tb-tr[^"]*"[^>]*>[\s\S]*?</tr>', html)
                if rows and all('data-isend="1"' in row for row in rows):
                    confirmed_empty = confirmed_empty or "500竞彩空盘"
                for row in rows:
                    is_end = re.search(r'data-isend="([^"]+)"', row)
                    if is_end and is_end.group(1) == "1":
                        continue
                    mnum_m = re.search(r'data-matchnum="([^"]+)"', row)
                    if not mnum_m:
                        continue
                    code = mnum_m.group(1).strip()
                    lg_m = re.search(r'data-simpleleague="([^"]+)"', row)
                    lg = lg_m.group(1).strip() if lg_m else ""
                    ht_m = re.search(r'data-homesxname="([^"]+)"', row)
                    at_m = re.search(r'data-awaysxname="([^"]+)"', row)
                    home_cn = ht_m.group(1).strip() if ht_m else ""
                    away_cn = at_m.group(1).strip() if at_m else ""
                    mdate_m = re.search(r'data-matchdate="([^"]+)"', row)
                    mtime_m = re.search(r'data-matchtime="([^"]+)"', row)
                    ko_cst = f"{mdate_m.group(1) if mdate_m else ''} {mtime_m.group(1) if mtime_m else ''}".strip()
                    rq_m = re.search(r'data-rangqiu="([^"]+)"', row)
                    rq_val = _handicap(rq_m.group(1)) if rq_m else None

                    sp_pairs = re.findall(r'data-type="nspf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                    nmap = dict(sp_pairs)
                    spf = _valid_three([nmap.get(k) for k in ("3", "1", "0")])

                    rq_pairs = re.findall(r'data-type="spf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                    rmap = dict(rq_pairs)
                    rqspf = _valid_three([rmap.get(k) for k in ("3", "1", "0")]) if rq_val is not None else None

                    espn_slug, sw_path = route_league(lg)
                    ov = cfg_overrides.get(code) or {}
                    discovered.append(
                        {
                            "jczq_num": code,
                            "league": lg or ov.get("league", ""),
                            "espn_slug": ov.get("espn_slug") or espn_slug,
                            "steamwatch_path": ov.get("steamwatch_path") or sw_path,
                            "kickoff_cst": ko_cst or ov.get("kickoff_cst", ""),
                            "home_cn": home_cn or ov.get("home_cn", ""),
                            "away_cn": away_cn or ov.get("away_cn", ""),
                            "home_en_keywords": ov.get("home_en_keywords") or [],
                            "away_en_keywords": ov.get("away_en_keywords") or [],
                            "rq": rq_val,
                            "jczq_spf": spf,
                            "jczq_rqspf": rqspf,
                            "fundamental_note": ov.get("fundamental_note", ""),
                        }
                    )
                if discovered:
                    source_label = "500竞彩实时全盘"
        except Exception:
            discovered.clear()

    if not discovered and confirmed_empty:
        return [], confirmed_empty

    # 3. Overseas runner WAF resilience fallback: reuse today's active matches from watch_state.json
    if not discovered and state:
        saved_matches = ((state.get("baseline") or {}).get("matches") or {})
        for code, sm in saved_matches.items():
            lg = sm.get("league", "")
            espn_slug, sw_path = route_league(lg)
            discovered.append(
                {
                    "jczq_num": code,
                    "league": lg,
                    "espn_slug": sm.get("espn_slug") or espn_slug,
                    "steamwatch_path": sw_path,
                    "kickoff_cst": sm.get("kickoff_cst", ""),
                    "home_cn": sm.get("home_cn", ""),
                    "away_cn": sm.get("away_cn", ""),
                    "home_en_keywords": [],
                    "away_en_keywords": [],
                    "rq": None,
                    "jczq_spf": None,
                    "jczq_rqspf": None,
                    "cached_fixture": True,
                    "fundamental_note": "",
                }
            )
        if discovered:
            source_label = "缓存赛程，开售及报价待核"

    # 4. Last-resort fallback: watch_config.json
    if not discovered:
        for ov in (cfg.get("all_slate_matches") or []):
            espn_slug, sw_path = route_league(ov.get("league", ""))
            discovered.append(
                {
                    "jczq_num": ov["jczq_num"],
                    "league": ov.get("league", ""),
                    "espn_slug": ov.get("espn_slug") or espn_slug,
                    "steamwatch_path": ov.get("steamwatch_path") or sw_path,
                    "kickoff_cst": ov.get("kickoff_cst", ""),
                    "home_cn": ov.get("home_cn", ""),
                    "away_cn": ov.get("away_cn", ""),
                    "home_en_keywords": ov.get("home_en_keywords") or [],
                    "away_en_keywords": ov.get("away_en_keywords") or [],
                    "rq": None,
                    "jczq_spf": None,
                    "jczq_rqspf": None,
                    "cached_fixture": True,
                    "fundamental_note": ov.get("fundamental_note", ""),
                }
            )
        source_label = "本地配置兜底"

    # Filter by explicit match_num_prefixes or current CST weekday issue (e.g. only watch 周六* on Saturday)
    explicit_prefixes = [str(p).strip() for p in (cfg.get("match_num_prefixes") or []) if str(p).strip()]
    if explicit_prefixes:
        allowed_prefixes = tuple(explicit_prefixes)
    elif cfg.get("only_current_issue_day", True):
        wk_names = ("周一", "周二", "周三", "周四", "周五", "周六", "周日")
        today_prefix = wk_names[datetime.now(CST).weekday()]
        allowed_prefixes = (today_prefix,)
    else:
        allowed_prefixes = ()

    if allowed_prefixes:
        filtered = [m for m in discovered if str(m.get("jczq_num", "")).startswith(allowed_prefixes)]
        # Safety fallback only if Sporttery hasn't opened today's issue prefix yet
        if filtered or explicit_prefixes:
            discovered = filtered
            source_label = f"{source_label}（仅盯{'/'.join(allowed_prefixes)}当期）"

    # When watching multi-day boards across issue days, drop matches that already kicked off >5 min ago
    now_cst = datetime.now(CST)
    upcoming_only = []
    for m in discovered:
        ko_dt = parse_cst(m.get("kickoff_cst", ""))
        if ko_dt and now_cst >= ko_dt + timedelta(minutes=5):
            continue
        upcoming_only.append(m)
    if not upcoming_only and not source_label.startswith(("体彩官网", "500竞彩")):
        return [], "竞彩数据源不可用"
    return upcoming_only, source_label


def _fetch_one_sw_match(sess: requests.Session, sw_p: str, href: str) -> Optional[Dict[str, Any]]:
    try:
        response = sess.get("https://steamwatch.io" + href, timeout=10)
        if not _fresh_response(response):
            return None
        raw = response.text
        txt = " ".join(html_lib.unescape(re.sub(r"<[^>]+>", " ", raw)).split())
        idx = txt.find("Pinnacle prices, open to now")
        if idx < 0:
            return None
        sec = txt[idx : idx + 600]
        m_1x2 = re.search(
            r"1X2\s+(.+?)\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp\s+"
            r"1X2\s+Draw\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp\s+"
            r"1X2\s+(.+?)\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp",
            sec,
        )
        if not m_1x2:
            return None
        eh, ea = m_1x2.group(1).strip(), m_1x2.group(6).strip()
        open_1x2 = [float(m_1x2.group(2)), float(m_1x2.group(4)), float(m_1x2.group(7))]
        now_1x2 = [float(m_1x2.group(3)), float(m_1x2.group(5)), float(m_1x2.group(8))]

        ah = None
        m_ah = re.search(
            r"Asian handicap\s+.+?\s+([+-]?\d+(?:\.\d+)?)\s+(?:\d+\.\d+|—)\s+(\d+\.\d+).*?"
            r"Asian handicap\s+.+?\s+[+-]?\d+(?:\.\d+)?\s+(?:\d+\.\d+|—)\s+(\d+\.\d+)",
            sec,
        )
        if m_ah:
            ah = [float(m_ah.group(1)), float(m_ah.group(2)), float(m_ah.group(3))]

        ou = None
        m_ou = re.search(
            r"Totals\s+Over\s+(\d+(?:\.\d+)?)\s+(?:\d+\.\d+|—)\s+(\d+\.\d+).*?"
            r"Totals\s+Under\s+\1\s+(?:\d+\.\d+|—)\s+(\d+\.\d+)",
            sec,
        )
        if m_ou:
            ou = [float(m_ou.group(1)), float(m_ou.group(2)), float(m_ou.group(3))]

        return {
            "source": "Pinnacle",
            "sw_path": sw_p,
            "en_home": eh,
            "en_away": ea,
            "open_1x2": open_1x2,
            "now_1x2": now_1x2,
            "ah": ah,
            "ou": ou,
        }
    except Exception:
        return None


def fetch_steamwatch_league_quotes(
    sess: requests.Session,
    sw_paths: Sequence[str],
    all_matches: Sequence[Dict[str, Any]],
) -> List[Dict[str, Any]]:
    quotes: List[Dict[str, Any]] = []
    seen_hrefs = set()
    target_jobs: List[Tuple[str, str]] = []
    unique_paths = sorted(set(p for p in sw_paths if p))
    for sw_p in unique_paths:
        try:
            idx_html = ""
            for _attempt in range(2):
                try:
                    idx_html = sess.get("https://steamwatch.io" + sw_p, timeout=10).text
                    if "/match/" in idx_html:
                        break
                except Exception:
                    continue
            anchors = re.findall(r'<a[^>]*href="(/match/[a-f0-9]{20,40})"[^>]*>([\s\S]*?)</a>', idx_html)
            for href, inner in anchors[:100]:
                if href in seen_hrefs:
                    continue
                label = " ".join(re.sub(r"<[^>]+>", " ", inner).split())
                if " vs " not in label:
                    continue
                lhs, rhs = label.split(" vs ", 1)
                if not any(cn_matches_en(m["home_cn"], lhs) and cn_matches_en(m["away_cn"], rhs) for m in all_matches):
                    continue
                seen_hrefs.add(href)
                target_jobs.append((sw_p, href))
        except Exception:
            continue

    if target_jobs:
        with ThreadPoolExecutor(max_workers=8) as ex:
            futs = [ex.submit(_fetch_one_sw_match, sess, sp, hr) for sp, hr in target_jobs]
            for f in futs:
                q = f.result()
                if q:
                    quotes.append(q)
    return quotes


def _fetch_one_espn_board(sess: requests.Session, slug: str, dt: str) -> List[Dict[str, Any]]:
    board_quotes: List[Dict[str, Any]] = []
    try:
        url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={dt}&limit=60"
        r = sess.get(url, timeout=6)
        if not _fresh_response(r):
            return []
        for ev in (r.json().get("events") or []):
            eid = str(ev.get("id") or "")
            c0 = (ev.get("competitions") or [{}])[0]
            cs = c0.get("competitors") or []
            hm = next((c for c in cs if c.get("homeAway") == "home"), None)
            aw = next((c for c in cs if c.get("homeAway") == "away"), None)
            if not hm or not aw:
                continue
            hn = (hm.get("team") or {}).get("displayName", "")
            an = (aw.get("team") or {}).get("displayName", "")
            h_tid = str((hm.get("team") or {}).get("id") or "")
            a_tid = str((aw.get("team") or {}).get("id") or "")
            h_rec = ((hm.get("records") or [{}])[0] or {}).get("summary", "")
            a_rec = ((aw.get("records") or [{}])[0] or {}).get("summary", "")

            ko_utc = None
            dt_str = ev.get("date", "")
            if dt_str:
                try:
                    ko_utc = datetime.fromisoformat(dt_str.replace("Z", "+00:00")).astimezone(timezone.utc)
                except ValueError:
                    pass

            ol = [o for o in (c0.get("odds") or []) if o and
                  "draftkings" in str((o.get("provider") or {}).get("name", "")).lower().replace(" ", "")]
            open_t, now_t, ou_t, ah_t = None, None, None, None
            if ol and ol[0]:
                o0 = ol[0]
                ml = o0.get("moneyline") or {}
                oh = american_to_decimal(((ml.get("home") or {}).get("open") or {}).get("odds"))
                od = american_to_decimal(((ml.get("draw") or {}).get("open") or {}).get("odds"))
                oa = american_to_decimal(((ml.get("away") or {}).get("open") or {}).get("odds"))
                nh = american_to_decimal(((ml.get("home") or {}).get("close") or {}).get("odds"))
                nd = american_to_decimal(((ml.get("draw") or {}).get("close") or {}).get("odds"))
                na = american_to_decimal(((ml.get("away") or {}).get("close") or {}).get("odds"))
                if oh and od and oa:
                    open_t = [round(oh, 3), round(od, 3), round(oa, 3)]
                if nh and nd and na:
                    now_t = [round(nh, 3), round(nd, 3), round(na, 3)]
                tot = o0.get("total") or {}
                ou_l = o0.get("overUnder")
                ov = american_to_decimal(((tot.get("over") or {}).get("close") or {}).get("odds"))
                un = american_to_decimal(((tot.get("under") or {}).get("close") or {}).get("odds"))
                if ou_l and ov and un:
                    ou_t = [float(ou_l), round(ov, 3), round(un, 3)]
                ps = o0.get("pointSpread") or {}
                ps_l = ((ps.get("home") or {}).get("close") or {}).get("line")
                ps_h = american_to_decimal(((ps.get("home") or {}).get("close") or {}).get("odds"))
                ps_a = american_to_decimal(((ps.get("away") or {}).get("close") or {}).get("odds"))
                if ps_l is not None and ps_h and ps_a:
                    try:
                        ah_t = [float(str(ps_l).replace("+", "")), round(ps_h, 3), round(ps_a, 3)]
                    except ValueError:
                        pass

            board_quotes.append(
                {
                    "source": "DraftKings",
                    "espn_slug": slug,
                    "espn_event_id": eid,
                    "espn_home_id": h_tid,
                    "espn_away_id": a_tid,
                    "home_record": h_rec,
                    "away_record": a_rec,
                    "kickoff_utc": ko_utc,
                    "en_home": hn,
                    "en_away": an,
                    "open_1x2": open_t,
                    "now_1x2": now_t,
                    "ah": ah_t,
                    "ou": ou_t,
                }
            )
    except Exception:
        pass
    return board_quotes


def fetch_espn_quotes(sess: requests.Session, slugs: Sequence[str], dates: Sequence[str]) -> List[Dict[str, Any]]:
    quotes: List[Dict[str, Any]] = []
    seen_eids = set()
    tasks = [(sl, dt) for sl in sorted(set(s for s in slugs if s)) for dt in dates]
    if not tasks:
        return []
    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = [ex.submit(_fetch_one_espn_board, sess, sl, dt) for sl, dt in tasks]
        for f in futs:
            for q in f.result():
                eid = q.get("espn_event_id")
                if eid and eid in seen_eids:
                    continue
                if eid:
                    seen_eids.add(eid)
                quotes.append(q)
    return quotes


def fetch_500_eu_fallback_quotes(
    sess: requests.Session,
    unmatched_codes: Sequence[str],
) -> Dict[str, List[float]]:
    """
    3rd-tier zero-cost external odds fallback for minor/Asian matches missing both Pinnacle & ESPN DraftKings.
    Aligns JCZQ `data-matchnum` -> `data-fixtureid` on `trade.500.com/jczq/` with `fid` -> `pjoz` (500 百家实时欧赔)
    on `trade.500.com/bjdc/`.
    """
    if not unmatched_codes:
        return {}
    out: Dict[str, List[float]] = {}
    target_set = set(unmatched_codes)
    try:
        rj = sess.get("https://trade.500.com/jczq/", timeout=7)
        rb = sess.get("https://trade.500.com/bjdc/", timeout=7)
        if not _fresh_response(rj) or not _fresh_response(rb):
            return {}
        hj = rj.content.decode("gb18030", errors="ignore")
        hb = rb.content.decode("gb18030", errors="ignore")
        code_to_fid: Dict[str, str] = {}
        for row in re.findall(r'<tr[^>]*class="[^"]*bet-tb-tr[^"]*"[^>]*>', hj):
            mn = re.search(r'data-matchnum="([^"]+)"', row)
            fd = re.search(r'data-fixtureid="(\d+)"', row)
            if mn and fd and mn.group(1).strip() in target_set:
                code_to_fid[mn.group(1).strip()] = fd.group(1)
        if not code_to_fid:
            return {}
        fid_to_eu: Dict[str, List[float]] = {}
        for row in re.findall(r'<tr[^>]*class="[^"]*vs_lines[^"]*"[^>]*>[\s\S]*?</tr>', hb):
            fd = re.search(r'fid="(\d+)"', row)
            if not fd:
                continue
            pjs = re.findall(r'class="[^"]*pjoz[^"]*">([^<]+)<', row)
            if len(pjs) >= 3:
                try:
                    e1, e2, e3 = float(pjs[0].strip()), float(pjs[1].strip()), float(pjs[2].strip())
                    if min(e1, e2, e3) > 1.01:
                        fid_to_eu[fd.group(1)] = [round(e1, 2), round(e2, 2), round(e3, 2)]
                except ValueError:
                    continue
        for code, fid in code_to_fid.items():
            if fid in fid_to_eu:
                out[code] = fid_to_eu[fid]
    except Exception:
        pass
    return out


def _check_kickoff_weather(
    sess: requests.Session,
    en_home: str,
    home_cn: str,
    ko_dt: Optional[datetime],
) -> str:
    """Query zero-key Open-Meteo API for home venue weather at kickoff hour; flag severe winter rain/snow/gale/freeze."""
    if not ko_dt:
        return ""
    q_city = _clean_en_search_name(en_home or "").strip()
    q_city = re.sub(
        r"\s+(?:Town|United|City|Hotspur|Wanderers|Albion|Athletic|Rovers|County|Forest|Argyle|Wednesday|Jets|Mariners)\b.*$",
        "",
        q_city,
        flags=re.I,
    ).strip() or q_city
    city_overrides = {
        "aston villa": "Birmingham",
        "tottenham": "London",
        "spurs": "London",
        "arsenal": "London",
        "chelsea": "London",
        "fulham": "London",
        "brentford": "London",
        "crystal palace": "London",
        "west ham": "London",
        "everton": "Liverpool",
        "brighton": "Brighton",
        "newcastle united": "Newcastle upon Tyne",
        "newcastle jets": "Newcastle, Australia",
        "western sydney": "Sydney",
        "central coast": "Gosford",
        "santa clara": "Ponta Delgada",
    }
    low_eh = (en_home or "").lower()
    for k, v in city_overrides.items():
        if k in low_eh:
            q_city = v
            break
    if not q_city or len(q_city) < 3:
        return ""
    try:
        gr = sess.get(
            f"https://geocoding-api.open-meteo.com/v1/search?name={urllib.parse.quote(q_city)}&count=1&language=en&format=json",
            timeout=4,
        )
        if gr.status_code != 200:
            return ""
        g_res = (gr.json() or {}).get("results") or []
        if not g_res:
            return ""
        lat, lon, cname = g_res[0]["latitude"], g_res[0]["longitude"], g_res[0].get("name", q_city)
        wr = sess.get(
            f"https://api.open-meteo.com/v1/forecast?latitude={lat}&longitude={lon}"
            f"&hourly=temperature_2m,precipitation,snowfall,wind_gusts_10m&timezone=UTC&forecast_days=5",
            timeout=4,
        )
        if wr.status_code != 200:
            return ""
        hourly = (wr.json() or {}).get("hourly") or {}
        times = hourly.get("time") or []
        target_iso = ko_dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:00")
        if target_iso not in times:
            return ""
        idx = times.index(target_iso)
        temp = float((hourly.get("temperature_2m") or [10])[idx] or 0.0)
        precip = float((hourly.get("precipitation") or [0])[idx] or 0.0)
        snow = float((hourly.get("snowfall") or [0])[idx] or 0.0)
        gust = float((hourly.get("wind_gusts_10m") or [0])[idx] or 0.0)
        hazards = []
        if snow >= 0.1:
            hazards.append(f"降雪{snow:.1f}cm/h")
        if precip >= 2.5:
            hazards.append(f"强降雨{precip:.1f}mm/h")
        if gust >= 45.0:
            hazards.append(f"狂风阵风{gust:.0f}km/h")
        if temp <= -1.0:
            hazards.append(f"严寒冰冻{temp:.1f}°C")
        if hazards:
            return (
                f"🌧️ 【严冬恶劣气象预警】主队[{home_cn}]({cname})开球时段检出 {' + '.join(hazards)} "
                f"（气温{temp:.1f}°C/阵风{gust:.0f}km/h），草皮湿滑/大风严重削弱地面传控强队，利好小球闷平与定位球破门！"
            )
        return f"🌤️ 开球气象({cname})：{temp:.1f}°C ｜ 降水{precip:.1f}mm ｜ 阵风{gust:.0f}km/h（无极端天气干扰）"
    except Exception:
        return ""


def _update_odds_timeline(
    prev_tl: Optional[Dict[str, Any]],
    ext_open: Optional[Sequence[float]],
    ext_now: Optional[Sequence[float]],
    probs_pct: Sequence[float],
    mins_to_ko: Optional[float],
    sampled_at: Optional[str] = None,
) -> Dict[str, Any]:
    """Maintain 5-milestone external odds trajectory [open, t6h, t2h, t60m, t15m] + peak home/away prob."""
    tl: Dict[str, Any] = dict(prev_tl or {})
    if ext_open and not tl.get("open"):
        tl["open"] = list(ext_open)
    if ext_now and len(probs_pct) == 3:
        cur_l = list(ext_now)
        if not tl.get("open"):
            tl["open"] = cur_l
        if mins_to_ko is not None and mins_to_ko > 0:
            # Store one real observation nearest each milestone. Never backfill a missed hour.
            for key, target, tolerance in (("t6h", 360, 30), ("t2h", 120, 15),
                                           ("t60m", 60, 8), ("t15m", 15, 13)):
                distance = abs(target - mins_to_ko)
                old = tl.get(key + "_minutes")
                if distance <= tolerance and (old is None or distance < abs(target - old)):
                    tl[key] = cur_l
                    tl[key + "_minutes"] = mins_to_ko
                    tl[key + "_cst"] = sampled_at or datetime.now(CST).strftime("%Y-%m-%d %H:%M:%S CST")
        ph, _, pa = float(probs_pct[0]), float(probs_pct[1]), float(probs_pct[2])
        tl["peak_h_pct"] = round(max(float(tl.get("peak_h_pct") or ph), ph), 2)
        tl["peak_a_pct"] = round(max(float(tl.get("peak_a_pct") or pa), pa), 2)
    return tl


def _analyze_timeline_slope(
    cur: Dict[str, Any],
    base: Dict[str, Any],
    h_cn: str,
    a_cn: str,
) -> Tuple[str, bool]:
    """
    Inspect 5-milestone odds trajectory to separate 'Early Sharp Consolidation', 'Late Breakout',
    and 'Late Whip-Saw Reversal (先诱后退晚盘回吐)'. Returns (summary_line, is_whipsaw_reversal).
    """
    tl = cur.get("odds_timeline") or base.get("odds_timeline") or {}
    op = tl.get("open") or cur.get("ext_open_1x2") or base.get("ext_now_1x2")
    now_o = cur.get("ext_now_1x2")
    p_now = cur.get("ext_probs_pct") or []
    if not (op and now_o and len(p_now) == 3):
        return ("", False)
    p_op = [round(x * 100.0, 2) for x in devig_power(op)]
    peak_h = float(tl.get("peak_h_pct") or max(p_op[0], p_now[0]))
    peak_a = float(tl.get("peak_a_pct") or max(p_op[2], p_now[2]))

    stages = [f"初{op}"]
    for k_st, lbl in (("t6h", "6h前"), ("t2h", "2h前"), ("t60m", "首发T-60"), ("t15m", "临场T-15")):
        if tl.get(k_st) and tl.get(k_st + "_minutes") is not None:
            stages.append(f"{lbl}(实测赛前{tl[k_st + '_minutes']:g}分钟){tl[k_st]}")
    stages.append(f"现{now_o}")
    path_s = " → ".join(stages)

    # Detect whip-saw reversal: side steamed >=+2.2pp above opener to peak, then gave back >=1.5pp!
    if (peak_h - p_op[0]) >= 2.2 and (peak_h - p_now[0]) >= 1.5:
        return (
            f"🚨 【晚盘冲高回吐预警·防诱盘】主队[{h_cn}]真率曾从初盘{p_op[0]:.1f}%拉升至峰值{peak_h:.1f}%，"
            f"现已反抽回吐至{p_now[0]:.1f}%（回吐-{peak_h-p_now[0]:.1f}pp）｜ 轨迹：{path_s}",
            True,
        )
    if (peak_a - p_op[2]) >= 2.2 and (peak_a - p_now[2]) >= 1.5:
        return (
            f"🚨 【晚盘冲高回吐预警·防诱盘】客队[{a_cn}]真率曾从初盘{p_op[2]:.1f}%拉升至峰值{peak_a:.1f}%，"
            f"现已反抽回吐至{p_now[2]:.1f}%（回吐-{peak_a-p_now[2]:.1f}pp）｜ 轨迹：{path_s}",
            True,
        )

    if tl.get("t2h") and tl.get("t2h_minutes") is not None:
        p_t2 = [round(x * 100.0, 2) for x in devig_power(tl["t2h"])]
        early_move = max(abs(p_t2[0] - p_op[0]), abs(p_t2[2] - p_op[2]))
        late_move = max(abs(p_now[0] - p_t2[0]), abs(p_now[2] - p_t2[2]))
        if early_move <= 1.3 and late_move >= 1.8:
            return (f"⚡ 【临场突发加速突破】赛前2h内突然发力变盘±{late_move:.1f}pp（早盘横盘仅±{early_move:.1f}pp）｜ 轨迹：{path_s}", False)

    tot_move = max(abs(p_now[0] - p_op[0]), abs(p_now[1] - p_op[1]), abs(p_now[2] - p_op[2]))
    return (f"⏱️ 变盘时间轴（累计最大振幅{tot_move:.1f}pp）：{path_s}", False)


def match_quote_to_fixture(m_cfg: Dict[str, Any], q: Dict[str, Any]) -> bool:
    eh = q.get("en_home") or ""
    ea = q.get("en_away") or ""
    h_kws = m_cfg.get("home_en_keywords") or []
    a_kws = m_cfg.get("away_en_keywords") or []
    h_ok = (any(k.lower() in eh.lower() for k in h_kws) if h_kws else False) or cn_matches_en(m_cfg["home_cn"], eh)
    a_ok = (any(k.lower() in ea.lower() for k in a_kws) if a_kws else False) or cn_matches_en(m_cfg["away_cn"], ea)
    if not (h_ok and a_ok):
        return False
    # Optional kickoff time window check (<= 180 mins) when both timestamps exist
    ko_cst = parse_cst(m_cfg.get("kickoff_cst", ""))
    ko_utc = q.get("kickoff_utc")
    if ko_cst and ko_utc:
        diff_min = abs((ko_cst.astimezone(timezone.utc) - ko_utc).total_seconds()) / 60.0
        if diff_min > 180.0:
            return False
    return True


def _parse_wdl(rec_str: str) -> Optional[Tuple[int, int, int]]:
    m = re.match(r"^\s*(\d+)-(\d+)-(\d+)\s*$", (rec_str or "").strip())
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), int(m.group(3))


def _fetch_team_recent_4_stats(
    sess: requests.Session,
    slug: str,
    team_id: str,
) -> Dict[str, Any]:
    """
    Fetch a team's last 5 completed matches in this league/competition from ESPN,
    stripping <=60' early-red-card distorted games and computing CLEAN MEDIAN possession %,
    total shots, shots against, low-possession bubble flag, and last round's 11v11 starters + red cards!
    Directly prevents 'fake unbeaten bubble' blind spots (like Fri007 Sheffield United <40% poss).
    """
    res: Dict[str, Any] = {
        "venue_wdl": "",
        "recent_scores": [],
        "avg_poss": None,
        "avg_shots": None,
        "avg_shots_against": None,
        "clean_ga_avg": None,
        "sample_counts": {},
        "low_poss_bubble": False,
        "iron_counter_shield": False,
        "stripped_early_reds": 0,
        "last_starters": [],
        "last_match_label": "",
        "last_red_cards": [],
    }
    if not slug or not team_id:
        return res
    try:
        r = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/teams/{team_id}/schedule", timeout=6)
        if r.status_code != 200:
            return res
        evs = r.json().get("events") or []
        completed = []
        for ev in evs:
            c0 = (ev.get("competitions") or [{}])[0]
            st = ((c0.get("status") or {}).get("type") or {}).get("completed", False)
            if st:
                completed.append((ev.get("date") or "", ev.get("id") or "", c0))
        completed.sort(key=lambda x: x[0])
        last5 = completed[-5:]
        poss_list: List[float] = []
        sh_for_list: List[int] = []
        sh_ag_list: List[int] = []
        ga_clean_list: List[int] = []

        for idx, (_, eid, c0) in enumerate(last5):
            cs = c0.get("competitors") or []
            me = next((c for c in cs if str((c.get("team") or {}).get("id") or "") == str(team_id)), None)
            opp = next((c for c in cs if str((c.get("team") or {}).get("id") or "") != str(team_id)), None)
            if not me or not opp:
                continue
            my_sc = int(float((me.get("score") or {}).get("value", 0) if isinstance(me.get("score"), dict) else (me.get("score") or 0)))
            op_sc = int(float((opp.get("score") or {}).get("value", 0) if isinstance(opp.get("score"), dict) else (opp.get("score") or 0)))
            op_nm = (opp.get("team") or {}).get("shortDisplayName") or (opp.get("team") or {}).get("displayName") or ""
            ha = "主" if me.get("homeAway") == "home" else "客"
            res["recent_scores"].append(f"{ha}{my_sc}-{op_sc} {op_nm}")

            if eid:
                sr = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={eid}", timeout=5)
                if sr.status_code == 200:
                    sdata = sr.json()
                    is_last_match = idx == len(last5) - 1
                    my_roster_names = set()
                    if is_last_match:
                        res["last_match_label"] = f"{ha}{my_sc}-{op_sc} {op_nm}"
                        for r_team in (sdata.get("rosters") or []):
                            if str((r_team.get("team") or {}).get("id") or "") == str(team_id):
                                for p in (r_team.get("roster") or []):
                                    pnm = (p.get("athlete") or {}).get("displayName", "")
                                    if pnm:
                                        my_roster_names.add(pnm)
                                    if p.get("starter") and pnm:
                                        res["last_starters"].append(pnm)

                    early_red = False
                    for ke in (sdata.get("keyEvents") or []):
                        tp_txt = ((ke.get("type") or {}).get("text") or "").lower()
                        if "red card" in tp_txt or "second yellow" in tp_txt:
                            clk = ((ke.get("clock") or {}).get("displayValue") or "")
                            mm = re.match(r"(\d+)", clk)
                            minute = int(mm.group(1)) if mm else 90
                            if minute <= 60:
                                early_red = True
                            if is_last_match:
                                ke_tid = str(((ke.get("team") or {}).get("id") or ""))
                                stxt = (ke.get("shortText") or ke.get("text") or "").strip()
                                if ke_tid == str(team_id) or any(rn in stxt for rn in my_roster_names):
                                    res["last_red_cards"].append(f"{stxt}({clk})")

                    if early_red:
                        res["stripped_early_reds"] += 1
                    else:
                        ga_clean_list.append(op_sc)
                        bteams = (sdata.get("boxscore") or {}).get("teams") or []
                        my_bt = next((b for b in bteams if str((b.get("team") or {}).get("id") or "") == str(team_id)), None)
                        op_bt = next((b for b in bteams if str((b.get("team") or {}).get("id") or "") != str(team_id)), None)
                        if my_bt:
                            smap = {s.get("name"): s.get("displayValue") for s in (my_bt.get("statistics") or [])}
                            if smap.get("possessionPct"):
                                try:
                                    poss_list.append(float(str(smap["possessionPct"]).replace("%", "")))
                                except ValueError:
                                    pass
                            if smap.get("totalShots"):
                                try:
                                    sh_for_list.append(int(float(smap["totalShots"])))
                                except ValueError:
                                    pass
                        if op_bt:
                            osmap = {s.get("name"): s.get("displayValue") for s in (op_bt.get("statistics") or [])}
                            if osmap.get("totalShots"):
                                try:
                                    sh_ag_list.append(int(float(osmap["totalShots"])))
                                except ValueError:
                                    pass

        res["sample_counts"] = {
            "possession": len(poss_list), "shots": len(sh_for_list),
            "against": len(sh_ag_list), "ga": len(ga_clean_list),
        }
        if poss_list:
            res["avg_poss"] = round(float(statistics.median(poss_list)), 1)
        if sh_for_list:
            res["avg_shots"] = round(float(statistics.median(sh_for_list)), 1)
        if sh_ag_list:
            res["avg_shots_against"] = round(float(statistics.median(sh_ag_list)), 1)
        if ga_clean_list:
            res["clean_ga_avg"] = round(sum(ga_clean_list) / len(ga_clean_list), 2)
        if (
            res["avg_poss"] is not None
            and res["avg_shots"] is not None
            and res["avg_shots_against"] is not None
            and res["avg_poss"] < 40.5
            and res["avg_shots_against"] >= 15.0
            and (res["avg_shots"] - res["avg_shots_against"]) <= -3.5
        ):
            res["low_poss_bubble"] = True
            if res["clean_ga_avg"] is not None and res["clean_ga_avg"] <= 1.15:
                res["iron_counter_shield"] = True
    except Exception:
        pass
    return res


def _estimate_fundamental_fair_probs(h_rec: str, a_rec: str) -> Optional[List[float]]:
    """Estimate baseline season-record + home-field fair 1X2 probabilities [P_H%, P_D%, P_A%]."""
    hw = _parse_wdl(h_rec)
    aw = _parse_wdl(a_rec)
    if not hw or not aw:
        return None
    hn, an = sum(hw), sum(aw)
    if hn < 5 or an < 5:
        return None
    h_ppg = (3.0 * hw[0] + 1.0 * hw[1]) / hn
    a_ppg = (3.0 * aw[0] + 1.0 * aw[1]) / an
    # Regress toward 1.38 PPG mean for small sample stability + ~55 Elo home advantage
    h_adj = (h_ppg * hn + 1.38 * 6.0) / (hn + 6.0)
    a_adj = (a_ppg * an + 1.38 * 6.0) / (an + 6.0)
    elo_diff = (h_adj - a_adj) * 145.0 + 55.0
    p_draw = max(0.19, min(0.30, 0.275 - abs(elo_diff) * 0.00025))
    win_expect = 1.0 / (1.0 + 10.0 ** (-elo_diff / 400.0))
    rem = 1.0 - p_draw
    ph = rem * win_expect
    pa = rem * (1.0 - win_expect)
    return [round(ph * 100.0, 1), round(p_draw * 100.0, 1), round(pa * 100.0, 1)]


def _is_spam_news(text: str) -> bool:
    low = (text or "").lower()
    return any(bad in low for bad in SEO_SPAM_BLACKLIST)


def _strip_search_garbage(text: str) -> str:
    s = html_lib.unescape(text or "")
    s = re.sub(r"(?:yahoo\s+sports\s+)?(?:search\s+){2,}query", " ", s, flags=re.I)
    s = re.sub(r"\s*[-–|]\s*(?:the\s+athletic|yahoo\s+sports|fox\s+sports|goal\.com|bbc\s+sport|espn|sky\s+sports|rotowire|football\s+italia)\s*$", "", s, flags=re.I)
    s = re.sub(r"(?:\.{3,}|…{1,})\s*$", "", s).strip()
    s = re.sub(r"\s+", " ", s)
    return s


def _has_stale_title_date(title: str, now_dt: datetime, max_age_days: int = 5) -> bool:
    """Reject recycled match-score / archive articles whose title explicitly embeds an old date."""
    t = title or ""
    for m in re.finditer(
        r"\b(jan(?:uary)?|feb(?:ruary)?|mar(?:ch)?|apr(?:il)?|may|jun(?:e)?|jul(?:y)?|aug(?:ust)?|sep(?:t(?:ember)?)?|oct(?:ober)?|nov(?:ember)?|dec(?:ember)?)\.?\s+(\d{1,2}),?\s+(20\d{2})\b",
        t,
        flags=re.I,
    ):
        mo = MONTH_MAP.get(m.group(1).lower())
        if mo:
            try:
                d = datetime(int(m.group(3)), mo, int(m.group(2)), tzinfo=CST)
                if (now_dt - d).days > max_age_days:
                    return True
            except ValueError:
                pass
    for m in re.finditer(r"(20\d{2})\s*年\s*(\d{1,2})\s*月\s*(\d{1,2})\s*日?", t):
        try:
            d = datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)), tzinfo=CST)
            if (now_dt - d).days > max_age_days:
                return True
        except ValueError:
            pass
    return False


def _is_recent_pubdate(pub_str: str, now_dt: datetime, max_age_days: int = 4) -> bool:
    if not pub_str:
        return True
    try:
        from email.utils import parsedate_to_datetime
        dt = parsedate_to_datetime(pub_str)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return (now_dt.astimezone(timezone.utc) - dt.astimezone(timezone.utc)).total_seconds() <= max_age_days * 86400
    except Exception:
        return True


def _is_quality_football_news(title: str, url: str = "", desc: str = "", now_dt: Optional[datetime] = None) -> bool:
    """Strict high-signal gate: keep only fresh, concrete injury/exclusion/suspension/lineup news."""
    clean_t = _strip_search_garbage(title)
    if not clean_t or len(clean_t) < 10:
        return False
    combined = f"{clean_t} {url}"
    if _is_spam_news(combined):
        return False
    if now_dt and _has_stale_title_date(clean_t, now_dt):
        return False
    # Check hard non-cause noise (TV, live stream, betting tips, archive scores, transfer chase, mental drama)
    if NON_CAUSE_TITLE_RE.search(clean_t):
        # Allow a narrow exception ONLY when the title itself names a concrete squad exclusion/injury
        # and is NOT a TV/streaming/prediction/transfer-chase/mental-struggle/score-page article.
        hard_block = re.search(
            r"where\s+to\s+watch|how\s+to\s+watch|live\s+stream|tv\s+channel|on\s+tv\b|"
            r"\bpredictions?\b|\bbetting\s+tips?\b|\bbest\s+bets?\b|\blive\s+score\b|\bscores?\s*[-–]|"
            r"\bend(?:s|ing)?\s+chase\b|\bjanuary\s+transfer\b|\bmental\s+struggle|\bopens?\s+up\s+on\b|"
            r"\bnews,\s*rumou?rs?\b|电视频道|直播|预测阵容|实时比分|投注技巧|心理斗争",
            clean_t,
            re.I,
        )
        if hard_block or not re.search(r"\b(?:leave\s+out|left\s+out|excluded\s+from|ruled\s+out|suspended)\b", clean_t, re.I):
            return False
    # Must carry concrete squad/injury/suspension/return signal in title or description
    probe = f"{clean_t} {desc}"
    zh_signal = bool(re.search(r"伤停|伤缺|缺阵|缺席|停赛|红牌|拉伤|受伤|复出|排除|未入选|轮换|无缘", probe))
    en_signal = bool(STRONG_SQUAD_CAUSE_RE.search(probe) or REAL_RETURN_RE.search(probe))
    return zh_signal or en_signal


def _build_team_match_tokens(cn_name: str, en_name: str) -> List[str]:
    tokens = set()
    if en_name:
        el = en_name.strip().lower()
        tokens.add(el)
        cl = _clean_en_search_name(en_name).strip().lower()
        if len(cl) >= 3:
            tokens.add(cl)
        for k, v in TEAM_NICKNAMES.items():
            if k in el or (len(cl) >= 4 and cl in k):
                tokens.update(v)
    if cn_name:
        tokens.add(cn_name.strip().lower())
        for al in CN_TEAM_ALIASES.get(cn_name, ()):
            al_c = al.strip().lower()
            if len(al_c) >= 3:
                tokens.add(al_c)
    return sorted((t for t in tokens if len(t) >= 3), key=len, reverse=True)


def _find_first_token_pos(low_text: str, tokens: Sequence[str]) -> Optional[int]:
    best = None
    for tok in tokens:
        if all(ord(c) < 128 for c in tok):
            m = re.search(r"(?<![a-z])" + re.escape(tok) + r"(?![a-z])", low_text)
            if m:
                pos = m.start()
                if best is None or pos < best:
                    best = pos
        else:
            pos = low_text.find(tok)
            if pos >= 0 and (best is None or pos < best):
                best = pos
    return best


def _attribute_text_to_team(
    text: str,
    h_cn: str,
    a_cn: str,
    eh: str,
    ea: str,
) -> Tuple[str, str]:
    """
    Accurately determine whether a news headline / sentence is about home, away, or both.
    Handles 'vs. / against / versus / ahead of / before <opponent> (clash|tilt|trip|match)'
    AND rejects headlines clearly about an unrelated third club (e.g. 'starts for Villa against Bologna',
    or RotoWire 'Injury: Ruled out for <team> tilt' without the other fixture team).
    Returns (side_key, chinese_label) where side_key in {'home', 'away', 'both', 'unknown'}.
    """
    raw = (text or "").strip()
    low = raw.lower()
    h_toks = _build_team_match_tokens(h_cn, eh)
    a_toks = _build_team_match_tokens(a_cn, ea)

    # Reject unrelated third-club match reports such as "Martinez starts for Villa against Bologna"
    m_for_club = re.search(r"\b(?:starts?|plays?|scores?|returns?|signs?|joins?|subbed\s+on)\s+for\s+([A-Z][A-Za-z]+(?:\s+[A-Z][A-Za-z]+)?)", raw)
    if m_for_club:
        club_l = m_for_club.group(1).lower()
        all_toks = h_toks + a_toks
        if not any(tok in club_l or club_l in tok for tok in all_toks):
            return ("unknown", "")

    h_pos = _find_first_token_pos(low, h_toks)
    a_pos = _find_first_token_pos(low, a_toks)

    if h_pos is None and a_pos is None:
        return ("unknown", "")

    # Strip opponent phrases ("against Atalanta", "ahead of Everton clash", "for the match against Napoli")
    opp_pat = lambda toks: (
        r"(?:for\s+(?:the\s+)?(?:match|game|clash|trip|tie)\s+)?"
        r"(?:vs\.?|versus|against|ahead\s+of|before)\s+(?:the\s+)?"
        r"(?:" + "|".join(re.escape(t) for t in toks[:6]) + r")(?![a-z])"
        r"(?:\s+(?:clash|tilt|trip|match|game|fixture|visit|meeting|tie))?"
    )

    if h_pos is not None and a_pos is None:
        # Reject ambiguous RotoWire blurbs like "Rahim Alhassane Injury: Ruled out for Fiorentina tilt"
        if re.search(r"\binjury\s*:", low) and re.search(
            r"\bfor\s+(?:the\s+)?(?:" + "|".join(re.escape(t) for t in h_toks[:6]) + r")\s+(?:tilt|clash|trip|match|game|fixture|visit|tie)\b",
            low,
        ):
            return ("unknown", "")
        stripped_h = re.sub(opp_pat(h_toks), " ", low, flags=re.I)
        if _find_first_token_pos(stripped_h, h_toks) is None:
            return ("away", f"客队[{a_cn}]")
        return ("home", f"主队[{h_cn}]")

    if a_pos is not None and h_pos is None:
        if re.search(r"\binjury\s*:", low) and re.search(
            r"\bfor\s+(?:the\s+)?(?:" + "|".join(re.escape(t) for t in a_toks[:6]) + r")\s+(?:tilt|clash|trip|match|game|fixture|visit|tie)\b",
            low,
        ):
            return ("unknown", "")
        stripped_a = re.sub(opp_pat(a_toks), " ", low, flags=re.I)
        if _find_first_token_pos(stripped_a, a_toks) is None:
            return ("home", f"主队[{h_cn}]")
        return ("away", f"客队[{a_cn}]")

    # Both teams appear: if it's a fixture title "<Home> vs <Away>" keep both unless one side is clearly the verb subject;
    # otherwise strip explicit "against/versus/ahead of/before <opp>" clauses ("out against Atalanta ... from Napoli" -> away[那不勒斯])!
    has_fixture_pair = bool(re.search(
        r"(?:" + "|".join(re.escape(t) for t in h_toks[:5]) + r")\s+(?:vs\.?|versus|v\.?)\s+(?:" + "|".join(re.escape(t) for t in a_toks[:5]) + r")|"
        r"(?:" + "|".join(re.escape(t) for t in a_toks[:5]) + r")\s+(?:vs\.?|versus|v\.?)\s+(?:" + "|".join(re.escape(t) for t in h_toks[:5]) + r")",
        low,
    ))
    if not has_fixture_pair:
        stripped_both = re.sub(opp_pat(h_toks), " ", low, flags=re.I)
        stripped_both = re.sub(opp_pat(a_toks), " ", stripped_both, flags=re.I)
        hs_after = _find_first_token_pos(stripped_both, h_toks) is not None
        as_after = _find_first_token_pos(stripped_both, a_toks) is not None
        if hs_after and not as_after:
            return ("home", f"主队[{h_cn}]")
        if as_after and not hs_after:
            return ("away", f"客队[{a_cn}]")

    h_subj = bool(re.search(r"(?:" + "|".join(re.escape(t) for t in h_toks[:5]) + r")(?:'s)?\s+(?:\w+\s+){0,2}(?:leave|left|miss|injur|rule|exclude|drop|suspend|absent|without)", low))
    a_subj = bool(re.search(r"(?:" + "|".join(re.escape(t) for t in a_toks[:5]) + r")(?:'s)?\s+(?:\w+\s+){0,2}(?:leave|left|miss|injur|rule|exclude|drop|suspend|absent|without)", low))
    if h_subj and not a_subj:
        return ("home", f"主队[{h_cn}]")
    if a_subj and not h_subj:
        return ("away", f"客队[{a_cn}]")
    return ("both", "双方动态")


def _clean_en_search_name(en_name: str) -> str:
    """Strip bureaucratic prefixes/suffixes (e.g. '1. FSV Mainz 05' -> 'Mainz', 'AFC Bournemouth' -> 'Bournemouth')."""
    s = (en_name or "").strip()
    if not s:
        return s
    special_map = {
        "internazionale": "Inter Milan",
        "borussia mönchengladbach": "Gladbach",
        "borussia monchengladbach": "Gladbach",
        "1. fc köln": "FC Koln",
        "fc cologne": "FC Koln",
        "1. fc union berlin": "Union Berlin",
        "paris saint-germain": "PSG",
    }
    if s.lower() in special_map:
        return special_map[s.lower()]
    s = re.sub(r"^(?:1\.\s*)?(?:FSV|SV\s*\d*|TSG\s*\d*|VfB|VfL|SC|AFC|FC|AS|AC|RB|UD|CD|CF|RC|RCD|SSC)\s+", "", s, flags=re.I)
    s = re.sub(r"\s+(?:FC|CF|SC|SV|04|05|07|96|1899|1909)$", "", s, flags=re.I)
    return s.strip() or en_name


def _check_midweek_cup_load(
    sess: requests.Session,
    h_tid: str,
    a_tid: str,
    h_cn: str,
    a_cn: str,
    eh: str,
    ea: str,
    now_dt: datetime,
) -> str:
    """Check past 5 days across UEFA & major domestic cups for asymmetric midweek fatigue / 120-min shootouts."""
    cup_slugs = (
        ("uefa.champions", "欧冠"),
        ("uefa.europa", "欧联"),
        ("uefa.europa.conf", "欧协联"),
        ("ita.coppa_italia", "意大利杯"),
        ("eng.league_cup", "英联杯"),
        ("eng.fa", "足总杯"),
        ("esp.copa_del_rey", "国王杯"),
        ("ger.dfb_pokal", "德国杯"),
        ("fra.coupe_de_france", "法国杯"),
        ("ned.cup", "荷兰杯"),
    )
    dates = [(now_dt - timedelta(days=d)).strftime("%Y%m%d") for d in range(1, 6)]
    eh_c = _clean_en_search_name(eh).lower()
    ea_c = _clean_en_search_name(ea).lower()
    h_hits: List[str] = []
    a_hits: List[str] = []

    def _scan_slug(item: Tuple[str, str]) -> Tuple[List[str], List[str]]:
        c_slug, c_cn = item
        lh, la = [], []
        for dt in dates:
            try:
                r = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{c_slug}/scoreboard?dates={dt}", timeout=4)
                if r.status_code != 200:
                    continue
                for ev in (r.json().get("events") or []):
                    c0 = (ev.get("competitions") or [{}])[0]
                    cs = c0.get("competitors") or []
                    detail = (((c0.get("status") or {}).get("type") or {}).get("detail") or "")
                    extra_tag = "【加时/点球120分钟重度消耗!】" if any(k in detail for k in ("Pens", "Pen", "AET", "OT")) else ""
                    dt_lbl = f"{dt[4:6]}-{dt[6:8]}"
                    for comp in cs:
                        tid = str(((comp.get("team") or {}).get("id") or ""))
                        tnm = ((comp.get("team") or {}).get("displayName") or "")
                        opp = next((x for x in cs if x is not comp), {})
                        opp_nm = ((opp.get("team") or {}).get("shortDisplayName") or (opp.get("team") or {}).get("displayName") or "")
                        if (h_tid and tid == str(h_tid)) or (eh_c and len(eh_c) >= 4 and eh_c in tnm.lower()):
                            lh.append(f"{dt_lbl}{c_cn}(vs {opp_nm}){extra_tag}")
                        if (a_tid and tid == str(a_tid)) or (ea_c and len(ea_c) >= 4 and ea_c in tnm.lower()):
                            la.append(f"{dt_lbl}{c_cn}(vs {opp_nm}){extra_tag}")
            except Exception:
                continue
        return lh, la

    with ThreadPoolExecutor(max_workers=6) as ex:
        for lh, la in ex.map(_scan_slug, cup_slugs):
            h_hits.extend(lh)
            a_hits.extend(la)

    h_hits = sorted(set(h_hits))
    a_hits = sorted(set(a_hits))
    h_extra = any("加时/点球120分钟" in x for x in h_hits)
    a_extra = any("加时/点球120分钟" in x for x in a_hits)
    if h_hits and not a_hits:
        return f"🔋 【周中体能剪刀差】：主队[{h_cn}]近5天多踢杯赛/欧战（{', '.join(h_hits)}），客队[{a_cn}]满休以逸待劳。"
    if a_hits and not h_hits:
        return f"🔋 【周中体能剪刀差】：客队[{a_cn}]近5天多踢杯赛/欧战（{', '.join(a_hits)}），主队[{h_cn}]满休以逸待劳。"
    if h_hits and a_hits:
        if h_extra and a_extra:
            return f"⚖️ 周中消耗基本抵消：两队近5天均经历120分钟加时/点球（主[{h_cn}] {', '.join(h_hits)} ｜ 客[{a_cn}] {', '.join(a_hits)}）。"
        if h_extra and not a_extra:
            return f"🔋 【体能差偏向客队】：主队[{h_cn}]周中多消耗了加时/点球（{', '.join(h_hits)}），消耗高于客队[{a_cn}]（{', '.join(a_hits)}）。"
        if a_extra and not h_extra:
            return f"🔋 【体能差偏向主队】：客队[{a_cn}]周中多消耗了加时/点球（{', '.join(a_hits)}），消耗高于主队[{h_cn}]（{', '.join(h_hits)}）。"
        return f"⚖️ 周中双线消耗相近：主[{h_cn}]踢了 {', '.join(h_hits)} ｜ 客[{a_cn}]踢了 {', '.join(a_hits)}。"
    return ""


def _check_forward_96h_sandwich(
    sess: requests.Session,
    league_slug: str,
    h_tid: str,
    a_tid: str,
    h_cn: str,
    a_cn: str,
    eh: str,
    ea: str,
    ko_dt: Optional[datetime],
) -> str:
    """Scan upcoming 24h..112h fixtures across domestic league & cups to catch lookahead rotation / rest asymmetry."""
    if not ko_dt:
        return ""
    base_cups = [
        ("uefa.champions", "欧冠"),
        ("uefa.europa", "欧联"),
        ("uefa.europa.conf", "欧协联"),
        ("ita.coppa_italia", "意杯"),
        ("eng.league_cup", "英联杯"),
        ("eng.fa", "足总杯"),
        ("esp.copa_del_rey", "国王杯"),
        ("ger.dfb_pokal", "德国杯"),
        ("fra.coupe_de_france", "法国杯"),
    ]
    scan_slugs: List[Tuple[str, str]] = []
    seen_s = set()
    if league_slug:
        scan_slugs.append((league_slug, "下轮联赛"))
        seen_s.add(league_slug)
    for cs, cn_c in base_cups:
        if cs not in seen_s:
            scan_slugs.append((cs, cn_c))
            seen_s.add(cs)

    # Convert CST ko_dt +/- 1..5 days into ESPN scoreboard YYYYMMDD tokens
    dates = sorted({(ko_dt + timedelta(days=d)).strftime("%Y%m%d") for d in (1, 2, 3, 4)})
    eh_c = _clean_en_search_name(eh).lower()
    ea_c = _clean_en_search_name(ea).lower()
    ko_utc = ko_dt.astimezone(timezone.utc)
    h_next: List[Tuple[float, str]] = []
    a_next: List[Tuple[float, str]] = []

    def _scan_fwd(item: Tuple[str, str]) -> Tuple[List[Tuple[float, str]], List[Tuple[float, str]]]:
        c_slug, c_cn = item
        lh: List[Tuple[float, str]] = []
        la: List[Tuple[float, str]] = []
        for dt in dates:
            try:
                r = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{c_slug}/scoreboard?dates={dt}&limit=60", timeout=4)
                if r.status_code != 200:
                    continue
                for ev in (r.json().get("events") or []):
                    ds = ev.get("date") or ""
                    if not ds:
                        continue
                    try:
                        ev_utc = datetime.fromisoformat(ds.replace("Z", "+00:00")).astimezone(timezone.utc)
                    except ValueError:
                        continue
                    gap_h = round((ev_utc - ko_utc).total_seconds() / 3600.0, 1)
                    if not (24.0 <= gap_h <= 112.0):
                        continue
                    ev_cst = ev_utc.astimezone(CST)
                    c0 = (ev.get("competitions") or [{}])[0]
                    cs = c0.get("competitors") or []
                    for comp in cs:
                        tid = str(((comp.get("team") or {}).get("id") or ""))
                        tnm = ((comp.get("team") or {}).get("displayName") or "")
                        opp = next((x for x in cs if x is not comp), {})
                        opp_nm = ((opp.get("team") or {}).get("shortDisplayName") or (opp.get("team") or {}).get("displayName") or "")
                        ha_ch = "主战" if comp.get("homeAway") == "home" else "客战"
                        lbl = f"{ev_cst.strftime('%m-%d')}{c_cn}({ha_ch}{opp_nm}·仅隔{gap_h:.0f}h)"
                        if (h_tid and tid == str(h_tid)) or (eh_c and len(eh_c) >= 4 and eh_c in tnm.lower()):
                            lh.append((gap_h, lbl))
                        if (a_tid and tid == str(a_tid)) or (ea_c and len(ea_c) >= 4 and ea_c in tnm.lower()):
                            la.append((gap_h, lbl))
            except Exception:
                continue
        return lh, la

    with ThreadPoolExecutor(max_workers=6) as ex:
        for lh, la in ex.map(_scan_fwd, scan_slugs):
            h_next.extend(lh)
            a_next.extend(la)

    h_next.sort(key=lambda x: x[0])
    a_next.sort(key=lambda x: x[0])
    hm = h_next[0] if h_next else None
    am = a_next[0] if a_next else None

    if hm and not am and hm[0] <= 104.0:
        return f"⏭️ 【未来96h留力雷达】：主队[{h_cn}]踢完本场紧接 {hm[1]}，客队[{a_cn}]未来4天无赛，需防主队提前留力轮换。"
    if am and not hm and am[0] <= 104.0:
        return f"⏭️ 【未来96h留力雷达】：客队[{a_cn}]踢完本场紧接 {am[1]}，主队[{h_cn}]未来4天无赛，需防客队提前留力轮换。"
    if hm and am:
        diff = round(am[0] - hm[0], 1)  # >0 means home has shorter turnaround
        if diff >= 18.0 and hm[0] <= 96.0:
            return f"⏭️ 【后程赛程剪刀差】：主队[{h_cn}]下场 {hm[1]}（比客队少休约{diff:.0f}h；客[{a_cn}] {am[1]}），警惕主队后程收力轮换。"
        if diff <= -18.0 and am[0] <= 96.0:
            return f"⏭️ 【后程赛程剪刀差】：客队[{a_cn}]下场 {am[1]}（比主队少休约{abs(diff):.0f}h；主[{h_cn}] {hm[1]}），警惕客队后程收力轮换。"
        if min(hm[0], am[0]) <= 84.0:
            return f"⏭️ 【密集双赛轮换窗】：两队踢完均面临短间隔背靠背（主[{h_cn}] {hm[1]} ｜ 客[{a_cn}] {am[1]}），重点盯临场首发轮换。"
    return ""


def _probe_official_xi_rotation(
    sess: requests.Session,
    m_cfg: Dict[str, Any],
    cur: Dict[str, Any],
) -> Tuple[bool, Optional[str]]:
    """
    One-time pre-kickoff (T-75..T-3) official starting-XI sentinel.
    Even if external odds haven't jumped >=1.5pp yet in the first 1-3 minutes after XI release,
    immediately alert if either side makes a heavy rotation (>=4 changes or >=3-player rotation asymmetry).
    Returns (both_XIs_comparable, optional_trigger_label).
    """
    slug = cur.get("espn_slug") or m_cfg.get("espn_slug") or ""
    eid = cur.get("espn_event_id") or ""
    h_tid = cur.get("espn_home_id") or ""
    a_tid = cur.get("espn_away_id") or ""
    if not (slug and eid and h_tid and a_tid):
        return (False, None)
    try:
        sr = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={eid}", timeout=5)
        if sr.status_code != 200:
            return (False, None)
        rosters = (sr.json() or {}).get("rosters") or []
        h_xi: List[str] = []
        a_xi: List[str] = []
        for rt in rosters:
            tid_c = str(((rt.get("team") or {}).get("id") or ""))
            starters = [
                (p.get("athlete") or {}).get("displayName", "")
                for p in (rt.get("roster") or [])
                if p.get("starter") and (p.get("athlete") or {}).get("displayName")
            ]
            if tid_c == str(h_tid):
                h_xi = starters
            elif tid_c == str(a_tid):
                a_xi = starters
        if len(h_xi) < 11 or len(a_xi) < 11:
            return (False, None)

        with ThreadPoolExecutor(max_workers=2) as ex:
            fh = ex.submit(_fetch_team_recent_4_stats, sess, slug, h_tid)
            fa = ex.submit(_fetch_team_recent_4_stats, sess, slug, a_tid)
            h4, a4 = fh.result(), fa.result()

        prev_h = set(h4.get("last_starters") or [])
        prev_a = set(a4.get("last_starters") or [])
        if any(len(team) != 11 for team in (prev_h, prev_a, set(h_xi), set(a_xi))):
            return (False, None)
        h_rot = len(prev_h - set(h_xi))
        a_rot = len(prev_a - set(a_xi))
        if max(h_rot, a_rot) >= 4 or abs(h_rot - a_rot) >= 3:
            return (
                True,
                f"官宣11v11首发首次出炉·大轮换预警 (主[{m_cfg['home_cn']}]换{h_rot}人 / 客[{m_cfg['away_cn']}]换{a_rot}人)",
            )
        return (True, None)
    except Exception:
        return (False, None)


def _extract_clean_cause_sentences(html_text: str, hc: str, ac: str) -> List[str]:
    """Extract at most 2 concise, high-signal injury/suspension/lineup sentences from an article."""
    cleaned_html = re.sub(
        r"<(?:script|style|noscript|nav|header|footer|aside)[^>]*>[\s\S]*?</(?:script|style|noscript|nav|header|footer|aside)>",
        " ",
        html_text,
        flags=re.I,
    )
    paras = re.findall(r"<(?:p|li)[^>]*>(.*?)</(?:p|li)>", cleaned_html, flags=re.S | re.I)
    hits: List[str] = []
    seen_norm = set()
    hc_l, ac_l = hc.lower(), ac.lower()
    for raw_p in paras:
        cp = _strip_search_garbage(re.sub(r"<[^>]+>", " ", raw_p))
        if not cp or "{" in cp or "}" in cp or len(cp) < 35:
            continue
        # Split paragraph into standalone sentences so we drop history/kickoff fluff
        sents = re.split(r"(?<=[.!?])\s+", cp)
        for sent in sents:
            s = _strip_search_garbage(sent)
            if not (32 <= len(s) <= 230):
                continue
            if BOILERPLATE_SENT_RE.search(s):
                continue
            if not (STRONG_SQUAD_CAUSE_RE.search(s) or REAL_RETURN_RE.search(s)):
                continue
            # Prefer sentences mentioning at least one club or specific injury/suspension term
            low_s = s.lower()
            has_club = (len(hc_l) >= 3 and hc_l in low_s) or (len(ac_l) >= 3 and ac_l in low_s)
            has_hard_inj = bool(re.search(r"\b(?:ruled\s+out|leave\s+out|left\s+out|suspend|red\s+card|sent\s+off|hamstring|knee|ankle|thigh|calf|groin|still\s+injured|remains?\s+sidelined|unavailable|miss(?:es|ing)?\s+(?:the\s+)?(?:match|game|clash))\b", low_s))
            if not (has_club or has_hard_inj):
                continue
            norm_k = re.sub(r"\W+", "", low_s)[:48]
            if norm_k in seen_norm:
                continue
            seen_norm.add(norm_k)
            hits.append(s)
            if len(hits) >= 2:
                return hits
    return hits


def _fetch_deep_team_news_excerpts(
    sess: requests.Session,
    en_home: str,
    en_away: str,
    now_dt: Optional[datetime] = None,
) -> List[Dict[str, str]]:
    """
    Real-time deep web article injury/suspension/lineup sentence extractor ($0 cost).
    Strictly filters out TV/streaming, preview SEO, old scores, transfer rumors, and boilerplate.
    """
    excerpts: List[Dict[str, str]] = []
    if not en_home or not en_away:
        return excerpts
    hc = _clean_en_search_name(en_home)
    ac = _clean_en_search_name(en_away)
    queries = [
        f"{hc} {ac} injury team news suspended",
        f'"{hc}" injury OR suspended OR "leave out" OR "ruled out"',
        f'"{ac}" injury OR suspended OR "leave out" OR "ruled out"',
    ]
    seen_urls = set()
    for q in queries:
        if len(excerpts) >= 4:
            break
        url = f"https://www.bing.com/news/search?q={urllib.parse.quote(q)}&format=rss"
        try:
            r = sess.get(url, timeout=6)
            if r.status_code != 200:
                continue
            root = ET.fromstring(r.content)
            for item in root.findall(".//item")[:6]:
                raw_title = (item.findtext("title") or "").strip()
                title = _strip_search_garbage(raw_title)
                desc = _strip_search_garbage(re.sub(r"<[^>]+>", " ", item.findtext("description") or ""))
                pub = (item.findtext("pubDate") or "").strip()
                link = (item.findtext("link") or "").strip()
                m_u = re.search(r"[?&]url=([^&]+)", link)
                real_u = urllib.parse.unquote(m_u.group(1)) if m_u else link
                if not real_u.startswith("http") or real_u in seen_urls:
                    continue
                if now_dt and not _is_recent_pubdate(pub, now_dt, max_age_days=4):
                    continue
                if not _is_quality_football_news(title, real_u, desc, now_dt):
                    continue
                seen_urls.add(real_u)

                body_hits: List[str] = []
                try:
                    ar = sess.get(real_u, timeout=4)
                    if ar.status_code == 200 and len(ar.text) > 800:
                        body_hits = _extract_clean_cause_sentences(ar.text, hc, ac)
                except Exception:
                    pass

                if body_hits:
                    excerpts.append({"title": title[:90], "body": " ".join(body_hits)[:340]})
                elif desc and len(desc) >= 35 and not BOILERPLATE_SENT_RE.search(desc):
                    if STRONG_SQUAD_CAUSE_RE.search(desc) or REAL_RETURN_RE.search(desc):
                        excerpts.append({"title": title[:90], "body": desc[:220]})
                if len(excerpts) >= 4:
                    break
        except Exception:
            continue
    return excerpts


def _search_google_news_rss(
    sess: requests.Session,
    query: str,
    lang: str = "en",
    now_dt: Optional[datetime] = None,
) -> List[Dict[str, str]]:
    if lang == "zh":
        url = f"https://www.bing.com/news/search?q={urllib.parse.quote(query)}&mkt=zh-CN&format=rss"
    else:
        url = f"https://news.google.com/rss/search?q={urllib.parse.quote(query)}&hl=en-US&gl=US&ceid=US:en"
    items_out: List[Dict[str, str]] = []
    try:
        r = sess.get(url, timeout=6)
        if r.status_code == 200 and r.text.strip():
            root = ET.fromstring(r.content)
            for item in root.findall(".//item"):
                raw_title = (item.findtext("title") or "").strip()
                source = (item.findtext("source") or "").strip()
                pub = (item.findtext("pubDate") or "").strip()
                desc = _strip_search_garbage(re.sub(r"<[^>]+>", " ", item.findtext("description") or ""))
                if now_dt and not _is_recent_pubdate(pub, now_dt, max_age_days=4):
                    continue
                if source and raw_title.endswith(f" - {source}"):
                    raw_title = raw_title[: -len(f" - {source}")].strip()
                title = _strip_search_garbage(raw_title)
                if not _is_quality_football_news(title, source, desc, now_dt):
                    continue
                pub_short = pub[:16] if pub else ""
                items_out.append({
                    "source": source or "体育媒体",
                    "title": title,
                    "pub": pub_short,
                    "lang": lang,
                })
                if len(items_out) >= 4:
                    break
    except Exception:
        pass
    return items_out


def _annotate_en_tags(en_text: str) -> str:
    tags = []
    low = (en_text or "").lower()
    if any(k in low for k in ("sacked", "dismissed", "part company", "parts company", "parted company", "caretaker", "interim manager", "interim boss", "interim coach", "interim head coach")):
        tags.append("换帅动态")
    if any(k in low for k in ("leave out", "left out", "excluded from", "dropped from", "omitted from")):
        tags.append("排除出名单")
    if any(k in low for k in ("ruled out", "injured", "injury", "sidelined", "absent", "still injured", "unavailable", "out for", "miss the", "misses", "missing")):
        tags.append("伤缺")
    if (
        "betting suspended" not in low
        and "odds suspended" not in low
        and any(k in low for k in ("suspend", "ban ", "banned", "red card", "sent off", "yellow card"))
    ):
        tags.append("停赛/染红")
    if any(k in low for k in ("doubt", "late fitness", "knock", "illness", "muscle fatigue")):
        tags.append("存疑/不适")
    if REAL_RETURN_RE.search(en_text or ""):
        tags.append("复出回归")
    return f"【{'/'.join(tags)}】" if tags else ""


def _polish_football_zh(zh: str) -> str:
    """Clean machine-translation football bloopers into crisp, readable Simplified Chinese."""
    s = (zh or "").strip()
    if not s:
        return ""
    # Regex-level fixes first
    regex_fixes = (
        (r"(?:雅虎体育)?搜索(?:搜索)+查询", ""),
        (r"Search\s+Search\s+(?:Search\s+)?Query", ""),
        (r"(?:狡猾的树队|整棵树队|棘手的树队|棘手之树)", "诺丁汉森林"),
        (r"([一-龥A-Za-z0-9]+)十一队", r"\1首发11人"),
        (r"首发十一人|首发十一(?!人)", "首发11人"),
        (r"(转会[^，。]*?)终止比赛", r"\1放弃追逐"),
        (r"在一月转会中终止比赛", "放弃一月引援追逐"),
        (r"确认的球队新闻", "伤停与首发动态"),
        (r"球队新闻", "伤停动态"),
        (r"转会报告", "转会传闻"),
        (r"伤病问题", "伤病"),
        (r"东道主", "主队"),
        (r"无法上场", "继续缺阵"),
        (r"被罚下场", "染红罚下"),
        (r"代表头号射手", "顶替头号射手"),
        (r"在转会传闻中排除了", "因转会传闻未征召"),
        (r"排除了", "未征召/排除"),
        (r"遭受新的伤病打击", "再遭伤病"),
        (r"漏洞百出的防守", "防线"),
        (r"从替补席上晋升", "替补顶上首发"),
        (r"德布鲁因", "德布劳内"),
        (r"(?:……|\.{3,})\s*$", ""),
    )
    for pat, repl in regex_fixes:
        s = re.sub(pat, repl, s, flags=re.I)
    s = re.sub(r"\s*([，。！？；：、）】」])\s*", r"\1", s)
    s = re.sub(r"\s*([（【「])\s*", r"\1", s)
    s = re.sub(r"\s{2,}", " ", s).strip()
    return s


def _translate_en_to_zh(en_text: str) -> str:
    """Zero-cost EN->ZH football translator: Google Translate GTX -> MyMemory fallback (handles 429 cleanly!)."""
    t = _strip_search_garbage(en_text)
    if not t:
        return ""
    if sum(1 for ch in t if "\u4e00" <= ch <= "\u9fff") >= max(6, len(t) // 5):
        return _polish_football_zh(t)
    key = t[:380]
    if key in _TR_CACHE:
        return _TR_CACHE[key]
    # 1) Primary: Google Translate GTX
    try:
        u = (
            "https://translate.googleapis.com/translate_a/single?client=gtx&sl=en&tl=zh-CN&dt=t&q="
            + urllib.parse.quote(key)
        )
        r = requests.get(u, headers={"User-Agent": HEADERS["User-Agent"]}, timeout=4)
        if r.status_code == 200:
            arr = r.json()
            if isinstance(arr, list) and arr and isinstance(arr[0], list):
                zh = "".join(seg[0] for seg in arr[0] if isinstance(seg, list) and seg and seg[0]).strip()
                if zh:
                    pol = _polish_football_zh(zh)
                    _TR_CACHE[key] = pol
                    return pol
    except Exception:
        pass
    # 2) Fallback: MyMemory free EN->ZH API (resilient when Google GTX returns HTTP 429!)
    try:
        mu = "https://api.mymemory.translated.net/get?langpair=en|zh-CN&q=" + urllib.parse.quote(key[:320])
        mr = requests.get(mu, headers={"User-Agent": HEADERS["User-Agent"]}, timeout=5)
        if mr.status_code == 200:
            zh_m = str(((mr.json() or {}).get("responseData") or {}).get("translatedText") or "").strip()
            if zh_m and "MYMEMORY WARNING" not in zh_m.upper():
                pol = _polish_football_zh(zh_m)
                _TR_CACHE[key] = pol
                return pol
    except Exception:
        pass
    return t


def _format_red_card_zh(rc_raw: str) -> str:
    s = (rc_raw or "").strip()
    s = re.sub(r"\bSecond Yellow(?: Card)?\b", "两黄变一红", s, flags=re.I)
    s = re.sub(r"\bRed Card\b", "直红", s, flags=re.I)
    return s


def _fetch_cloud_team_player_quant(sess: requests.Session, slug: str, team_id: str) -> Dict[str, Any]:
    """拉取球队官方现役花名册各项球员级统计（出场/首发/进球助攻/火力占比/射门射正/门将扑救率/黄红牌），用于查因邮件定量挂载与幽灵名单打假。"""
    out: Dict[str, Any] = {"summary_str": "", "by_name": {}, "roster_names_low": set()}
    if not slug or not team_id:
        return out
    try:
        r = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/teams/{team_id}/roster", timeout=6)
        if r.status_code != 200:
            return out
        athletes = r.json().get("athletes") or []
        rows = []
        tot_fp = 0.0
        for a in athletes:
            nm = str(a.get("displayName") or a.get("fullName") or "").strip()
            if not nm:
                continue
            snm = str(a.get("shortName") or nm).strip()
            pos = str((a.get("position") or {}).get("abbreviation") or "M").upper()
            smap: Dict[str, float] = {}
            cats = (((a.get("statistics") or {}).get("splits") or {}).get("categories")) or []
            for c in cats:
                for st in (c.get("stats") or []):
                    if st.get("name") and st.get("value") is not None:
                        try:
                            smap[st["name"]] = float(st["value"])
                        except (TypeError, ValueError):
                            pass
            apps = int(round(smap.get("appearances", 0)))
            subs = int(round(smap.get("subIns", 0)))
            starts = max(0, apps - subs)
            goals = int(round(smap.get("totalGoals", 0)))
            assists = int(round(smap.get("goalAssists", 0)))
            shots = int(round(smap.get("totalShots", 0)))
            sot = int(round(smap.get("shotsOnTarget", 0)))
            saves = int(round(smap.get("saves", 0)))
            conc = int(round(smap.get("goalsConceded", 0)))
            yc = int(round(smap.get("yellowCards", 0)))
            rc = int(round(smap.get("redCards", 0)))
            fp = goals + 0.7 * assists
            tot_fp += fp
            rows.append(dict(nm=nm, snm=snm, pos=pos, apps=apps, starts=starts, goals=goals, assists=assists,
                             shots=shots, sot=sot, saves=saves, conc=conc, yc=yc, rc=rc, fp=fp))
            out["roster_names_low"].add(nm.lower())
            out["roster_names_low"].add(snm.lower())

        denom = max(tot_fp, 1.0)
        for x in rows:
            fp_sh = x["fp"] / denom if tot_fp > 0 else 0.0
            card_s = f" 🟨{x['yc']}黄" if x["yc"] >= 4 else ""
            if x["rc"] >= 1:
                card_s += f" 🟥{x['rc']}红"
            if x["pos"] == "G":
                sv_p = f"({x['saves']/(x['saves']+x['conc'])*100:.0f}%)" if (x["saves"] + x["conc"]) > 0 else ""
                tag = f"{x['snm']}[G {x['apps']}出{x['starts']}首 扑救{x['saves']}{sv_p} 失{x['conc']}{card_s}]"
            else:
                sh_s = f" {x['shots']}射{x['sot']}正" if x["shots"] > 0 else ""
                fp_s = f"(占火力{fp_sh*100:.0f}%)" if fp_sh >= 0.15 else ""
                tag = f"{x['snm']}[{x['pos']} {x['apps']}出{x['starts']}首 {x['goals']}球{x['assists']}助{fp_s}{sh_s}{card_s}]"
            x["tag"] = tag
            out["by_name"][x["nm"].lower()] = tag
            out["by_name"][x["snm"].lower()] = tag

        gks = sorted([x for x in rows if x["pos"] == "G" and x["apps"] > 0], key=lambda x: (x["starts"], x["apps"]), reverse=True)
        atts = sorted([x for x in rows if x["pos"] != "G" and (x["goals"] + x["assists"] > 0 or x["shots"] >= 5)],
                      key=lambda x: (x["goals"] * 1.3 + x["assists"] * 0.9 + x["sot"] * 0.12 + x["starts"] * 0.08), reverse=True)[:2]
        segs = []
        if gks:
            segs.append("门将:" + gks[0]["tag"])
        if atts:
            segs.append("核心火力:" + " / ".join(a["tag"] for a in atts))
        out["summary_str"] = " · ".join(segs)
    except Exception:
        pass
    return out


def _annotate_player_with_quant(name: str, quant_map: Dict[str, Any]) -> str:
    low = (name or "").strip().lower()
    by_n = (quant_map or {}).get("by_name") or {}
    if low in by_n:
        return by_n[low]
    for k, v in by_n.items():
        if len(low) >= 4 and (low in k or k in low):
            return v
    return name


def _evaluate_strict_buy_point(
    *,
    m_cfg: Dict[str, Any],
    p_now: Sequence[float],
    dh_step: float,
    dd_step: float,
    da_step: float,
    dh_open: float,
    dd_open: float,
    da_open: float,
    spf: Sequence[Any],
    open_spf: Sequence[Any],
    rqspf: Sequence[Any],
    ext_now: Sequence[Any],
    h4: Dict[str, Any],
    a4: Dict[str, Any],
    home_record: str = "",
    away_record: str = "",
    fair_1x2: Optional[Sequence[float]] = None,
    weather_line: str = "",
    is_whipsaw: bool = False,
    h_inj_cnt: int = 0,
    a_inj_cnt: int = 0,
    pin_now: Optional[Sequence[Any]] = None,
    dk_now: Optional[Sequence[Any]] = None,
    lag_sniper_info: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """V5.0 Strict 5-Dimension Buy-Point & Favorite-Continuation Sporttery-Lag Sniper Gate.

    Core Alpha Focus:
      - Captures 'Opening Favorite + Continuing Sharp Odds/AH Drop + Sporttery Unchanged/Lagging SP'
        time-lag arbitrage windows (1.28 <= SP <= 2.25) BEFORE Sporttery slashes its fixed odds.
    Eliminates 4 classes of false buy alerts:
      1) Dead-cat bounce noise (step >= +1.2pp while cumulative move vs opener <= 0, e.g. Tue005 Lincoln);
      2) Leaky-defense / bottom-table / injury-ravaged +1 underdogs (<60% unbeaten prob, PPG<=1.08, GA>=1.55, >=4 injuries);
      3) Heavy-favorite drop traps where underdog ±1 unbeaten prob is still <50% (e.g. Tue006 Middlesbrough vs Bolton 31.6%);
      4) Already-shaved Sporttery odds (cut >= 3.5%~4.5% without remaining CLV) or reversing whipsaw traps.
    """
    h_cn, a_cn = m_cfg.get("home_cn", "主队"), m_cfg.get("away_cn", "客队")
    rq = m_cfg.get("rq")
    pw, pd, pl = float(p_now[0]) / 100.0, float(p_now[1]) / 100.0, float(p_now[2]) / 100.0
    sw, sd, sl = float(spf[0]), float(spf[1]), float(spf[2])
    ret_h = round(pw * sw * 100.0, 1)
    ret_d = round(pd * sd * 100.0, 1)
    ret_a = round(pl * sl * 100.0, 1)

    osw = float(open_spf[0]) if len(open_spf) == 3 else sw
    osl = float(open_spf[2]) if len(open_spf) == 3 else sl
    cut_h_pct = ((sw - osw) / max(osw, 1.01)) * 100.0
    cut_a_pct = ((sl - osl) / max(osl, 1.01)) * 100.0
    cut_h_abs = round(sw - osw, 2)
    cut_a_abs = round(sl - osl, 2)
    exp_jczq_h = round(0.878 / max(pw, 0.08), 2)
    exp_jczq_a = round(0.878 / max(pl, 0.08), 2)
    cushion_h = round(sw - exp_jczq_h, 2)
    cushion_a = round(sl - exp_jczq_a, 2)
    is_lag_sniper = False
    lag_window_banner = ""

    rq_ret_val: Optional[float] = None
    rq_ret_txt = ""
    if len(rqspf) == 3 and rq in (1, -1):
        if rq == 1:
            rq_ret_val = round((pw + pd) * float(rqspf[0]) * 100.0, 1)
            rq_ret_txt = f" ｜ (+1)让胜@{float(rqspf[0]):.2f}（主不败{(pw+pd)*100:.1f}%，返还{rq_ret_val}%）"
        else:
            rq_ret_val = round((pl + pd) * float(rqspf[2]) * 100.0, 1)
            rq_ret_txt = f" ｜ (-1)让负@{float(rqspf[2]):.2f}（客不败{(pl+pd)*100:.1f}%，返还{rq_ret_val}%）"

    hw = _parse_wdl(home_record)
    aw = _parse_wdl(away_record)
    h_ppg = ((3.0 * hw[0] + hw[1]) / sum(hw)) if (hw and sum(hw) >= 6) else None
    a_ppg = ((3.0 * aw[0] + aw[1]) / sum(aw)) if (aw and sum(aw) >= 6) else None
    h_slump = bool(h_ppg is not None and h_ppg <= 1.08 and hw is not None and hw[2] >= hw[0] + 4)
    a_slump = bool(a_ppg is not None and a_ppg <= 1.08 and aw is not None and aw[2] >= aw[0] + 4)

    h_leaky = bool(
        (h4.get("clean_ga_avg") is not None and float(h4["clean_ga_avg"]) >= 1.55)
        or (h4.get("avg_shots_against") is not None and float(h4["avg_shots_against"]) >= 15.8)
    )
    a_leaky = bool(
        (a4.get("clean_ga_avg") is not None and float(a4["clean_ga_avg"]) >= 1.55)
        or (a4.get("avg_shots_against") is not None and float(a4["avg_shots_against"]) >= 15.8)
    )
    h_red = bool(h4.get("last_red_cards"))
    a_red = bool(a4.get("last_red_cards"))
    h_heavy_inj = h_inj_cnt >= 4
    a_heavy_inj = a_inj_cnt >= 4

    severe_wx = bool(weather_line and str(weather_line).startswith("🌧️"))
    draw_squeeze = (dd_step >= 1.5 or dd_open >= 1.8)

    # Dual-book disagreement guard: if both Pinnacle & DraftKings exist, check they don't strongly diverge (>4.5pp)
    dual_diverge = False
    if pin_now and dk_now and len(pin_now) == 3 and len(dk_now) == 3:
        pp = devig_power([float(x) for x in pin_now])
        dp = devig_power([float(x) for x in dk_now])
        if max(abs(pp[0] - dp[0]), abs(pp[2] - dp[2])) * 100.0 >= 5.0:
            dual_diverge = True

    # Step triggers vs Cumulative Opener Steam & Favorite-Continuation Sporttery-Lag Sniper triggers
    p_open_h_est = (pw * 100.0) - dh_open
    p_open_a_est = (pl * 100.0) - da_open
    was_open_fav_h = p_open_h_est >= p_open_a_est + 4.5 and p_open_h_est >= 39.5
    was_open_fav_a = p_open_a_est >= p_open_h_est + 4.5 and p_open_a_est >= 39.5

    jczq_h_uncut = (cut_h_pct > -1.8 and cut_h_abs >= -0.03) or (ret_h >= 91.5 and cushion_h >= 0.05 and cut_h_pct > -3.5)
    jczq_a_uncut = (cut_a_pct > -1.8 and cut_a_abs >= -0.03) or (ret_a >= 91.5 and cushion_a >= 0.05 and cut_a_pct > -3.5)

    lag_h_hit = bool(
        (lag_sniper_info and lag_sniper_info.get("side_idx") == 0)
        or (was_open_fav_h and jczq_h_uncut and dh_open >= 1.8 and dh_step >= 0.65 and (not dual_diverge))
    )
    lag_a_hit = bool(
        (lag_sniper_info and lag_sniper_info.get("side_idx") == 2)
        or (was_open_fav_a and jczq_a_uncut and da_open >= 1.8 and da_step >= 0.65 and (not dual_diverge))
    )

    home_step_in = dh_step >= 1.2 or (dh_step >= 0.8 and dh_open >= 2.0) or lag_h_hit
    away_step_in = da_step >= 1.2 or (da_step >= 0.8 and da_open >= 2.0) or lag_a_hit
    draw_only_in = (dd_step >= 1.6 or (dd_step >= 1.0 and dd_open >= 2.2)) and not (home_step_in or away_step_in)

    home_true_steam = (
        ((dh_step >= 1.2 and dh_open >= 1.5) or (dh_step >= 0.8 and dh_open >= 2.4) or lag_h_hit)
        and (not dual_diverge)
    )
    away_true_steam = (
        ((da_step >= 1.2 and da_open >= 1.5) or (da_step >= 0.8 and da_open >= 2.4) or lag_a_hit)
        and (not dual_diverge)
    )
    home_unb_steam = ((dh_step + dd_step) >= 1.3 and (dh_open + dd_open) >= 1.8 and dh_open >= -0.6) and (not dual_diverge)
    away_unb_steam = ((da_step + dd_step) >= 1.3 and (da_open + dd_open) >= 1.8 and da_open >= -0.6) and (not dual_diverge)

    alert_tier = "NORMAL"
    result_pick: Optional[str] = None
    golden_buy_desc = ""
    extra_tier_desc = ""

    # 0) Whipsaw reversal -> pure trap warning
    if is_whipsaw:
        alert_tier = "WARNING_ONLY"
        extra_tier_desc = "外盘出现先拉后砸反转走势，资金分歧剧烈，严禁追买"
    # 1) Heavy Favorite Drop Trap (e.g. Tue006 Middlesbrough pw=68.4% dropping -2.8pp while Bolton +1 is still only 31.6% < 50%)
    elif pw >= 0.57 and (dh_step <= -1.1 or dh_open <= -2.2) and (pl + pd) < 0.50:
        alert_tier = "FAV_DROP_NO_BET"
        extra_tier_desc = (
            f"强队主[{h_cn}]遭外盘退水退盘(较初盘{dh_open:+.1f}pp，禁追穿盘与@{sw:.2f}低赔)，"
            f"但客[{a_cn}]不败真率仅{(pl+pd)*100:.1f}%<50%硬红线同样严禁反买，本场正反皆不买！"
        )
    elif pl >= 0.57 and (da_step <= -1.1 or da_open <= -2.2) and (pw + pd) < 0.50:
        alert_tier = "FAV_DROP_NO_BET"
        extra_tier_desc = (
            f"强队客[{a_cn}]遭外盘退水退盘(较初盘{da_open:+.1f}pp，禁追穿盘与@{sl:.2f}低赔)，"
            f"但主[{h_cn}]不败真率仅{(pw+pd)*100:.1f}%<50%硬红线同样严禁反买，本场正反皆不买！"
        )
    # 2) Pure Draw Compression -> draw moat reminder, NEVER naked 28% single draw buy!
    elif draw_only_in:
        alert_tier = "WARNING_ONLY"
        extra_tier_desc = f"资金单边压缩平局(平真率{pd*100:.1f}%，较初盘{dd_open:+.1f}pp)，闷平风险极高，禁裸买独赢"
    # 3) Home-side movement audit
    elif home_step_in or (rq == 1 and (dh_step + dd_step) >= 1.2):
        h_inv = len(ext_now) == 3 and sw > float(ext_now[0])
        harm_hd = 1.0 / (1.0 / sw + 1.0 / sd)
        ret_hd = round((pw + pd) * harm_hd * 100.0, 1)
        h_lag_value_ok = bool(
            lag_h_hit
            and 1.25 <= sw <= 2.30
            and pw >= 0.48
            and (
                (ret_h >= 89.6 and cushion_h >= 0.03)
                or (sw < 1.48 and pw >= 0.58 and ret_h >= 89.0 and dh_open >= 2.0 and cut_h_pct >= -1.0)
                or h_inv
            )
        )
        if h4.get("low_poss_bubble") and not (rq == 1 and h4.get("iron_counter_shield")):
            alert_tier = "BUBBLE_WARN"
            extra_tier_desc = (
                f"主[{h_cn}]近5轮中位数控球{h4.get('avg_poss')}%/射门{h4.get('avg_shots')}:{h4.get('avg_shots_against')}"
                f"属被围殴场面泡沫，禁当稳胆追买"
            )
        elif (
            home_true_steam
            and (
                h_lag_value_ok
                or (pw >= 0.52 and sw >= 1.48 and (ret_h >= 92.0 or (h_inv and ret_h >= 90.0)) and cut_h_pct > -4.5)
            )
            and (not h_slump)
            and (not h_red)
            and (not h_heavy_inj)
            and (not (h4.get("clean_ga_avg") is not None and float(h4["clean_ga_avg"]) >= 1.85))
        ):
            ah_note = f" · {lag_sniper_info['ah_note']}" if (lag_sniper_info and lag_sniper_info.get("ah_note")) else ""
            cut_st = "竞彩较初盘未变!" if abs(cut_h_abs) <= 0.01 else f"竞彩仅微调{cut_h_abs:+.2f}"
            cush_txt = f"，预计体彩将补砍至~@{exp_jczq_h:.2f}(抢+{cushion_h:.2f}时间差)" if cushion_h >= 0.03 else ""
            if severe_wx or draw_squeeze or (pw < 0.52 and (pw + pd) >= 0.75 and ret_hd >= 88.8):
                if ret_hd >= 88.8 and (pw + pd) >= 0.74:
                    alert_tier = "GOLDEN_BUY"
                    result_pick = "HOME"
                    is_lag_sniper = bool(jczq_h_uncut)
                    golden_buy_desc = (
                        f"主不败[胜@{sw:.2f}+平@{sd:.2f}] / 博单挑主胜@{sw:.2f}"
                        f"(真率{(pw+pd)*100:.1f}%/主返{ret_h}%·{cut_st})"
                    )
                    if is_lag_sniper:
                        lag_window_banner = (
                            f"⚡ 顺势时间差窗口：主队[{h_cn}]盘口本就看好且外盘继续降赔(初→现{dh_open:+.1f}pp{ah_note})，"
                            f"{cut_st}{cush_txt}！"
                        )
                else:
                    alert_tier = "WARNING_ONLY"
                    extra_tier_desc = f"主[{h_cn}]遇大雨/平局压缩需配防平，但[胜+平]返还{ret_hd}%偏低，不列买点"
            else:
                alert_tier = "GOLDEN_BUY"
                result_pick = "HOME"
                is_lag_sniper = bool(jczq_h_uncut)
                golden_buy_desc = (
                    f"0球主胜@{sw:.2f}(真率{pw*100:.1f}%/返{ret_h}%{'·倒挂外盘!' if h_inv else ''}"
                    f"{'·' + cut_st if is_lag_sniper else '·已过五维硬审'})"
                )
                if is_lag_sniper:
                    lag_window_banner = (
                        f"⚡ 顺势时间差窗口：主队[{h_cn}]盘口本就看好且外盘继续降赔(初→现{dh_open:+.1f}pp{ah_note})，"
                        f"{cut_st}{cush_txt}！"
                    )
        elif rq == 1 and rq_ret_val is not None:
            vetoes: List[str] = []
            if not home_unb_steam:
                vetoes.append(f"外盘较初盘未形成净流入(初→现主{dh_open:+.1f}pp，属回调杂波)")
            if (pw + pd) < 0.60:
                vetoes.append(f"主不败真率{(pw+pd)*100:.1f}%<60%稳胆线(去偏后属五五开鸡肋盘)")
            if h_leaky:
                vetoes.append("主队近5轮防线高危漏勺(均失≥1.55球或被射≥15.8次)，禁买漏勺受让")
            if h_slump:
                vetoes.append(f"主队赛季场均仅{h_ppg:.2f}分属保级弱旅，硬底盘不足")
            if h_red or h_heavy_inj:
                vetoes.append("主队存在红牌停赛或≥4名伤兵扎堆，阵容残缺")
            if fair_1x2 and (float(fair_1x2[0]) + float(fair_1x2[1])) < 52.0:
                vetoes.append("主队赛季纯战绩公允不败率<52%，基本面劣势")
            if rq_ret_val < 91.5 or float(rqspf[0]) < 1.38:
                vetoes.append(f"(+1)让胜返还率{rq_ret_val}%未达91.5%滞后红利线")
            if not vetoes:
                alert_tier = "GOLDEN_BUY"
                result_pick = "HOME_OR_DRAW"
                sh_t = "·🛡️防反铁盾" if h4.get("iron_counter_shield") else ""
                golden_buy_desc = f"(+1)让胜@{float(rqspf[0]):.2f}(主不败{(pw+pd)*100:.1f}%/返{rq_ret_val}%{sh_t}·已过五维硬审)"
            else:
                alert_tier = "DOG_VETO_WARN"
                extra_tier_desc = f"否决(+1)让胜买点：{'；'.join(vetoes[:2])}"
        elif cut_h_pct <= -4.5 or ret_h < 88.5:
            alert_tier = "WARNING_ONLY"
            extra_tier_desc = f"体彩主胜已砍水({cut_h_pct:+.1f}%，主返{ret_h}%)，无追高性价比"
        elif pw < 0.52:
            alert_tier = "LONGSHOT_WATCH"
            extra_tier_desc = f"主胜真率仅{pw*100:.1f}%<52%主胆底线（不构成单挑稳胆买点，仅作盘路观察）"
    # 4) Away-side movement audit
    elif away_step_in or (rq == -1 and (da_step + dd_step) >= 1.2):
        a_inv = len(ext_now) == 3 and sl > float(ext_now[2])
        harm_ad = 1.0 / (1.0 / sl + 1.0 / sd)
        ret_ad = round((pl + pd) * harm_ad * 100.0, 1)
        a_lag_value_ok = bool(
            lag_a_hit
            and 1.25 <= sl <= 2.25
            and pl >= 0.50
            and (
                (ret_a >= 89.8 and cushion_a >= 0.03)
                or (sl < 1.48 and pl >= 0.60 and ret_a >= 89.2 and da_open >= 2.2 and cut_a_pct >= -1.0)
                or a_inv
            )
        )
        if a4.get("low_poss_bubble") and not (rq == -1 and a4.get("iron_counter_shield")):
            alert_tier = "BUBBLE_WARN"
            extra_tier_desc = (
                f"客[{a_cn}]近5轮中位数控球{a4.get('avg_poss')}%/射门{a4.get('avg_shots')}:{a4.get('avg_shots_against')}"
                f"属被围殴场面泡沫，禁当稳胆追买"
            )
        elif (
            away_true_steam
            and (
                a_lag_value_ok
                or (pl >= 0.56 and sl >= 1.48 and (ret_a >= 92.0 or (a_inv and ret_a >= 90.0)) and cut_a_pct > -4.5)
            )
            and (not a_slump)
            and (not a_red)
            and (not a_heavy_inj)
            and (not (a4.get("clean_ga_avg") is not None and float(a4["clean_ga_avg"]) >= 1.85))
        ):
            ah_note = f" · {lag_sniper_info['ah_note']}" if (lag_sniper_info and lag_sniper_info.get("ah_note")) else ""
            cut_st = "竞彩较初盘未变!" if abs(cut_a_abs) <= 0.01 else f"竞彩仅微调{cut_a_abs:+.2f}"
            cush_txt = f"，预计体彩将补砍至~@{exp_jczq_a:.2f}(抢+{cushion_a:.2f}时间差)" if cushion_a >= 0.03 else ""
            if severe_wx or draw_squeeze or (pl < 0.56 and (pl + pd) >= 0.75 and ret_ad >= 88.8):
                if ret_ad >= 88.8 and (pl + pd) >= 0.75:
                    alert_tier = "GOLDEN_BUY"
                    result_pick = "AWAY"
                    is_lag_sniper = bool(jczq_a_uncut)
                    golden_buy_desc = (
                        f"客不败[负@{sl:.2f}+平@{sd:.2f}] / 博单挑客胜@{sl:.2f}"
                        f"(真率{(pl+pd)*100:.1f}%/客返{ret_a}%·{cut_st})"
                    )
                    if is_lag_sniper:
                        lag_window_banner = (
                            f"⚡ 顺势时间差窗口：客队[{a_cn}]盘口本就看好且外盘继续降赔(初→现{da_open:+.1f}pp{ah_note})，"
                            f"{cut_st}{cush_txt}！"
                        )
                else:
                    alert_tier = "WARNING_ONLY"
                    extra_tier_desc = f"客[{a_cn}]遇大雨/平局压缩需配防平，但[负+平]返还{ret_ad}%偏低，不列买点"
            else:
                alert_tier = "GOLDEN_BUY"
                result_pick = "AWAY"
                is_lag_sniper = bool(jczq_a_uncut)
                golden_buy_desc = (
                    f"0球客胜@{sl:.2f}(真率{pl*100:.1f}%/返{ret_a}%{'·倒挂外盘!' if a_inv else ''}"
                    f"{'·' + cut_st if is_lag_sniper else '·已过五维硬审'})"
                )
                if is_lag_sniper:
                    lag_window_banner = (
                        f"⚡ 顺势时间差窗口：客队[{a_cn}]盘口本就看好且外盘继续降赔(初→现{da_open:+.1f}pp{ah_note})，"
                        f"{cut_st}{cush_txt}！"
                    )
        elif rq == -1 and rq_ret_val is not None:
            vetoes = []
            if not away_unb_steam:
                vetoes.append(f"外盘较初盘未形成净流入(初→现客{da_open:+.1f}pp，属回调杂波)")
            if (pl + pd) < 0.60:
                vetoes.append(f"客不败真率{(pl+pd)*100:.1f}%<60%稳胆线(去偏后属五五开鸡肋盘)")
            if a_leaky:
                vetoes.append("客队近5轮防线高危漏勺(均失≥1.55球或被射≥15.8次)，禁买漏勺受让")
            if a_slump:
                vetoes.append(f"客队赛季场均仅{a_ppg:.2f}分属保级弱旅，硬底盘不足")
            if a_red or a_heavy_inj:
                vetoes.append("客队存在红牌停赛或≥4名伤兵扎堆，阵容残缺")
            if fair_1x2 and (float(fair_1x2[2]) + float(fair_1x2[1])) < 52.0:
                vetoes.append("客队赛季纯战绩公允不败率<52%，基本面劣势")
            if rq_ret_val < 91.5 or float(rqspf[2]) < 1.38:
                vetoes.append(f"(-1)让负返还率{rq_ret_val}%未达91.5%滞后红利线")
            if not vetoes:
                alert_tier = "GOLDEN_BUY"
                result_pick = "AWAY_OR_DRAW"
                sh_t = "·🛡️防反铁盾" if a4.get("iron_counter_shield") else ""
                golden_buy_desc = f"(-1)让负@{float(rqspf[2]):.2f}(客不败{(pl+pd)*100:.1f}%/返{rq_ret_val}%{sh_t}·已过五维硬审)"
            else:
                alert_tier = "DOG_VETO_WARN"
                extra_tier_desc = f"否决(-1)让负买点：{'；'.join(vetoes[:2])}"
        elif cut_a_pct <= -4.5 or ret_a < 88.5:
            alert_tier = "WARNING_ONLY"
            extra_tier_desc = f"体彩客胜已砍水({cut_a_pct:+.1f}%，客返{ret_a}%)，无追高性价比"
        elif pl < 0.56:
            alert_tier = "LONGSHOT_WATCH"
            extra_tier_desc = f"客胜真率仅{pl*100:.1f}%<56%客场稳胆底线（不构成单挑买点，仅作盘路观察）"

    # Build strictly consistent ev_summary (NEVER claim a vetoed/longshot option is a '高返还买点'!)
    if alert_tier == "GOLDEN_BUY":
        ev_summary = f"✅ 通过五维硬审买点：{golden_buy_desc}"
    elif alert_tier in ("FAV_DROP_NO_BET", "DOG_VETO_WARN", "BUBBLE_WARN", "WARNING_ONLY", "LONGSHOT_WATCH") and extra_tier_desc:
        ev_summary = f"🛑 买点硬审未通过：{extra_tier_desc}"
    else:
        ev_summary = "竞彩水位处于常规抽水区间，未触发高返稳胆买点"

    spf_traj_txt = f"初{list(open_spf)}→现{list(spf)}" if (len(open_spf) == 3 and list(open_spf) != list(spf)) else f"{list(spf)}(较体彩初盘未变)"
    if home_step_in and len(open_spf) == 3:
        cut_h = round(sw - osw, 2)
        cut_tag = f"🟢较体彩初盘@{osw:.2f}未砍水" if cut_h >= -0.01 else f"🔻较体彩初盘@{osw:.2f}已砍{abs(cut_h):.2f}"
        inv_tag = "，且倒挂高于外盘！" if (len(ext_now) == 3 and sw > float(ext_now[0])) else ""
        lag_note = f"体彩0球={spf_traj_txt}（{cut_tag} ｜ 主返{ret_h}%{inv_tag} / 客返{ret_a}%）{rq_ret_txt}"
    elif away_step_in and len(open_spf) == 3:
        cut_a = round(sl - osl, 2)
        cut_tag = f"🟢较体彩初盘@{osl:.2f}未砍水" if cut_a >= -0.01 else f"🔻较体彩初盘@{osl:.2f}已砍{abs(cut_a):.2f}"
        inv_tag = "，且倒挂高于外盘！" if (len(ext_now) == 3 and sl > float(ext_now[2])) else ""
        lag_note = f"体彩0球={spf_traj_txt}（{cut_tag} ｜ 主返{ret_h}% / 客返{ret_a}%{inv_tag}）{rq_ret_txt}"
    else:
        lag_note = f"体彩0球={spf_traj_txt}（主返{ret_h}% / 客返{ret_a}%）{rq_ret_txt}"

    return {
        "alert_tier": alert_tier,
        "result_pick": result_pick,
        "golden_buy_desc": golden_buy_desc,
        "extra_tier_desc": extra_tier_desc,
        "ev_summary": ev_summary,
        "lag_note": lag_note,
        "is_lag_sniper": is_lag_sniper,
        "lag_window_banner": lag_window_banner,
    }


def investigate_external_move_reason(
    sess: requests.Session,
    m_cfg: Dict[str, Any],
    cur: Dict[str, Any],
    base: Dict[str, Any],
    prev: Dict[str, Any],
    now_dt: datetime,
    trigger_label: str = "",
    lag_sniper_info: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """
    Deep Multi-Dimensional Root-Cause Investigator (V3.0 Clean Chinese Causal Engine).
    """
    code = m_cfg["jczq_num"]
    h_cn, a_cn = m_cfg["home_cn"], m_cfg["away_cn"]
    eh = cur.get("en_home") or h_cn
    ea = cur.get("en_away") or a_cn
    eh_clean = _clean_en_search_name(eh)
    ea_clean = _clean_en_search_name(ea)
    slug = cur.get("espn_slug") or m_cfg.get("espn_slug") or ""
    eid = cur.get("espn_event_id") or ""
    h_tid = cur.get("espn_home_id") or ""
    a_tid = cur.get("espn_away_id") or ""

    if not cur.get("is_live_ext"):
        # A real XI event can arrive while all external feeds are down.
        return {
            "code": code, "match_title": f"{code} [{m_cfg['league']}] {h_cn} vs {a_cn}",
            "move_dir_summary": "本轮无可核实外盘", "odds_path_line": "外盘待核",
            "nature_verdict": "缺少实时报价，不判断变盘", "recent_form_line": "待核",
            "dual_book_line": "待核", "lineup_line": trigger_label, "news_items": [],
            "lag_note": "盘口未核实，不计算返还率", "alert_tier": "UNVERIFIED",
            "has_official_xi": "官宣11v11" in trigger_label, "xi_comparable": "官宣11v11" in trigger_label,
            "result_pick": None,
        }
    p_now = cur["ext_probs_pct"]
    p_prev = prev.get("ext_probs_pct") or p_now
    p_open = [round(x * 100.0, 1) for x in devig_power(cur["ext_open_1x2"])] if cur.get("ext_open_1x2") else (base.get("ext_probs_pct") or p_now)

    dh_step = round(p_now[0] - p_prev[0], 1)
    dd_step = round(p_now[1] - p_prev[1], 1)
    da_step = round(p_now[2] - p_prev[2], 1)
    dh_open = round(p_now[0] - p_open[0], 1)
    dd_open = round(p_now[1] - p_open[1], 1)
    da_open = round(p_now[2] - p_open[2], 1)

    is_ou_trig = "大小球" in (trigger_label or "")
    is_ah_trig = "亚盘" in (trigger_label or "")
    is_draw_trig = "平局赔率" in (trigger_label or "")
    if is_draw_trig or (dd_step >= 1.8 and dd_step > max(dh_step, da_step)):
        move_dir_summary = f"资金单独流向【平局】（平局真率本次 {dd_step:+.1f}pp / 较初盘 {dd_open:+.1f}pp，需高度警惕闷平握手言和）"
    elif is_ou_trig and abs(dh_step) < 0.8 and abs(da_step) < 0.8:
        prev_ou = prev.get("ou")
        cur_ou = cur.get("ou")
        if prev_ou and cur_ou and float(cur_ou[0]) < float(prev_ou[0]):
            move_dir_summary = f"大小球线压低（{prev_ou[0]:g}→{cur_ou[0]:g}球，市场看低进球数/进攻端受挫或偏保守）"
        elif prev_ou and cur_ou and float(cur_ou[0]) > float(prev_ou[0]):
            move_dir_summary = f"大小球线抬高（{prev_ou[0]:g}→{cur_ou[0]:g}球，防线缺人或对攻预期升温）"
        else:
            move_dir_summary = "大小球盘口调整（胜平负概率暂未大幅变动）"
    elif is_ah_trig and abs(dh_step) < 0.8 and abs(da_step) < 0.8:
        prev_ah = prev.get("ah")
        cur_ah = cur.get("ah")
        ah_txt = f"{prev_ah[0]:+g}→{cur_ah[0]:+g}" if (prev_ah and cur_ah) else "让球线变动"
        lean = "偏向主队" if (prev_ah and cur_ah and float(cur_ah[0]) < float(prev_ah[0])) else "偏向客队"
        move_dir_summary = f"亚盘让球线变动（{ah_txt}，{lean}；较上次胜平负真率 主{dh_step:+.1f}pp/客{da_step:+.1f}pp，较初盘 主{dh_open:+.1f}pp/客{da_open:+.1f}pp）"
    elif dh_step <= -0.8 or da_step >= 0.8:
        move_dir_summary = f"本次资金流向【客队 {a_cn}】（较上次 主{dh_step:+.1f}pp / 客{da_step:+.1f}pp）"
    elif dh_step >= 0.8 or da_step <= -0.8:
        move_dir_summary = f"本次资金流向【主队 {h_cn}】（较上次 主{dh_step:+.1f}pp / 客{da_step:+.1f}pp）"
    elif dh_open <= -1.2 or da_open >= 1.2:
        move_dir_summary = f"累计资金偏向【客队 {a_cn}】（较初盘 主{dh_open:+.1f}pp / 客{da_open:+.1f}pp）"
    elif dh_open >= 1.2 or da_open <= -1.2:
        move_dir_summary = f"累计资金偏向【主队 {h_cn}】（较初盘 主{dh_open:+.1f}pp / 客{da_open:+.1f}pp）"
    else:
        move_dir_summary = "外盘水口微调（暂未形成明显单边方向）"

    ko_dt = parse_cst(m_cfg.get("kickoff_cst", ""))
    hrs_to_ko = round((ko_dt - now_dt).total_seconds() / 3600.0, 1) if ko_dt else None

    # Concurrent HTTP fetches (query BOTH clubs symmetrically — never assume which side was hurt before reading the text!)
    with ThreadPoolExecutor(max_workers=9) as ex:
        f_h4 = ex.submit(_fetch_team_recent_4_stats, sess, slug, h_tid)
        f_a4 = ex.submit(_fetch_team_recent_4_stats, sess, slug, a_tid)
        f_cup = ex.submit(_check_midweek_cup_load, sess, h_tid, a_tid, h_cn, a_cn, eh, ea, now_dt)
        f_fwd = ex.submit(_check_forward_96h_sandwich, sess, slug, h_tid, a_tid, h_cn, a_cn, eh, ea, ko_dt)
        f_wx = ex.submit(_check_kickoff_weather, sess, eh, h_cn, ko_dt)
        f_deep = ex.submit(_fetch_deep_team_news_excerpts, sess, eh, ea, now_dt)
        f_n_home = ex.submit(
            _search_google_news_rss,
            sess,
            f'"{eh_clean}" (soccer OR football) (injury OR injured OR "ruled out" OR "leave out" OR "left out" OR suspended OR doubt) when:3d',
            "en",
            now_dt,
        )
        f_n_away = ex.submit(
            _search_google_news_rss,
            sess,
            f'"{ea_clean}" (soccer OR football) (injury OR injured OR "ruled out" OR "leave out" OR "left out" OR suspended OR doubt) when:3d',
            "en",
            now_dt,
        )
        f_n_zh = ex.submit(
            _search_google_news_rss,
            sess,
            f"{h_cn} {a_cn} 伤停 OR 缺阵 OR 停赛 OR 复出",
            "zh",
            now_dt,
        )
        h4 = f_h4.result()
        a4 = f_a4.result()
        cup_load_line = f_cup.result()
        forward_sandwich_line = f_fwd.result()
        weather_line = f_wx.result()
        deep_excerpts = f_deep.result()
        news_home_raw = f_n_home.result()
        news_away_raw = f_n_away.result()
        news_zh_raw = f_n_zh.result()

    timeline_line, is_whipsaw = _analyze_timeline_slope(cur, base, h_cn, a_cn)

    # Check last-round red card suspensions!
    red_parts = []
    if h4.get("last_red_cards"):
        red_parts.append(f"主队[{h_cn}]上轮染红停赛：{', '.join(_format_red_card_zh(x) for x in h4['last_red_cards'])}")
    if a4.get("last_red_cards"):
        red_parts.append(f"客队[{a_cn}]上轮染红停赛：{', '.join(_format_red_card_zh(x) for x in a4['last_red_cards'])}")
    red_card_line = "🟥 " + " ｜ ".join(red_parts) if red_parts else ""

    # Check today's match ESPN summary (official 11v11 starters + listed injuries) & official player-level stats
    h_pquant = _fetch_cloud_team_player_quant(sess, slug, str(h_tid)) if (slug and h_tid) else {"summary_str": "", "by_name": {}}
    a_pquant = _fetch_cloud_team_player_quant(sess, slug, str(a_tid)) if (slug and a_tid) else {"summary_str": "", "by_name": {}}
    pq_parts = []
    if h_pquant.get("summary_str"):
        pq_parts.append(f"主[{h_cn}] {h_pquant['summary_str']}")
    if a_pquant.get("summary_str"):
        pq_parts.append(f"客[{a_cn}] {a_pquant['summary_str']}")
    player_quant_line = "👤 现役核心球员各项数据：" + " ｜ ".join(pq_parts) if pq_parts else ""

    lineup_line = ""
    lineup_short_summary = ""
    espn_inj_line = ""
    has_official_xi = False
    xi_comparable = False
    h_espn_inj_cnt = 0
    a_espn_inj_cnt = 0

    if slug and eid:
        try:
            sr = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={eid}", timeout=6)
            if sr.status_code == 200:
                sdata = sr.json()
                rosters = sdata.get("rosters") or []
                starter_diffs = []
                rot_counts: Dict[str, int] = {}
                for r_t in rosters:
                    tid_cur = str((r_t.get("team") or {}).get("id") or "")
                    t_starters = [
                        (p.get("athlete") or {}).get("displayName", "")
                        for p in (r_t.get("roster") or [])
                        if p.get("starter") and (p.get("athlete") or {}).get("displayName")
                    ]
                    if len(set(t_starters)) == 11 and tid_cur and tid_cur in (str(h_tid), str(a_tid)):
                        is_home_t = tid_cur == str(h_tid)
                        ref_4 = h4 if is_home_t else a4
                        ref_pq = h_pquant if is_home_t else a_pquant
                        t_label = f"主队[{h_cn}]" if is_home_t else f"客队[{a_cn}]"
                        prev_xi = set(ref_4.get("last_starters") or [])
                        cur_xi = set(t_starters)
                        if len(prev_xi) == 11:
                            dropped = sorted(prev_xi - cur_xi)
                            added = sorted(cur_xi - prev_xi)
                            rot_counts["home" if is_home_t else "away"] = len(dropped)
                            drop_q = [_annotate_player_with_quant(x, ref_pq) for x in dropped]
                            add_q = [_annotate_player_with_quant(x, ref_pq) for x in added]
                            starter_diffs.append(
                                f"{t_label}较上轮轮换{len(dropped)}人（撤下: {', '.join(drop_q) or '无'}；新上: {', '.join(add_q) or '无'}）"
                            )
                        else:
                            starter_diffs.append(f"{t_label}已公布首发，上轮阵容待核")
                has_official_xi = len(starter_diffs) == 2
                if starter_diffs:
                    lineup_line = "🚨 【官宣首发已公布】" + " ｜ ".join(starter_diffs)
                    if "home" in rot_counts and "away" in rot_counts:
                        xi_comparable = True
                        hc_r, ac_r = rot_counts["home"], rot_counts["away"]
                        if abs(hc_r - ac_r) >= 2:
                            more_lbl = f"主队[{h_cn}]" if hc_r > ac_r else f"客队[{a_cn}]"
                            lineup_short_summary = f"官宣首发已出：{more_lbl}轮换幅度更大（主换{hc_r}人 / 客换{ac_r}人）"
                        else:
                            lineup_short_summary = f"官宣首发已出：主队轮换{hc_r}人、客队轮换{ac_r}人（两队变动幅度接近）"
                    else:
                        lineup_short_summary = "首发或上轮对照不全，轮换人数待核"
                else:
                    hrs_txt = f"距开球约 {hrs_to_ko} 小时，" if hrs_to_ko is not None else ""
                    lineup_line = f"⏳ {hrs_txt}首发暂未核实"

                inj_blocks = sdata.get("injuries") or []
                inj_parts = []
                for ib in inj_blocks:
                    ib_tid = str((ib.get("team") or {}).get("id") or "")
                    ib_en = (ib.get("team") or {}).get("displayName") or ""
                    if ib_tid and ib_tid == str(h_tid):
                        t_zh = f"主队[{h_cn}]"
                        ib_pq = h_pquant
                    elif ib_tid and ib_tid == str(a_tid):
                        t_zh = f"客队[{a_cn}]"
                        ib_pq = a_pquant
                    else:
                        _, t_zh = _attribute_text_to_team(ib_en, h_cn, a_cn, eh, ea)
                        t_zh = t_zh or ib_en
                        ib_pq = {}
                    injs = ib.get("injuries") or []
                    if t_zh.startswith("主队"):
                        h_espn_inj_cnt = max(h_espn_inj_cnt, len(injs))
                    elif t_zh.startswith("客队"):
                        a_espn_inj_cnt = max(a_espn_inj_cnt, len(injs))
                    names = []
                    for x in injs[:6]:
                        anm = (x.get("athlete") or {}).get("displayName", "")
                        st_raw = str(x.get("status") or "").strip()
                        st_zh = ESPN_STATUS_ZH.get(st_raw.lower(), st_raw or "伤停")
                        if anm:
                            names.append(f"{_annotate_player_with_quant(anm, ib_pq)}({st_zh})")
                    if names:
                        inj_parts.append(f"{t_zh}: {', '.join(names)}")
                if inj_parts:
                    espn_inj_line = "🏥 ESPN伤停名单：" + " ｜ ".join(inj_parts)
        except Exception:
            pass

    if not lineup_line:
        hrs_txt = f"距开球约 {hrs_to_ko} 小时，" if hrs_to_ko is not None else ""
        lineup_line = f"⏳ {hrs_txt}首发暂未核实"

    # Dim 1: Fundamental Fair-Value Anchor
    fair_1x2 = _estimate_fundamental_fair_probs(cur.get("home_record", ""), cur.get("away_record", ""))
    is_fair_reversion = False
    is_big_break = False
    if fair_1x2:
        open_gap_h = round(p_open[0] - fair_1x2[0], 1)
        now_gap_h = round(p_now[0] - fair_1x2[0], 1)
        if abs(open_gap_h) >= 4.5 and abs(now_gap_h) < abs(open_gap_h) - 1.2 and abs(now_gap_h) <= 4.0:
            is_fair_reversion = True
            nature_verdict = (
                f"📌 盘口性质：初盘偏离基本面较深，本次属【回归公允实力位】"
                f"（纯战绩公允 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}%，主 {cur.get('home_record','-')} vs 客 {cur.get('away_record','-')}；"
                f"主胜由初盘 {p_open[0]:.1f}% 修正至 {p_now[0]:.1f}%）。"
            )
        elif abs(now_gap_h) >= 5.5 and abs(now_gap_h) > abs(open_gap_h) + 1.0:
            is_big_break = True
            nature_verdict = (
                f"🚨 盘口性质：外盘【明显偏离赛季纯战绩】（公允 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}%，"
                f"主 {cur.get('home_record','-')} vs 客 {cur.get('away_record','-')}；当前主胜 {p_now[0]:.1f}% 偏离 {now_gap_h:+.1f}pp），"
                f"通常意味着存在伤停、轮换或强资金信息差。"
            )
        else:
            nature_verdict = (
                f"📊 盘口性质：仍在基本面合理区间内微调（公允 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}%，"
                f"主 {cur.get('home_record','-')} vs 客 {cur.get('away_record','-')}；当前外盘 胜{p_now[0]:.1f}%/平{p_now[1]:.1f}%/负{p_now[2]:.1f}%）。"
            )
    else:
        nature_verdict = (
            f"📊 盘口性质：杯赛或季初样本（当前外盘真率 胜{p_now[0]:.1f}%/平{p_now[1]:.1f}%/负{p_now[2]:.1f}%，"
            f"较初盘 主{dh_open:+.1f}pp/客{da_open:+.1f}pp）。"
        )

    # Clean last-5 median possession & shots check (stripping <=60' early red cards)
    form_parts = []
    for label, data in ((f"主[{h_cn}]", h4), (f"客[{a_cn}]", a4)):
        counts = data.get("sample_counts") or {}
        n = "/".join(str(counts.get(k, 0)) for k in ("possession", "shots", "against", "ga"))
        note = "（样本不足，待核）" if not counts or min(counts.values()) < 5 else ""
        warn = "🫧低控球被围殴泡沫" if data.get("low_poss_bubble") else ("⚠️低控球被动" if data.get("avg_poss") is not None and data["avg_poss"] < 40.5 else "")
        strip = f"[已剔{data['stripped_early_reds']}场早红]" if data.get("stripped_early_reds") else ""
        poss, shots, against = (data.get(k) if data.get(k) is not None else "待核" for k in ("avg_poss", "avg_shots", "avg_shots_against"))
        form_parts.append(f"{label}{strip}({', '.join(data.get('recent_scores', [])[-3:])}) "
                          f"控球{poss}{'%' if poss != '待核' else ''}{warn} / 射门{shots}:{against} "
                          f"（控球/射门/被射/丢球有效场数 {n}）{note}")
    recent_form_line = "🔍 近5轮去红牌中位数场面：" + (" ｜ ".join(form_parts) if form_parts else "暂无同赛事控球射门明细")

    # Dual-book & O/U line
    pin_now = cur.get("pin_now_1x2")
    dk_now = cur.get("dk_now_1x2")
    dual_book_line = f"🏦 外盘源：{cur['ext_source']}"
    if pin_now and dk_now:
        dual_book_line = f"🏦 双庄核对：Pinnacle {pin_now} ｜ DraftKings {dk_now}"
    prev_ou = prev.get("ou")
    cur_ou = cur.get("ou")
    if prev_ou and cur_ou and abs(float(cur_ou[0]) - float(prev_ou[0])) >= 0.25:
        ou_dir = "抬高（看高进球）" if float(cur_ou[0]) > float(prev_ou[0]) else "压低（看低进球）"
        dual_book_line += f" ｜ 大小球 {prev_ou[0]:g}→{cur_ou[0]:g}球 {ou_dir}"
    elif cur_ou:
        dual_book_line += f" ｜ 大小球 {cur_ou[0]:g}球(大@{cur_ou[1]}/小@{cur_ou[2]})"

    # Dim 4: Strictly attributed & deduplicated news candidates (NEVER tag by query bucket!)
    seen_norm = set()
    raw_tasks: List[Tuple[str, str, str, str]] = []  # (kind, team_label, payload_en, meta)

    for ex_item in deep_excerpts:
        body_en = ex_item.get("body", "")
        title_en = ex_item.get("title", "")
        side_k, t_lbl = _attribute_text_to_team(f"{title_en} {body_en}", h_cn, a_cn, eh, ea)
        if side_k == "unknown":
            continue
        nk = re.sub(r"\W+", "", body_en.lower())[:44]
        if nk in seen_norm:
            continue
        seen_norm.add(nk)
        raw_tasks.append(("deep", t_lbl, body_en, ""))

    for bucket in (news_zh_raw, news_home_raw, news_away_raw):
        for item in bucket:
            title_s = item["title"]
            side_k, t_lbl = _attribute_text_to_team(title_s, h_cn, a_cn, eh, ea)
            if side_k == "unknown":
                continue
            nk = re.sub(r"\W+", "", title_s.lower())[:40]
            if nk in seen_norm:
                continue
            seen_norm.add(nk)
            meta = f"{item['source']}" + (f" · {item['pub']}" if item.get("pub") else "")
            raw_tasks.append(("zh" if item["lang"] == "zh" else "rss", t_lbl, title_s, meta))
            if len(raw_tasks) >= 4:
                break
        if len(raw_tasks) >= 4:
            break

    def _render_news_task(tsk: Tuple[str, str, str, str]) -> Tuple[str, str, str]:
        kind, t_lbl, payload, meta = tsk
        if kind == "deep":
            zh_b = _translate_en_to_zh(payload)
            tag_p = _annotate_en_tags(payload)
            return ("deep", t_lbl, f"{t_lbl}{tag_p}：{zh_b}")
        if kind == "zh":
            return ("rss", t_lbl, f"{t_lbl} [{meta}]：{_polish_football_zh(payload)}")
        tag_p = _annotate_en_tags(payload)
        zh_t = _translate_en_to_zh(payload)
        return ("rss", t_lbl, f"{t_lbl}{tag_p} [{meta}]：{zh_t}")

    rendered_triples: List[Tuple[str, str, str]] = []
    if raw_tasks:
        with ThreadPoolExecutor(max_workers=6) as ex:
            rendered_triples = list(ex.map(_render_news_task, raw_tasks))

    # Drop any item whose post-edited Chinese became empty/too short
    rendered_triples = [(k, lbl, txt) for k, lbl, txt in rendered_triples if len(txt.strip()) >= 12]
    merged_news: List[str] = [txt for _, _, txt in rendered_triples[:5]]
    cn_deep_clues: List[str] = [txt for k, _, txt in rendered_triples if k == "deep"]
    cn_rss_clues: List[str] = [txt for k, _, txt in rendered_triples if k == "rss"]

    # Sporttery lag & EV-band check (including initial Sporttery SP -> current SP cut/hold trajectory!)
    spf = cur.get("jczq_spf") or []
    rqspf = cur.get("jczq_rqspf") or []
    prev_spf = prev.get("jczq_spf") or []
    open_spf = base.get("jczq_open_spf") or base.get("jczq_spf") or prev_spf or spf
    ext_now = cur.get("ext_now_1x2") or []
    spf_traj_txt = f"初{open_spf}→现{spf}" if (len(open_spf) == 3 and open_spf != spf) else f"{spf}(较体彩初盘未变)"
    lag_note = f"竞彩0球={spf_traj_txt} ｜ 让({_line_label(m_cfg)})={rqspf or '待核'}"
    ev_summary = ""
    alert_tier = "NORMAL"
    golden_buy_desc = ""
    result_pick = None
    extra_tier_desc = ""
    is_lag_sniper = False
    lag_window_banner = ""
    if not spf:
        lag_note = "竞彩胜平负当前报价未核实，暂停价差判断"
        alert_tier = "UNVERIFIED"
    if len(spf) == 3 and len(p_now) == 3:
        h_news_inj = sum(1 for _, lbl, txt in rendered_triples if lbl.startswith("主队") and ("伤停" in txt or "停赛" in txt or "缺阵" in txt))
        a_news_inj = sum(1 for _, lbl, txt in rendered_triples if lbl.startswith("客队") and ("伤停" in txt or "停赛" in txt or "缺阵" in txt))
        bp_eval = _evaluate_strict_buy_point(
            m_cfg=m_cfg,
            p_now=p_now,
            dh_step=dh_step,
            dd_step=dd_step,
            da_step=da_step,
            dh_open=dh_open,
            dd_open=dd_open,
            da_open=da_open,
            spf=spf,
            open_spf=open_spf,
            rqspf=rqspf,
            ext_now=ext_now,
            h4=h4,
            a4=a4,
            home_record=cur.get("home_record", ""),
            away_record=cur.get("away_record", ""),
            fair_1x2=fair_1x2,
            weather_line=weather_line,
            is_whipsaw=is_whipsaw,
            h_inj_cnt=max(h_espn_inj_cnt, h_news_inj * 2),
            a_inj_cnt=max(a_espn_inj_cnt, a_news_inj * 2),
            pin_now=pin_now,
            dk_now=dk_now,
            lag_sniper_info=lag_sniper_info,
        )
        alert_tier = bp_eval["alert_tier"]
        result_pick = bp_eval["result_pick"]
        golden_buy_desc = bp_eval["golden_buy_desc"]
        extra_tier_desc = bp_eval["extra_tier_desc"]
        ev_summary = bp_eval["ev_summary"]
        lag_note = bp_eval["lag_note"]
        is_lag_sniper = bool(bp_eval.get("is_lag_sniper"))
        lag_window_banner = str(bp_eval.get("lag_window_banner") or "")

    # Synthesize crisp, human-grade Simplified Chinese conclusion (strictly aligned with hard buy-point gate!)
    gemini_summary = ""
    gemini_key = (os.environ.get("GEMINI_API_KEY") or "").strip()
    if gemini_key:
        verdict_lock = (
            f"✅ 本场已通过五维硬审列为候选买点（{golden_buy_desc}），可提示复核。"
            if alert_tier == "GOLDEN_BUY"
            else f"🛑 本场已被五维风控明确否决买点资格（{extra_tier_desc or ev_summary}），第3点必须明确写【不构成买点/不建议买】，严禁暗示值得介入或推荐购买！"
        )
        ai_prompt = (
            "你是竞彩足球盘口异动中文查因助手。请严格根据下方已核实且已分队归属的一手证据，"
            "用 3 行以内直白简体中文（不超过170字，禁止废话和机翻腔，严禁编造球员）总结：\n"
            "1. 这次外盘调整属于哪类（伤停/官宣轮换/赛程留力/回归公允位/无突发消息纯资金调水）；\n"
            "2. 具体受影响球队与球员（必须写清主队或客队）；\n"
            f"3. 买点终审结论（必须100%服从以下硬风控裁决，严禁违背）：{verdict_lock}\n\n"
            f"比赛：{code} [{m_cfg['league']}] {h_cn} vs {a_cn} ｜ {move_dir_summary}\n"
            f"{nature_verdict}\n{timeline_line}\n{cup_load_line}\n{forward_sandwich_line}\n{weather_line}\n{red_card_line}\n{lineup_line}\n{espn_inj_line}\n"
            f"精选伤停线索：{' || '.join(merged_news) if merged_news else '无近72h新增突发伤停报道'}\n竞彩：{lag_note}（{ev_summary}）"
        )
        for g_model in ("gemini-3.5-flash-lite", "gemini-3.6-flash", "gemini-2.5-flash"):
            try:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{g_model}:generateContent"
                resp = requests.post(
                    url,
                    headers={"x-goog-api-key": gemini_key, "Content-Type": "application/json"},
                    json={"contents": [{"parts": [{"text": ai_prompt}]}]},
                    timeout=12,
                )
                if resp.status_code == 200:
                    cands = resp.json().get("candidates") or []
                    if cands:
                        parts = ((cands[0].get("content") or {}).get("parts") or [])
                        txt = "".join(p.get("text", "") for p in parts).strip()
                        if len(txt) >= 20:
                            gemini_summary = txt
                            break
            except Exception:
                continue

    if not gemini_summary:
        reason_bits: List[str] = []
        # 1) Lineup release / rotation comparison
        if has_official_xi and lineup_short_summary:
            reason_bits.append(f"① {lineup_short_summary}")
        # 2) Red card suspensions
        if red_card_line:
            reason_bits.append(f"停赛：{red_card_line.replace('🟥 ', '')}")
        # 3) Asymmetric or symmetric cup load & forward 96h sandwich
        if cup_load_line:
            reason_bits.append(cup_load_line.replace("🔋 ", "").replace("⚖️ ", ""))
        if forward_sandwich_line:
            reason_bits.append(forward_sandwich_line.replace("⏭️ ", ""))
        if is_whipsaw and timeline_line:
            reason_bits.insert(0, timeline_line.replace("🚨 ", ""))
        if weather_line and weather_line.startswith("🌧️"):
            reason_bits.append(weather_line.replace("🌧️ ", ""))
        # 4) ESPN official injury list (already clean Chinese status)
        if espn_inj_line:
            reason_bits.append(espn_inj_line.replace("🏥 ", ""))
        # 5) Top clean deep excerpt or RSS clue (strictly team-attributed!)
        if cn_deep_clues:
            reason_bits.append(f"一手伤停：{cn_deep_clues[0]}")
        elif cn_rss_clues:
            reason_bits.append(f"一手快讯：{cn_rss_clues[0]}")
        # 6) Fundamental nature note if fair reversion or zero news
        if is_fair_reversion:
            reason_bits.append("盘口性质：初盘偏离赛季基本面较深，本次调水包含向公允实力位回归")
        elif not any((has_official_xi, red_card_line, espn_inj_line, cn_deep_clues, cn_rss_clues)):
            if is_big_break:
                reason_bits.append("未查到近72h公开新增伤停/停赛新闻，但盘口偏离纯战绩较深，需警惕临场未公开情报或大额资金异动")
            else:
                reason_bits.append("未查到近72h新增突发伤停/停赛报道，属于市场资金与赔率公允位修正（已自动过滤预测站、直播与旧比分噪音）")
        if ev_summary:
            reason_bits.append(f"性价比：{ev_summary}")
        gemini_summary = f"{move_dir_summary}\n• " + "\n• ".join(reason_bits[:5])

    return {
        "code": code,
        "match_title": f"{code} [{m_cfg['league']}] {h_cn} vs {a_cn}（开球 {m_cfg.get('kickoff_cst','')}）",
        "move_dir_summary": move_dir_summary,
        "odds_path_line": (
            f"外盘({cur['ext_source']}): 初盘 {cur.get('ext_open_1x2')} → 上次 {prev.get('ext_now_1x2')} → "
            f"当前 {cur.get('ext_now_1x2')}（本次主{dh_step:+.1f}pp/客{da_step:+.1f}pp ｜ 较初盘主{dh_open:+.1f}pp/客{da_open:+.1f}pp）"
        ),
        "nature_verdict": nature_verdict,
        "timeline_line": timeline_line,
        "weather_line": weather_line,
        "cup_load_line": cup_load_line,
        "forward_sandwich_line": forward_sandwich_line,
        "red_card_line": red_card_line,
        "recent_form_line": recent_form_line,
        "player_quant_line": player_quant_line,
        "dual_book_line": dual_book_line,
        "lineup_line": lineup_line,
        "espn_inj_line": espn_inj_line,
        "news_items": merged_news,
        "lag_note": lag_note,
        "alert_tier": alert_tier,
        "result_pick": result_pick,
        "golden_buy_desc": golden_buy_desc,
        "extra_tier_desc": extra_tier_desc,
        "gemini_summary": gemini_summary,
        "has_official_xi": has_official_xi,
        "xi_comparable": xi_comparable,
        "is_lag_sniper": is_lag_sniper,
        "lag_window_banner": lag_window_banner,
        "lag_side_idx": (lag_sniper_info or {}).get("side_idx"),
        "lag_side_prob": p_now[(lag_sniper_info or {}).get("side_idx", 0)] if (lag_sniper_info and len(p_now) == 3) else None,
        "dh_open": dh_open,
        "da_open": da_open,
    }


PIN = "Pinnacle"
DK = "DraftKings"
EU = "500百家欧赔兜底"


def _book_of(snapshot):
    if snapshot.get("book"):
        return snapshot["book"]
    if snapshot.get("pin_now_1x2"):
        return PIN
    if snapshot.get("dk_now_1x2"):
        return DK
    return snapshot.get("ext_source")


def _legacy_quote(snapshot, book):
    """Old state provides identifiable 1X2 prices, but mixed AH/OU provenance is unknown."""
    if not snapshot.get("is_live_ext"):
        return None
    key = {PIN: "pin_now_1x2", DK: "dk_now_1x2"}.get(book)
    if key and snapshot.get(key):
        return _valid_three(snapshot[key])
    if _book_of(snapshot) == book:
        return _valid_three(snapshot.get("ext_now_1x2"))
    return None


def _pct(price):
    return [round(p * 100.0, 2) for p in devig_power(price)] if price else []


def _market_frame(base, prev, pin, dk, eu, minutes, stamp):
    """Build current, last-notified and baseline views sharing the same quote sources.

    Each book retains its own first observation, timeline and last notification.
    Missing prices stay missing. Only first sightings and sent alerts set references.
    """
    raw = {PIN: pin or {}, DK: dk or {}, EU: {"now_1x2": eu}}
    books = {key: dict(value) for key, value in (base.get("books") or {}).items()}
    prices = {code: _valid_three(q.get("now_1x2")) for code, q in raw.items()}
    for code, quote in raw.items():
        price = prices[code]
        if not price:
            continue
        entry = books.setdefault(code, {})
        prev_seen_tick = _valid_three(entry.get("last_tick"))
        first = entry.setdefault("first", _legacy_quote(base, code) or price)
        entry.setdefault("reference", _legacy_quote(prev, code) or first)
        legacy_open = (_valid_three(base.get("ext_open_1x2"))
                       if base.get("is_live_ext") and _book_of(base) == code else None)
        opening = entry.setdefault("open", _valid_three(quote.get("open_1x2")) or legacy_open or first)
        if "timeline" not in entry:
            # The legacy timeline could combine books. Retain verifiable samples only.
            for old in (first, entry["reference"]):
                entry["timeline"] = _update_odds_timeline(entry.get("timeline"), opening, old,
                                                         _pct(old), None)
        entry["timeline"] = _update_odds_timeline(entry.get("timeline"), opening, price,
                                                 _pct(price), minutes, stamp)
        entry["prev_tick"] = prev_seen_tick or first
        entry["last_tick"] = price
    book = next((k for k, value in prices.items() if value), None)
    point = books.get(book, {})
    current = {
        "book": book, "ext_source": book or "外盘未核实", "is_live_ext": bool(book),
        "pin_now_1x2": prices[PIN], "dk_now_1x2": prices[DK],
        "ext_open_1x2": point.get("open"), "ext_prev_tick_1x2": point.get("prev_tick"),
        "odds_timeline": point.get("timeline", {}),
    }
    last = dict(prev)
    original = dict(base)
    for frame, price in ((current, prices.get(book)), (last, point.get("reference")),
                         (original, point.get("first"))):
        frame.update(book=book, ext_now_1x2=price, ext_probs_pct=_pct(price))
    for market in ("ah", "ou"):
        origin = next((key for key in (PIN, DK) if raw[key].get(market)), None)
        current[market + "_source"] = last[market + "_source"] = origin
        current[market] = raw[origin][market] if origin else None
        if origin:
            b_orig = books.setdefault(origin, {})
            if market == "ah":
                current["open_ah"] = b_orig.setdefault("open_ah", current[market])
            last[market] = b_orig.setdefault(market, current[market])
        else:
            last[market] = None
    return current, last, original, books


def _remember_market(books, snap):
    if snap.get("is_live_ext"):
        for source, price in ((PIN, snap.get("pin_now_1x2")), (DK, snap.get("dk_now_1x2")),
                              (EU, snap.get("ext_now_1x2") if snap["book"] == EU else None)):
            if price:
                books[source]["reference"] = price
        for market in ("ah", "ou"):
            source = snap.get(market + "_source")
            if source:
                books[source][market] = snap[market]


def detect_external_adjustment(
    cur: Dict[str, Any],
    prev: Dict[str, Any],
    base: Dict[str, Any],
    th: Dict[str, Any],
) -> Optional[str]:
    """
    Return a concise trigger label ONLY if live external sharp odds genuinely adjusted since `prev`.
    If external odds did NOT adjust (or live external quote wasn't fetched on this tick), return None!
    """
    if not cur.get("is_live_ext") or not cur.get("ext_now_1x2"):
        return None
    if not prev or not prev.get("ext_now_1x2"):
        return None

    if not _book_of(cur) or _book_of(cur) != _book_of(prev):
        return None
    # V3.5 数据源分级铁闸：
    # ① 500百家平均欧赔兜底源禁止触发盘口异动报警（防止滞后均值跳变误报）；
    # ② 单零售盘 DraftKings（无 Pinnacle 尖端盘确认）严禁因午间退水后的区间均值回调误发邮件：
    #    必须同时满足单步跳变 >= 2.0pp 且较初盘同向净突破 >= 1.9pp（或单步 >= 3.8pp 剧变）方可报警！
    cur_book = _book_of(cur)
    if cur_book == EU:
        return None
    has_pinnacle = bool(cur.get("pin_now_1x2"))
    src_badge = "[Pinnacle尖端盘]" if has_pinnacle else "[DK单零售盘破初盘]"

    p_now = cur["ext_probs_pct"]
    p_prev = prev.get("ext_probs_pct") or p_now
    e_now = cur["ext_now_1x2"]
    e_prev = prev["ext_now_1x2"]
    p_base = (base.get("ext_probs_pct") or p_prev) if _book_of(base) == cur_book else p_prev
    p_open_raw = _pct(cur.get("ext_open_1x2")) or p_base

    dh_step = round(p_now[0] - p_prev[0], 2)
    dd_step = round(p_now[1] - p_prev[1], 2)
    da_step = round(p_now[2] - p_prev[2], 2)
    max_step_pp = max(abs(dh_step), abs(da_step))

    dh_base = round(p_now[0] - p_base[0], 2)
    dd_base = round(p_now[1] - p_base[1], 2)
    da_base = round(p_now[2] - p_base[2], 2)
    max_base_pp = max(abs(dh_base), abs(da_base))

    dh_open = round(p_now[0] - p_open_raw[0], 2) if len(p_open_raw) == 3 else dh_base
    dd_open = round(p_now[1] - p_open_raw[1], 2) if len(p_open_raw) == 3 else dd_base
    da_open = round(p_now[2] - p_open_raw[2], 2) if len(p_open_raw) == 3 else da_base

    if not has_pinnacle:
        retail_breakout = (
            (dh_step >= 1.8 and dh_open >= 1.9)
            or (dh_step <= -1.8 and dh_open <= -1.9)
            or (da_step >= 1.8 and da_open >= 1.9)
            or (da_step <= -1.8 and da_open <= -1.9)
            or (dd_step >= 2.2 and dd_open >= 2.0)
            or max_step_pp >= 3.8
        )
        if not retail_breakout:
            return None

    step_th = float(th.get("ext_prob_step_pp", 1.5)) if has_pinnacle else max(2.0, float(th.get("ext_prob_step_pp", 1.5)))
    draw_step_th = float(th.get("ext_draw_step_pp", 2.0)) if has_pinnacle else 2.4
    cum_th = float(th.get("ext_prob_cum_from_baseline_pp", 2.0)) if has_pinnacle else 2.3
    min_step_with_cum = float(th.get("ext_prob_min_step_with_cum_pp", 1.2)) if has_pinnacle else 1.6

    # 1. Direct single-step external probability jump, OR cumulative with fresh step
    if max_step_pp >= step_th or (max_base_pp >= cum_th and max_step_pp >= min_step_with_cum):
        return f"{src_badge} 1X2调盘 {e_prev} -> {e_now} (主{dh_step:+.1f}pp/客{da_step:+.1f}pp · 较初盘主{dh_open:+.1f}pp/客{da_open:+.1f}pp)"

    # 1b. Pure Draw-odds anomaly compression
    if dd_step >= draw_step_th or (dd_base >= 2.5 and dd_step >= 1.4):
        return f"{src_badge} 平局赔率异常下压 {e_prev[1]:.2f} -> {e_now[1]:.2f} (平局真率本次{dd_step:+.1f}pp/较基线{dd_base:+.1f}pp)"

    # 2. Decimal price move >= 0.07 on a <2.65 favorite/co-favorite side with >= 1.2pp probability shift
    min_dec_step = 1.2 if has_pinnacle else 1.8
    for idx, side_lbl in ((0, "主胜"), (2, "客胜")):
        if min(e_now[idx], e_prev[idx]) <= 2.65 and abs(e_now[idx] - e_prev[idx]) >= 0.07 and max_step_pp >= min_dec_step:
            return f"{src_badge} {side_lbl}赔率调整 {e_prev[idx]:.2f} -> {e_now[idx]:.2f} (真率变化 {p_now[idx]-p_prev[idx]:+.1f}pp)"

    # 3 & 4. Only compare AH / O/U lines across the SAME bookmaker tier (Pinnacle quarter-lines vs DK half-lines differ structurally!)
    if cur.get("ah_source") and cur["ah_source"] == prev.get("ah_source") and cur.get("ah") and prev.get("ah"):
        if abs(float(cur["ah"][0]) - float(prev["ah"][0])) >= 0.25:
            return f"外盘亚盘让球线变盘 {cur['ah_source']} {prev['ah'][0]:+g} -> {cur['ah'][0]:+g}"
    if cur.get("ou_source") and cur["ou_source"] == prev.get("ou_source") and cur.get("ou") and prev.get("ou"):
        ou_diff = abs(float(cur["ou"][0]) - float(prev["ou"][0]))
        if ou_diff >= 0.50 or (ou_diff >= 0.25 and max_step_pp >= 0.8):
            return f"外盘大小球线变盘 {cur['ou_source']} {prev['ou'][0]:g}球 -> {cur['ou'][0]:g}球"

    return None


def detect_favorite_continuation_lag(
    cur: Dict[str, Any],
    prev: Dict[str, Any],
    base: Dict[str, Any],
    th: Dict[str, Any],
    last_meta: Optional[Dict[str, Any]] = None,
) -> Optional[Dict[str, Any]]:
    """Detect 'Initial Market Favorite + Continuing External Odds/AH Drop + Sporttery Unchanged/Lagging SP'.

    Specifically targets the exact time-lag arbitrage window requested by the user:
      1) Team was ALREADY favored at external opening (not an underdog dead-cat bounce);
      2) External sharp market continues to strengthen backing (odds keep dropping monotonically, no whipsaw bounce);
      3) China Sporttery (竞彩足球) has NOT cut/changed its fixed 0-ball SP yet (or still lags significantly behind).
    """
    if not cur.get("is_live_ext") or not _valid_three(cur.get("ext_now_1x2")):
        return None
    if not prev or not _valid_three(prev.get("ext_now_1x2")):
        return None
    cur_book = _book_of(cur)
    if not cur_book or cur_book == EU or cur_book != _book_of(prev):
        return None
    spf = _valid_three(cur.get("jczq_spf"))
    if not spf:
        return None
    open_spf = _valid_three(cur.get("jczq_open_spf")) or spf
    last_spf = _valid_three(cur.get("jczq_last_spf")) or open_spf

    has_pinnacle = bool(cur.get("pin_now_1x2"))
    src_badge = "[Pinnacle顺势时间差]" if has_pinnacle else "[外盘顺势时间差]"
    e_now = cur["ext_now_1x2"]
    e_prev = prev["ext_now_1x2"]
    e_open = _valid_three(cur.get("ext_open_1x2")) or _valid_three((base or {}).get("ext_now_1x2")) or e_prev
    e_tick = _valid_three(cur.get("ext_prev_tick_1x2")) or e_prev

    p_now = cur.get("ext_probs_pct") or _pct(e_now)
    p_prev = prev.get("ext_probs_pct") or _pct(e_prev)
    p_open = _pct(e_open)
    if len(p_now) != 3 or len(p_prev) != 3 or len(p_open) != 3:
        return None

    min_cum_pp = float(th.get("fav_lag_min_cum_open_pp", 1.75)) if has_pinnacle else max(2.25, float(th.get("fav_lag_min_cum_open_pp", 1.75)))
    min_step_pp = float(th.get("fav_lag_min_step_pp", 0.65)) if has_pinnacle else 1.10
    tl = cur.get("odds_timeline") or {}
    meta = last_meta or {}

    cur_ah = cur.get("ah") if (cur.get("ah") and len(cur.get("ah")) == 3) else None
    ref_ah = (cur.get("open_ah") or prev.get("ah")) if ((cur.get("open_ah") or prev.get("ah")) and len(cur.get("open_ah") or prev.get("ah")) == 3) else None
    same_ah_src = bool(cur.get("ah_source") and (not prev.get("ah_source") or cur["ah_source"] == prev.get("ah_source")))

    for idx, side_cn in ((0, "主胜"), (2, "客胜")):
        opp = 2 - idx
        # 1) Must be an opening favorite (盘口本来看好的队伍)
        is_open_fav = (p_open[idx] >= p_open[opp] + 4.5 and e_open[idx] <= 2.45) or (
            e_open[idx] < e_open[opp] and p_now[idx] >= 48.0
        )
        if not is_open_fav:
            continue

        # 2) External sharp odds must be continuing downward without whipsaw bounce (继续看好、赔率继续下降)
        if e_now[idx] >= e_open[idx] - 0.019:
            continue
        if e_now[idx] > e_tick[idx] + 0.01 or e_now[idx] > e_prev[idx] + 0.01:
            continue
        d_open_pp = round(p_now[idx] - p_open[idx], 2)
        d_step_pp = round(p_now[idx] - p_prev[idx], 2)
        dec_open_drop = round(e_open[idx] - e_now[idx], 3)
        dec_step_drop = round(e_prev[idx] - e_now[idx], 3)
        if d_open_pp < min_cum_pp and not (dec_open_drop >= 0.08 and d_open_pp >= 1.50):
            continue

        peak_key = "peak_h_pct" if idx == 0 else "peak_a_pct"
        peak_val = float(tl.get(peak_key) or max(p_open[idx], p_now[idx]))
        if (peak_val - p_now[idx]) >= 1.1:
            continue

        ah_confirmed = False
        ah_note = ""
        if cur_ah and ref_ah and same_ah_src:
            l_now, hw_now, aw_now = float(cur_ah[0]), float(cur_ah[1]), float(cur_ah[2])
            l_ref, hw_ref, aw_ref = float(ref_ah[0]), float(ref_ah[1]), float(ref_ah[2])
            if idx == 0:
                if l_now <= l_ref - 0.25:
                    ah_confirmed = True
                    ah_note = f"亚盘升盘({l_ref:+g}→{l_now:+g})"
                elif abs(l_now - l_ref) < 1e-6 and hw_now <= hw_ref - 0.05:
                    ah_confirmed = True
                    ah_note = f"亚盘({l_now:+g})降水({hw_ref:.2f}→{hw_now:.2f})"
            else:
                if l_now >= l_ref + 0.25:
                    ah_confirmed = True
                    ah_note = f"亚盘客升盘(主{l_ref:+g}→{l_now:+g})"
                elif abs(l_now - l_ref) < 1e-6 and aw_now <= aw_ref - 0.05:
                    ah_confirmed = True
                    ah_note = f"亚盘(主{l_now:+g})客降水({aw_ref:.2f}→{aw_now:.2f})"

        fresh_drop = (
            d_step_pp >= min_step_pp
            or (dec_step_drop >= 0.03 and e_now[idx] <= 2.30)
            or (ah_confirmed and d_step_pp >= 0.25)
        )
        prev_lag_prob = float(meta.get(f"lag_sniper_prob_{idx}") or 0.0)
        unalerted_cum_lag = (
            prev_lag_prob <= 0.0
            and d_open_pp >= (2.35 if has_pinnacle else 2.85)
            and dec_open_drop >= 0.06
            and e_now[idx] <= e_prev[idx] + 0.005
        )
        further_accel = prev_lag_prob > 0.0 and (p_now[idx] - prev_lag_prob) >= 1.5 and fresh_drop
        if not ((prev_lag_prob <= 0.0 and (fresh_drop or unalerted_cum_lag)) or further_accel):
            continue

        # 3) Sporttery has NOT changed its SP yet (or still lags heavily behind external drop)
        sp_fav = float(spf[idx])
        open_sp_fav = float(open_spf[idx])
        last_sp_fav = float(last_spf[idx])
        if not (1.25 <= sp_fav <= 2.30):
            continue
        if sp_fav < last_sp_fav - 0.01:
            # Sporttery just slashed its SP on this tick -> lag window already closing
            continue
        cut_pct = ((sp_fav - open_sp_fav) / max(open_sp_fav, 1.01)) * 100.0
        cut_abs = round(sp_fav - open_sp_fav, 2)
        sharp_ret = round((p_now[idx] / 100.0) * sp_fav * 100.0, 1)
        exp_cut_sp = round(0.878 / max(p_now[idx] / 100.0, 0.08), 2)
        sp_cushion = round(sp_fav - exp_cut_sp, 2)

        uncut_ok = (
            (cut_pct > -1.8 and cut_abs >= -0.03)
            and (
                (sharp_ret >= 89.6 and sp_cushion >= 0.03)
                or (sp_fav < 1.48 and idx == 0 and sharp_ret >= 89.0 and d_open_pp >= 2.0 and sp_cushion >= 0.02)
                or sp_fav > e_now[idx]
            )
        )
        frozen_high_clv_ok = (sp_fav >= last_sp_fav) and sharp_ret >= 91.2 and sp_cushion >= 0.05 and cut_pct > -3.5
        if not (uncut_ok or frozen_high_clv_ok):
            continue

        jczq_status = "竞彩未改赔" if abs(cut_abs) <= 0.01 else f"竞彩滞后仅微调{cut_abs:+.2f}"
        accel_tag = "二次加速连降·" if further_accel else ""
        trig_lbl = (
            f"⚡{src_badge} {accel_tag}热门{side_cn}继续降赔 {e_open[idx]:.2f}->{e_prev[idx]:.2f}->{e_now[idx]:.2f} "
            f"(累计+{d_open_pp:.1f}pp/本次{d_step_pp:+.1f}pp{('·' + ah_note) if ah_note else ''}) ｜ "
            f"{jczq_status}@{sp_fav:.2f}(预计将砍至~@{exp_cut_sp:.2f})"
        )
        return {
            "side_idx": idx,
            "side_cn": side_cn,
            "d_open_pp": d_open_pp,
            "d_step_pp": d_step_pp,
            "sp_fav": sp_fav,
            "open_sp_fav": open_sp_fav,
            "exp_cut_sp": exp_cut_sp,
            "sp_cushion": sp_cushion,
            "sharp_ret": sharp_ret,
            "ah_note": ah_note,
            "trigger_label": trig_lbl,
        }
    return None


def send_qq_email(subject: str, text_body: str, html_body: str) -> None:
    qq_email = (os.environ.get("QQ_EMAIL") or "").strip()
    auth_code = (os.environ.get("QQ_SMTP_AUTH_CODE") or "").strip()
    recipient = (os.environ.get("NOTIFY_TO_EMAIL") or qq_email).strip()
    if not qq_email or not auth_code:
        raise RuntimeError("Missing QQ_EMAIL or QQ_SMTP_AUTH_CODE environment variables!")

    msg = MIMEMultipart("alternative")
    msg["From"] = formataddr((str(Header("竞足外盘异动查因哨兵", "utf-8")), qq_email))
    msg["To"] = recipient
    msg["Subject"] = Header(subject, "utf-8")
    msg.attach(MIMEText(text_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    ctx = ssl.create_default_context()
    with smtplib.SMTP_SSL("smtp.qq.com", 465, context=ctx, timeout=15) as server:
        server.login(qq_email, auth_code)
        server.sendmail(qq_email, [recipient], msg.as_string())


def build_adjustment_email(
    now_str: str,
    jczq_src: str,
    all_matches: Sequence[Dict[str, Any]],
    snapshots: Dict[str, Dict[str, Any]],
    baseline_matches: Dict[str, Dict[str, Any]],
    investigations: Sequence[Dict[str, Any]],
    trigger_map: Dict[str, str],
    is_test_mode: bool = False,
) -> Tuple[str, str]:
    moved_codes = [inv["code"] for inv in investigations]
    sources = sorted({q["ext_source"] for q in snapshots.values() if q.get("is_live_ext")})
    coverage = " / ".join(sources) or "外盘待核"
    board = "缓存赛程" if any(m.get("cached_fixture") for m in all_matches) else "本轮跟踪"
    hdr_title = (
        f"🧪 云端自检（{board} {len(all_matches)} 场 · 模拟展示查因报告格式）"
        if is_test_mode
        else f"📡 盘口与首发提醒（共 {len(investigations)} 场）"
    )

    lines = [
        f"【{hdr_title}】",
        f"检测时间 {now_str} ｜ 盘口源 {jczq_src} + {coverage}",
        f"异动场次 {', '.join(moved_codes) if moved_codes else '无'}",
        "",
    ]

    inv_cards_html = []
    for inv in investigations:
        code = inv["code"]
        trig = trigger_map.get(code, "外盘显著调整")
        tier = inv.get("alert_tier", "NORMAL")
        if tier == "GOLDEN_BUY":
            badge_prefix = "⚡ [顺势降赔·竞彩未变时间差买点!]" if inv.get("is_lag_sniper") else "🔥 [黄金时间差买点] 外盘先动体彩滞后："
            tier_badge_txt = f"{badge_prefix} {inv.get('golden_buy_desc', '')}".strip()
            tier_badge_html = (
                f"<div style='display:inline-block;background:#dcfce7;border:1.5px solid #16a34a;color:#14532d;"
                f"font-size:12.5px;font-weight:700;padding:4px 10px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#16a34a"
        elif tier == "FAV_DROP_NO_BET":
            tier_badge_txt = f"🛑 [强队退盘排雷·正反皆不买] {inv.get('extra_tier_desc', '强队退水禁追，下盘胜率不足亦禁反买')}"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#fee2e2;border:1px solid #b91c1c;color:#7f1d1d;"
                f"font-size:12.5px;font-weight:700;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#b91c1c"
        elif tier == "DOG_VETO_WARN":
            tier_badge_txt = f"⚠️ [残阵/漏勺排雷·禁买受让] {inv.get('extra_tier_desc', '下盘未过防线/实力/净流入五维硬审，不列买点')}"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#ffedd5;border:1px solid #ea580c;color:#7c2d12;"
                f"font-size:12.5px;font-weight:700;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#ea580c"
        elif tier == "BUBBLE_WARN":
            tier_badge_txt = f"🫧 [场面泡沫·慎追预警] {inv.get('extra_tier_desc', '受捧方近期中位数控球射门严重劣势，禁入稳胆')}"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#fee2e2;border:1px solid #dc2626;color:#7f1d1d;"
                f"font-size:12.5px;font-weight:700;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#dc2626"
        elif tier == "LONGSHOT_WATCH":
            tier_badge_txt = f"👀 [非稳胆盘路观察] {inv.get('extra_tier_desc', '受捧侧真胜率未达主胆底线，不列买点')}"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#f3e8ff;border:1px solid #9333ea;color:#581c87;"
                f"font-size:12.5px;font-weight:700;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#9333ea"
        elif tier == "WARNING_ONLY":
            w_desc = inv.get("extra_tier_desc") or "请检查返还率已砍水或走势反转风险，不建议追买"
            tier_badge_txt = f"⚠️ [纯排雷预警·不建议买] {w_desc}"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#fef3c7;border:1px solid #d97706;color:#78350f;"
                f"font-size:12.5px;font-weight:700;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#d97706"
        else:
            tier_badge_txt = "报价不全，仅作信息提醒" if tier == "UNVERIFIED" else "📡 [常规异动观察·未达买点]"
            tier_badge_html = (
                f"<div style='display:inline-block;background:#eff6ff;border:1px solid #3b82f6;color:#1e40af;"
                f"font-size:12.5px;font-weight:600;padding:3px 9px;border-radius:999px;margin-top:4px;'>"
                f"{html_lib.escape(tier_badge_txt)}</div>"
            )
            card_border = "#2563eb"
        lines.append(f"==================================================")
        lines.append(f"🚨 {inv['match_title']}")
        lines.append(f"▶ 买点分级：{tier_badge_txt}")
        if inv.get("lag_window_banner"):
            lines.append(f"▶ {inv['lag_window_banner']}")
        lines.append(f"▶ 触发信号：{trig} ｜ {inv['move_dir_summary']}")
        lines.append(f"▶ {inv['odds_path_line']}")
        if inv.get("gemini_summary"):
            lines.append(f"▶ 🧠 赔率变化核心原因：{inv['gemini_summary']}")
        lines.append(f"  1) {inv['nature_verdict']}")
        if inv.get("timeline_line"):
            lines.append(f"  1b) {inv['timeline_line']}")
        if inv.get("cup_load_line"):
            lines.append(f"  2) {inv['cup_load_line']}")
        if inv.get("forward_sandwich_line"):
            lines.append(f"  2b) {inv['forward_sandwich_line']}")
        if inv.get("weather_line"):
            lines.append(f"  2c) {inv['weather_line']}")
        if inv.get("red_card_line"):
            lines.append(f"  3) {inv['red_card_line']}")
        lines.append(f"  4) {inv['recent_form_line']}")
        if inv.get("player_quant_line"):
            lines.append(f"  4b) {inv['player_quant_line']}")
        lines.append(f"  5) {inv['dual_book_line']}")
        lines.append(f"  6) {inv['lineup_line']}")
        if inv.get("espn_inj_line"):
            lines.append(f"     {inv['espn_inj_line']}")
        if inv["news_items"]:
            lines.append("  7) 📰 已核验伤停/停赛一手线索（已过滤预测站、直播链接与旧比分）：")
            for ni in inv["news_items"]:
                lines.append(f"     • {ni}")
        else:
            lines.append("  7) 📰 暂无可核实的新增伤停或停赛报道，消息待核。")
        lines.append(f"  8) 🎯 {inv['lag_note']}")
        lines.append("")

        news_li = (
            "".join(f"<li style='margin-bottom:4px;'>{html_lib.escape(ni)}</li>" for ni in inv["news_items"])
            if inv["news_items"]
            else "<li>暂无可核实的新增伤停或停赛报道，消息待核。</li>"
        )
        gem_box = (
            f"<div style='background:#faf5ff;border-left:4px solid #8b5cf6;padding:10px 12px;margin:8px 0;font-size:13.5px;color:#3b0764;line-height:1.65;'>"
            f"<b>🧠 赔率变化原因（精简结论）：</b><br>{html_lib.escape(inv['gemini_summary']).replace(chr(10), '<br>')}</div>"
            if inv.get("gemini_summary")
            else ""
        )
        tl_color = "#b91c1c" if str(inv.get("timeline_line", "")).startswith("🚨") else "#1d4ed8"
        tl_html = (
            f"<div style='margin-top:4px;color:{tl_color};font-weight:600;'>{html_lib.escape(inv['timeline_line'])}</div>"
            if inv.get("timeline_line")
            else ""
        )
        wx_color = "#b91c1c" if str(inv.get("weather_line", "")).startswith("🌧️") else "#4b5563"
        wx_html = (
            f"<div style='margin-top:4px;color:{wx_color};font-weight:{'700' if wx_color=='#b91c1c' else '400'};'>{html_lib.escape(inv['weather_line'])}</div>"
            if inv.get("weather_line")
            else ""
        )
        cup_html = (
            f"<div style='margin-top:4px;color:#b45309;font-weight:600;'>{html_lib.escape(inv['cup_load_line'])}</div>"
            if inv.get("cup_load_line")
            else ""
        )
        fwd_html = (
            f"<div style='margin-top:4px;color:#0f766e;font-weight:600;'>{html_lib.escape(inv['forward_sandwich_line'])}</div>"
            if inv.get("forward_sandwich_line")
            else ""
        )
        red_html = (
            f"<div style='margin-top:4px;color:#dc2626;font-weight:600;'>{html_lib.escape(inv['red_card_line'])}</div>"
            if inv.get("red_card_line")
            else ""
        )
        inj_html = f"<div style='margin-top:4px;color:#991b1b;'>{html_lib.escape(inv['espn_inj_line'])}</div>" if inv.get("espn_inj_line") else ""

        lag_banner_html = (
            f"<div style='background:#fef9c3;border:1.5px solid #eab308;border-radius:7px;padding:7px 11px;margin-top:6px;"
            f"font-size:13px;font-weight:700;color:#713f12;'>{html_lib.escape(inv['lag_window_banner'])}</div>"
            if inv.get("lag_window_banner")
            else ""
        )
        inv_cards_html.append(
            f"""
            <div style="background:#ffffff;border:2px solid {card_border};border-radius:10px;padding:14px 16px;margin:14px 0;box-shadow:0 1px 3px rgba(0,0,0,0.06);">
              <div style="font-size:15.5px;font-weight:700;color:#1e3a8a;">🚨 {html_lib.escape(inv['match_title'])}</div>
              {tier_badge_html}
              {lag_banner_html}
              <div style="font-size:13px;color:#b91c1c;font-weight:600;margin-top:4px;">触发异动：{html_lib.escape(trig)}</div>
              <div style="font-size:12.5px;color:#374151;background:#f3f4f6;padding:6px 10px;border-radius:6px;margin-top:6px;">{html_lib.escape(inv['odds_path_line'])}</div>
              {gem_box}
              <div style="font-size:13px;line-height:1.6;margin-top:8px;color:#111827;">
                <div>{html_lib.escape(inv['nature_verdict'])}</div>
                {tl_html}
                {cup_html}
                {fwd_html}
                {wx_html}
                {red_html}
                <div style="margin-top:4px;">{html_lib.escape(inv['recent_form_line'])}</div>
                {f'<div style="margin-top:4px;color:#1e3a8a;font-weight:600;">{html_lib.escape(inv["player_quant_line"])}</div>' if inv.get("player_quant_line") else ''}
                <div style="margin-top:4px;">{html_lib.escape(inv['dual_book_line'])}</div>
                <div style="margin-top:4px;">{html_lib.escape(inv['lineup_line'])}</div>
                {inj_html}
                <div style="margin-top:6px;"><b>📰 已核验伤停/停赛一手线索（按真实归属队标注）：</b>
                  <ul style="margin:4px 0 6px 18px;color:#1f2937;">{news_li}</ul>
                </div>
                <div style="background:#ecfdf5;border:1px solid #6ee7b7;border-radius:6px;padding:6px 10px;color:#065f46;font-weight:600;">
                  🎯 {html_lib.escape(inv['lag_note'])}
                </div>
              </div>
            </div>
            """
        )

    lines.append(f"📊 {board} {len(all_matches)} 场外盘与竞彩总览")
    html_rows = []
    moved_set = set(moved_codes)
    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        p_now = cur["ext_probs_pct"]
        p_b0 = b0.get("ext_probs_pct") or p_now
        movement = probabilities = "待核"
        if p_now:
            dh = round(p_now[0] - p_b0[0], 1)
            da = round(p_now[2] - p_b0[2], 1)
            movement = f"基线{b0.get('ext_now_1x2')}->现{cur.get('ext_now_1x2')} (主{dh:+.1f}pp/客{da:+.1f}pp)"
            probabilities = f"胜 {p_now[0]:.1f}% ({dh:+.1f}pp)<br>平 {p_now[1]:.1f}%<br>负 {p_now[2]:.1f}% ({da:+.1f}pp)"
        flag = "🚨异动 " if code in moved_set else ""
        b0_spf = b0.get("jczq_open_spf") or b0.get("jczq_spf")
        cur_spf = cur.get("jczq_spf")
        spf_cell_txt = f"初{b0_spf}->现{cur_spf}" if (b0_spf and cur_spf and b0_spf != cur_spf) else f"{cur_spf}"
        spf_cell_html = (
            f"0球初: {b0_spf}<br><b>0球现: {cur_spf}</b>"
            if (b0_spf and cur_spf and b0_spf != cur_spf)
            else f"0球: <b>{cur_spf}</b> <span style='color:#15803d;font-size:11px;'>(初盘未变)</span>"
        )
        if not cur_spf:
            spf_cell_txt = spf_cell_html = "0球报价待核"
        lines.append(
            f"  [{flag}{code}] {m_cfg['league']} {m_cfg['home_cn']}vs{m_cfg['away_cn']} | "
            f"外盘({cur['ext_source']}): {movement} | "
            f"竞彩0球:{spf_cell_txt} | 让({_line_label(m_cfg)}):{cur.get('jczq_rqspf') or '待核'}"
        )
        bg = "background:#fef2f2;" if code in moved_set else ""
        html_rows.append(
            f"""
            <tr style="{bg}">
              <td style="padding:7px;border:1px solid #e5e7eb;"><b>{flag}{code}</b><br>{html_lib.escape(m_cfg['league'])}<br>{html_lib.escape(m_cfg['home_cn'])} vs {html_lib.escape(m_cfg['away_cn'])}</td>
              <td style="padding:7px;border:1px solid #e5e7eb;">{html_lib.escape(cur['ext_source'])}<br>初: {cur.get('ext_open_1x2') or '待核'}<br>{html_lib.escape(movement)}</td>
              <td style="padding:7px;border:1px solid #e5e7eb;">{probabilities}</td>
              <td style="padding:7px;border:1px solid #e5e7eb;">{spf_cell_html}<br>让({_line_label(m_cfg)}): <b>{cur.get('jczq_rqspf') or '待核'}</b></td>
            </tr>
            """
        )

    golden_codes = [inv["code"] for inv in investigations if inv.get("alert_tier") == "GOLDEN_BUY"]
    veto_codes = [inv["code"] for inv in investigations if inv.get("alert_tier") != "GOLDEN_BUY"]
    if golden_codes:
        ask_cmd = f"刚收到云端高返买点候选邮件（通过五维初审场次：{', '.join(golden_codes)}），结合查到的原因帮我拍板这场能不能买！"
        veto_note_html = (
            f"<div style='margin-top:6px;color:#991b1b;font-weight:600;'>🛑 同批已否决纯排雷场次（不建议买）：{html_lib.escape(', '.join(veto_codes))}</div>"
            if veto_codes
            else ""
        )
        top_decision_box_html = f"""
      <div style="background:#f0fdf4;border:1px dashed #16a34a;border-radius:8px;padding:10px 14px;margin:10px 0;font-size:13px;color:#14532d;">
        <b>🔥 本批检出通过五维初审的候选买点（{html_lib.escape(', '.join(golden_codes))}），复制下面这句发给 AI 终审拍板：</b><br>
        <code style="display:block;margin-top:4px;background:#dcfce7;padding:6px 8px;border-radius:4px;color:#14532d;">{html_lib.escape(ask_cmd)}</code>
        {veto_note_html}
      </div>"""
        lines.insert(3, f"✅ 通过五维初审候选买点：{', '.join(golden_codes)}" + (f" ｜ 🛑 同批排雷不买：{', '.join(veto_codes)}" if veto_codes else ""))
    else:
        top_decision_box_html = f"""
      <div style="background:#fef2f2;border:1px solid #dc2626;border-radius:8px;padding:10px 14px;margin:10px 0;font-size:13px;color:#7f1d1d;">
        <b>🛑 云端五维买点硬审结论：本批异动（{html_lib.escape(', '.join(moved_codes) or '无')}）均未通过买点审核，全部属于【避坑排雷提醒】，不建议购买！（无需下注）</b>
      </div>"""
        lines.insert(3, f"🛑 五维买点硬审结论：本批异动（{', '.join(moved_codes) or '无'}）均未通过买点审核，属纯排雷提醒，不建议购买！")

    html_body = f"""
    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;max-width:740px;margin:0 auto;color:#111827;line-height:1.5;">
      <h2 style="margin-bottom:4px;color:#1d4ed8;">{html_lib.escape(hdr_title)}</h2>
      <p style="margin:2px 0;color:#4b5563;font-size:12.5px;">检测时间 {now_str} ｜ 数据源 {html_lib.escape(jczq_src)} + {html_lib.escape(coverage)}</p>
      {top_decision_box_html}
      {''.join(inv_cards_html)}
      <h3 style="font-size:14px;margin:18px 0 6px;">📊 {board} {len(all_matches)} 场外盘与竞彩SP对照表</h3>
      <table style="border-collapse:collapse;width:100%;font-size:12px;">
        <thead>
          <tr style="background:#f3f4f6;text-align:left;">
            <th style="padding:7px;border:1px solid #e5e7eb;">场次/对阵</th>
            <th style="padding:7px;border:1px solid #e5e7eb;">外盘走势(初/基线→现)</th>
            <th style="padding:7px;border:1px solid #e5e7eb;">外盘去水真率</th>
            <th style="padding:7px;border:1px solid #e5e7eb;">竞彩实时SP</th>
          </tr>
        </thead>
        <tbody>
          {''.join(html_rows)}
        </tbody>
      </table>
    </div>
    """
    return "\n".join(lines), html_body


def main() -> int:
    parser = argparse.ArgumentParser(description="JCZQ Event-Driven Cloud External Odds Watcher & Root-Cause Investigator")
    parser.add_argument("--mode", choices=("auto", "test", "force-evening"), default="auto")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8-sig")) if CONFIG_PATH.exists() else {}
    state = json.loads(STATE_PATH.read_text(encoding="utf-8-sig")) if STATE_PATH.exists() else {}

    now_dt = datetime.now(CST)
    now_str = now_dt.strftime("%Y-%m-%d %H:%M:%S CST")

    sess = requests.Session()
    sess.headers.update(HEADERS)

    all_matches, jczq_src = discover_live_jczq_board(sess, cfg, state)
    is_test_mode = args.mode == "test"
    production = not args.dry_run and not is_test_mode
    snapshots: Dict[str, dict] = {}

    def report(accepted=0):
        rows = list(snapshots.values())
        domestic = sum(bool(s.get("jczq_spf") or s.get("jczq_rqspf")) for s in rows)
        external = sum(bool(s.get("is_live_ext")) for s in rows)
        cached = sum(bool(m.get("cached_fixture")) for m in all_matches)
        if jczq_src == "竞彩数据源不可用":
            status = "source_error"
        elif not all_matches:
            status = "empty"
        elif cached or min(domestic, external) < len(all_matches):
            status = "degraded"
        else:
            status = "ok"
        detail = dict(
            time_cst=now_str, source=jczq_src, status=status,
            on_sale=None if cached or status == "source_error" else len(all_matches),
            domestic_live=domestic, external_live=external,
            pinnacle=sum(bool(s.get("pin_now_1x2")) for s in rows),
            draftkings=sum(bool(s.get("dk_now_1x2")) for s in rows),
            eu500=sum(s.get("book") == EU for s in rows), cached=cached,
            alerts=accepted, mail="accepted" if accepted else "silent",
        )
        if production:
            from watch_health import record_scan
            record_scan(**detail)
        else:
            print(json.dumps(detail, ensure_ascii=False))
        return 0

    if not all_matches:
        return report()

    sw_paths = [m.get("steamwatch_path", "") for m in all_matches if m.get("steamwatch_path")]
    espn_slugs = [m.get("espn_slug", "") for m in all_matches if m.get("espn_slug")]
    dt_set = {
        (now_dt + timedelta(days=offset)).strftime("%Y%m%d")
        for offset in (-1, 0, 1, 2, 3)
    }
    for m_cfg in all_matches:
        ko_dt = parse_cst(m_cfg.get("kickoff_cst", ""))
        if ko_dt:
            for offset in (-1, 0, 1):
                dt_set.add((ko_dt + timedelta(days=offset)).strftime("%Y%m%d"))
    date_tokens = sorted(dt_set)

    with ThreadPoolExecutor(max_workers=2) as ex:
        f_sw = ex.submit(fetch_steamwatch_league_quotes, sess, sw_paths, all_matches)
        f_es = ex.submit(fetch_espn_quotes, sess, espn_slugs, date_tokens)
        sw_quotes = f_sw.result()
        espn_quotes = f_es.result()

    baseline_matches: Dict[str, Dict[str, Any]] = dict((state.get("baseline") or {}).get("matches") or {})
    last_alerted: Dict[str, Dict[str, Any]] = dict(state.get("last_alerted_matches") or {})
    last_alert_meta: Dict[str, Dict[str, Any]] = dict(state.get("last_alert_meta") or {})

    # Prune stale matches ONLY after kickoff+2h so early-opened multi-day baselines are never wiped out
    active_codes = {m["jczq_num"] for m in all_matches}
    state_dirty = False
    for old_k in list(baseline_matches.keys()):
        if old_k not in active_codes:
            old_ko = parse_cst((baseline_matches[old_k] or {}).get("kickoff_cst", ""))
            if old_ko is not None and now_dt < old_ko + timedelta(hours=2):
                continue
            del baseline_matches[old_k]
            last_alerted.pop(old_k, None)
            last_alert_meta.pop(old_k, None)
            state_dirty = True

    comparison_prev: Dict[str, dict] = {}
    comparison_base: Dict[str, dict] = {}
    newly_seeded_codes: List[str] = []

    # Identify any minor/Asian matches missing both Pinnacle & ESPN DraftKings and pull 500.com 百家欧赔 3rd-source fallback!
    prelim_unmatched = [
        m["jczq_num"]
        for m in all_matches
        if not any(match_quote_to_fixture(m, q) and _valid_three(q.get("now_1x2")) for q in sw_quotes)
        and not any(match_quote_to_fixture(m, q) and _valid_three(q.get("now_1x2")) for q in espn_quotes)
    ]
    eu500_fallback = fetch_500_eu_fallback_quotes(sess, prelim_unmatched) if prelim_unmatched else {}

    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        b0 = baseline_matches.get(code) or {}
        # Weekly JCZQ numbers are reusable. Never inherit a different fixture's prices/cooldown.
        if b0 and (
            any(b0.get(k) and m_cfg.get(k) and b0[k] != m_cfg[k] for k in ("home_cn", "away_cn"))
            or (parse_cst(b0.get("kickoff_cst")) and parse_cst(m_cfg.get("kickoff_cst"))
                and parse_cst(b0["kickoff_cst"]) != parse_cst(m_cfg["kickoff_cst"]))
        ):
            baseline_matches.pop(code, None)
            last_alerted.pop(code, None)
            last_alert_meta.pop(code, None)
            b0 = {}
        spf = _valid_three(m_cfg.get("jczq_spf")) if not m_cfg.get("cached_fixture") else None
        rqspf = _valid_three(m_cfg.get("jczq_rqspf")) if not m_cfg.get("cached_fixture") else None
        pin_q = next((q for q in sw_quotes if match_quote_to_fixture(m_cfg, q)), None)
        dk_q = next((q for q in espn_quotes if match_quote_to_fixture(m_cfg, q)), None)
        ko_m = parse_cst(m_cfg.get("kickoff_cst", ""))
        minutes = round((ko_m - now_dt).total_seconds() / 60.0, 1) if ko_m else None
        market, reference, original, books = _market_frame(
            b0, last_alerted.get(code) or b0, pin_q, dk_q, eu500_fallback.get(code), minutes, now_str,
        )
        comparison_prev[code] = reference
        comparison_base[code] = original
        snap = {
            "home_cn": m_cfg["home_cn"],
            "away_cn": m_cfg["away_cn"],
            "league": m_cfg["league"],
            "kickoff_cst": m_cfg.get("kickoff_cst", ""),
            **market,
            "jczq_open_spf": b0.get("jczq_open_spf") or b0.get("jczq_spf") or spf,
            "jczq_open_rqspf": b0.get("jczq_open_rqspf") or b0.get("jczq_rqspf") or rqspf,
            "jczq_last_spf": b0.get("jczq_last_spf") or b0.get("jczq_spf") or spf,
            "jczq_spf": spf,
            "jczq_rqspf": rqspf,
            "rq": m_cfg["rq"],
            "en_home": (dk_q or pin_q or {}).get("en_home", ""),
            "en_away": (dk_q or pin_q or {}).get("en_away", ""),
            "espn_slug": (dk_q or {}).get("espn_slug") or m_cfg.get("espn_slug", ""),
            "espn_event_id": (dk_q or {}).get("espn_event_id", ""),
            "espn_home_id": (dk_q or {}).get("espn_home_id", ""),
            "espn_away_id": (dk_q or {}).get("espn_away_id", ""),
            "home_record": (dk_q or {}).get("home_record", ""),
            "away_record": (dk_q or {}).get("away_record", ""),
        }
        snapshots[code] = snap

        # Seed initial baseline silently for brand-new matches (or upgrade placeholder baseline once live ext arrives)
        if not b0 or (market["is_live_ext"] and not b0.get("is_live_ext")):
            baseline_matches[code] = {**snap, "books": books}
            last_alerted[code] = snap
            newly_seeded_codes.append(code)
            state_dirty = True
        else:
            updated = {
                **b0,
                "books": books,
                "rq": m_cfg["rq"],
                "jczq_open_spf": snap["jczq_open_spf"],
                "jczq_open_rqspf": snap["jczq_open_rqspf"],
                "jczq_last_spf": spf or b0.get("jczq_last_spf") or b0.get("jczq_spf"),
            }
            if updated != b0:
                baseline_matches[code] = updated
                state_dirty = True

    th = cfg.get("alert_thresholds") or {
        "ext_prob_step_pp": 1.5,
        "ext_prob_cum_from_baseline_pp": 2.0,
        "ext_prob_min_step_with_cum_pp": 1.2,
    }
    only_lag_or_major_risk = bool(cfg.get("only_alert_lag_buy_or_major_risk", False))

    adjusted_matches: List[Dict[str, Any]] = []
    trigger_map: Dict[str, str] = {}
    lag_sniper_map: Dict[str, Dict[str, Any]] = {}
    cooldown_bypass_xi_check: set[str] = set()
    cooldown_min = int(th.get("per_match_cooldown_minutes", 35))

    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        if code in newly_seeded_codes:
            # First time recording baseline: never fire an adjustment alert
            continue
        ko_dt = parse_cst(m_cfg.get("kickoff_cst", ""))
        if ko_dt and now_dt >= ko_dt - timedelta(minutes=3):
            # Already kicked off: ignore post-kickoff movements
            continue

        cur = snapshots[code]
        prev = comparison_prev[code]
        base = comparison_base[code]
        meta_cur = last_alert_meta.get(code) or {}
        lag_sig = detect_favorite_continuation_lag(cur, prev, base, th, last_meta=meta_cur)
        if lag_sig:
            lag_sniper_map[code] = lag_sig
            trig = lag_sig["trigger_label"]
        else:
            trig = detect_external_adjustment(cur, prev, base, th)
        if not trig and ko_dt and 180 < (ko_dt - now_dt).total_seconds() <= 75 * 60:
            if not meta_cur.get("xi_checked_done"):
                xi_ready, xi_trig = _probe_official_xi_rotation(sess, m_cfg, cur)
                if xi_ready:
                    last_alert_meta.setdefault(code, {})["xi_checked_done"] = True
                    state_dirty = True
                if xi_trig:
                    adjusted_matches.append(m_cfg)
                    trigger_map[code] = xi_trig
                    continue
        if trig:
            # Anti-spam cooldown: skip same match within 35 min unless large >=2.5pp move or inside T-75 official XI window
            meta = last_alert_meta.get(code) or {}
            last_ts = parse_cst(meta.get("ts_cst", "")) if meta.get("ts_cst") else None
            p_now = cur["ext_probs_pct"]
            p_prev = prev.get("ext_probs_pct") or p_now
            max_step_pp = max(abs(p_now[0] - p_prev[0]), abs(p_now[2] - p_prev[2]))
            in_cooldown = bool(last_ts and (now_dt - last_ts).total_seconds() < cooldown_min * 60)
            if in_cooldown and max_step_pp < 2.5:
                in_xi_window = bool(ko_dt and 0 <= (ko_dt - now_dt).total_seconds() <= 75 * 60)
                if in_xi_window and not meta.get("has_official_xi"):
                    cooldown_bypass_xi_check.add(code)
                else:
                    print(f"[{now_str}] Cooldown skip ({code}): last alert at {meta.get('ts_cst')} (<{cooldown_min}m, step={max_step_pp:.1f}pp).")
                    continue
            adjusted_matches.append(m_cfg)
            trigger_map[code] = trig

    def save_state():
        if not production:
            return
        state["watch_date"] = now_dt.strftime("%Y-%m-%d")
        state["baseline"] = {"ts_cst": now_str, "matches": baseline_matches}
        state["last_alerted_matches"] = last_alerted
        state["last_alert_meta"] = last_alert_meta
        STATE_PATH.parent.mkdir(parents=True, exist_ok=True)
        temporary = STATE_PATH.with_suffix(".tmp")
        temporary.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
        temporary.replace(STATE_PATH)

    if is_test_mode:
        if not adjusted_matches:
            # For manual test/dry-run inspection only: pick the match with largest opener->now drift to demo cause lookup
            def demo_move(m):
                quote = snapshots[m["jczq_num"]]
                if not quote["is_live_ext"]:
                    return -1.0
                return abs(quote["ext_probs_pct"][0] - _pct(quote["ext_open_1x2"])[0])
            best_demo = max(all_matches, key=demo_move)
            adjusted_matches = [best_demo]
            trigger_map[best_demo["jczq_num"]] = "手动自检演示（初盘→当前外盘偏差最大场次查因样例）"
    elif not adjusted_matches:
        if state_dirty:
            if newly_seeded_codes:
                state["last_silent_seed_cst"] = now_str
            save_state()
        return report()

    # External odds adjusted! Automatically investigate root causes for every adjusted match before emailing!
    investigations: List[Dict[str, Any]] = []
    final_adjusted: List[Dict[str, Any]] = []
    for m_cfg in adjusted_matches:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        base = comparison_base[code]
        prev = comparison_prev[code]
        inv = investigate_external_move_reason(
            sess,
            m_cfg,
            cur,
            base,
            prev,
            now_dt,
            trigger_label=trigger_map.get(code, ""),
            lag_sniper_info=lag_sniper_map.get(code),
        )
        if not is_test_mode and code in cooldown_bypass_xi_check and not inv.get("has_official_xi"):
            print(f"[{now_str}] Cooldown hold ({code}): official XI not yet released, suppressing repeat alert.")
            continue

        is_xi_trig = "官宣11v11首发首次出炉" in (trigger_map.get(code, ""))
        is_major_fav_crash = (
            inv.get("alert_tier") == "FAV_DROP_NO_BET"
            and min(float(inv.get("dh_open") or 0.0), float(inv.get("da_open") or 0.0)) <= -3.0
        )
        is_actionable_alert = (inv.get("alert_tier") == "GOLDEN_BUY") or is_xi_trig or is_major_fav_crash

        if not is_test_mode and only_lag_or_major_risk and not is_actionable_alert:
            # Consume non-buy noise reference silently so we don't spam "无买点" emails every 10 minutes
            _remember_market(baseline_matches[code]["books"], cur)
            last_alerted[code] = cur
            state_dirty = True
            print(f"[{now_str}] Silent non-buy noise filtered ({code}): tier={inv.get('alert_tier')}.")
            continue

        investigations.append(inv)
        final_adjusted.append(m_cfg)
        if not is_test_mode:
            prev_m = dict(last_alert_meta.get(code) or {})
            _remember_market(baseline_matches[code]["books"], cur)
            last_alerted[code] = cur
            new_meta = {
                **prev_m,
                "ts_cst": now_str,
                "has_official_xi": bool(inv.get("has_official_xi")),
                "xi_checked_done": bool(prev_m.get("xi_checked_done") or inv.get("xi_comparable")),
            }
            if inv.get("alert_tier") == "GOLDEN_BUY" and inv.get("lag_side_idx") in (0, 2) and inv.get("lag_side_prob"):
                new_meta[f"lag_sniper_prob_{inv['lag_side_idx']}"] = float(inv["lag_side_prob"])
            last_alert_meta[code] = new_meta

    if not investigations and not is_test_mode:
        if state_dirty:
            save_state()
        return report()

    adjusted_matches = final_adjusted
    moved_brief = " / ".join(f"{m['jczq_num']}{m['home_cn']}vs{m['away_cn']}" for m in adjusted_matches[:3])
    if len(adjusted_matches) > 3:
        moved_brief += f" 等{len(adjusted_matches)}场"

    has_xi_rot_trig = any("官宣11v11首发首次出炉" in (trigger_map.get(inv["code"], "")) for inv in investigations)
    golden_invs = [inv for inv in investigations if inv.get("alert_tier") == "GOLDEN_BUY"]
    lag_sniper_invs = [inv for inv in golden_invs if inv.get("is_lag_sniper")]
    veto_cnt = len(investigations) - len(golden_invs)
    if is_test_mode:
        subject = f"🧪 [自检样例] 竞足外盘异动自动查因报告 ({moved_brief})"
    elif lag_sniper_invs:
        sniper_tags = " / ".join(f"{inv['code']}{inv.get('golden_buy_desc', '')}" for inv in lag_sniper_invs)
        extra_v = f" (另含{veto_cnt}场排雷)" if veto_cnt > 0 else ""
        subject = f"⚡ [时间差下单提醒!] {sniper_tags} 外盘继续降赔·竞彩未变{extra_v}"
    elif golden_invs:
        golden_tags = " / ".join(f"{inv['code']}{inv.get('golden_buy_desc', '')}" for inv in golden_invs)
        extra_v = f" (另含{veto_cnt}场排雷不买)" if veto_cnt > 0 else ""
        subject = f"🔥 [高返黄金买点!] {golden_tags} 外盘先动体彩未砍{extra_v}"
    elif has_xi_rot_trig:
        subject = f"📋 [官宣首发大轮换预警·无直接买点] {moved_brief} (核查持仓避险)"
    elif any(inv.get("alert_tier") in ("FAV_DROP_NO_BET", "DOG_VETO_WARN") for inv in investigations):
        subject = f"🛑 [盘口异动排雷·本批无买点] {moved_brief} (未过五维硬审·不建议买)"
    elif any(inv.get("alert_tier") == "BUBBLE_WARN" for inv in investigations):
        subject = f"🫧 [场面泡沫排雷·本批无买点] {moved_brief} (低控球被围殴·禁追)"
    elif any(inv.get("alert_tier") == "LONGSHOT_WATCH" for inv in investigations):
        subject = f"👀 [非稳胆异动观察·无买点] {moved_brief} (胜率未达稳胆底线)"
    elif all(inv.get("alert_tier") == "WARNING_ONLY" for inv in investigations):
        subject = f"⚠️ [外盘异动排雷·无买点] {moved_brief} (体彩已砍水或走势反转)"
    else:
        subject = f"📡 [外盘异动观察·无买点] {moved_brief} 外盘调整归因报告"

    text_body, html_body = build_adjustment_email(
        now_str=now_str,
        jczq_src=jczq_src,
        all_matches=all_matches,
        snapshots=snapshots,
        baseline_matches=comparison_base,
        investigations=investigations,
        trigger_map=trigger_map,
        is_test_mode=is_test_mode,
    )

    if args.dry_run or is_test_mode:
        print(text_body)
    if args.dry_run:
        return report()
    send_qq_email(subject=subject, text_body=text_body, html_body=html_body)
    if production:
        state["last_alert_sent_cst"] = now_str
        from review_signals import remember_signals
        remember_signals(state, investigations, snapshots, now_str)
        save_state()
    return report(len(investigations))


if __name__ == "__main__":
    raise SystemExit(main())
