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
from email.utils import formataddr
import html as html_lib
import json
import math
import os
from pathlib import Path
import re
import smtplib
import ssl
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
    "scores24",
    "squawka",
    "predictions today",
    "sofascore prediction",
    "彩票预测",
    "红单推荐",
    "精准推荐",
)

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
    ("欧国联", "uefa.nations", ""),
    ("澳超", "aus.1", ""),
    ("洲际杯", "fifa.intercontinental_cup", ""),
)

# Complete Chinese -> English team keyword map (synced with jczq-model/ext_odds_feeder.py)
CN_TEAM_ALIASES: Dict[str, Tuple[str, ...]] = {
    "利物浦": ("liverpool",),
    "波尔图": ("porto",),
    "多特蒙德": ("dortmund",),
    "国际米兰": ("inter", "internazionale"),
    "贝蒂斯": ("betis",),
    "科莫": ("como",),
    "埃因霍温": ("psv", "eindhoven"),
    "马竞": ("atletico", "atlético"),
    "马德里竞技": ("atletico", "atlético"),
    "林茨": ("lask", "linz"),
    "费内巴切": ("fenerbahce", "fenerbahçe"),
    "朗斯": ("lens",),
    "博德闪耀": ("bodo", "bodø", "glimt"),
    "斯图加特": ("stuttgart",),
    "里尔": ("lille",),
    "阿森纳": ("arsenal",),
    "皇马": ("real madrid",),
    "皇家马德里": ("real madrid",),
    "巴萨": ("barcelona",),
    "巴塞罗那": ("barcelona",),
    "曼城": ("manchester city", "man city"),
    "拜仁": ("bayern",),
    "罗马": ("roma",),
    "里斯本": ("sporting",),
    "那不勒斯": ("napoli",),
    "布鲁日": ("brugge",),
    "维拉": ("aston villa",),
    "巴黎圣曼": ("saint-germain", "psg"),
    "巴黎圣日耳曼": ("saint-germain", "psg"),
    "巴黎FC": ("paris fc",),
    "大巴黎": ("saint-germain", "psg"),
    "曼联": ("manchester united", "man utd"),
    "莱红牛": ("leipzig",),
    "莱比锡": ("leipzig",),
    "比利亚雷": ("villarreal",),
    "马赛": ("marseille",),
    "塞尔塔": ("celta",),
    "比亚韦": ("jagiellonia", "bialystok", "białystok"),
    "乔治罗尼亚": ("jagiellonia", "bialystok"),
    "水晶宫": ("crystal palace",),
    "安德莱": ("anderlecht",),
    "霍芬海姆": ("hoffenheim",),
    "阿尔克马": (" az ", "alkmaar"),
    "格风暴": ("sturm", "graz"),
    "格拉茨": ("sturm", "graz"),
    "AC米兰": ("milan",),
    "桑德兰": ("sunderland",),
    "里昂": ("lyon",),
    "圣吉联合": ("union", "gilloise"),
    "勒沃库森": ("leverkusen",),
    "贝西克塔": ("besiktas", "beşiktaş"),
    "伯恩茅斯": ("bournemouth",),
    "比尔森": ("plzen", "plzeň"),
    "雷恩": ("rennes", "rennais"),
    "萨格勒布": ("dinamo zagreb", "zagreb"),
    "采列": ("celje",),
    "奥林匹亚": ("olympiakos", "olympiacos"),
    "奥莫尼亚": ("omonia", "omonoia"),
    "凯尔特人": ("celtic",),
    "奈梅亨": ("nijmegen", " nec "),
    "弗赖堡": ("freiburg",),
    "帕纳辛纳": ("panathinaikos",),
    "哥本哈根": ("copenhagen", "københavn"),
    "卢加诺": ("lugano",),
    "赫塔费": ("getafe",),
    "中日德兰": ("midtjylland",),
    "布兰": ("brann",),
    "布拉加": ("braga",),
    "特拉布宗": ("trabzonspor",),
    "亚特兰大": ("atalanta",),
    "本菲卡": ("benfica",),
    "皇家社会": ("real sociedad",),
    "萨尔茨堡": ("salzburg",),
    "布拉格斯巴达": ("sparta prague", "sparta"),
    "波兹南": ("lech", "poznan"),
    "费伦茨": ("ferencvaros", "ferencváros"),
    "圣特赖登": ("truiden", "truidense"),
    "圣图尔登": ("truiden", "truidense"),
    "阿贾克斯": ("ajax",),
    "哈茨": ("hearts",),
    "哈伊杜克": ("hajduk",),
    "北西兰": ("nordsjaelland", "nordsjælland"),
    "奥胡斯": (" agf ", "aarhus"),
    "特温特": ("twente",),
    "图恩": ("thun",),
    "根特": ("gent",),
    "切尔西": ("chelsea",),
    "热刺": ("tottenham", "spurs"),
    "埃弗顿": ("everton",),
    "诺丁汉": ("nottingham", "forest"),
    "西汉姆": ("west ham",),
    "狼队": ("wolverhampton", "wolves"),
    "伍尔弗汉普顿": ("wolverhampton", "wolves"),
    "布莱顿": ("brighton",),
    "富勒姆": ("fulham",),
    "布伦特": ("brentford",),
    "纽卡斯尔": ("newcastle united", "newcastle"),
    "利兹联": ("leeds",),
    "伊普斯": ("ipswich",),
    "莱斯特城": ("leicester",),
    "南安普敦": ("southampton",),
    "南安普顿": ("southampton",),
    "伯恩利": ("burnley",),
    "西布罗姆": ("west brom",),
    "西布朗": ("west brom",),
    "谢菲联": ("sheffield united", "sheff utd"),
    "谢菲尔德联": ("sheffield united", "sheff utd"),
    "谢菲尔德星期三": ("sheffield wednesday",),
    "考文垂": ("coventry",),
    "赫尔城": ("hull",),
    "伯明翰": ("birmingham",),
    "米尔沃尔": ("millwall",),
    "查尔顿": ("charlton",),
    "沃特福德": ("watford",),
    "卡迪夫": ("cardiff",),
    "斯旺西": ("swansea",),
    "米堡": ("middlesbrough",),
    "米德尔斯堡": ("middlesbrough",),
    "诺维奇": ("norwich",),
    "布莱克本": ("blackburn",),
    "女王巡游": ("queens park", "qpr"),
    "女王公园巡游者": ("queens park", "qpr"),
    "女王公园": ("queen's park", "queens park", "qpr"),
    "斯托克城": ("stoke",),
    "德比郡": ("derby",),
    "布里斯托": ("bristol city",),
    "普雷斯顿": ("preston",),
    "朴茨茅斯": ("portsmouth",),
    "普利茅斯": ("plymouth",),
    "牛津联": ("oxford",),
    "卢顿": ("luton",),
    "雷克斯": ("wrexham",),
    "雷克瑟姆": ("wrexham",),
    "博尔顿": ("bolton",),
    "彼得堡联": ("peterborough",),
    "林肯城": ("lincoln city",),
    "巴恩斯利": ("barnsley",),
    "哈德斯": ("huddersfield",),
    "雷丁": ("reading",),
    "维冈": ("wigan",),
    "尤文": ("juventus",),
    "佛罗伦萨": ("fiorentina",),
    "拉齐奥": ("lazio",),
    "博洛尼亚": ("bologna",),
    "乌迪内斯": ("udinese",),
    "卡利亚里": ("cagliari",),
    "威尼斯": ("venezia",),
    "维罗纳": ("verona",),
    "萨索洛": ("sassuolo",),
    "帕尔马": ("parma",),
    "热那亚": ("genoa",),
    "蒙扎": ("monza",),
    "都灵": ("torino",),
    "莱切": ("lecce",),
    "恩波利": ("empoli",),
    "弗洛西诺": ("frosinone",),
    "弗罗西诺内": ("frosinone",),
    "巴勒莫": ("palermo",),
    "克雷莫纳": ("cremonese",),
    "比萨": ("pisa",),
    "桑普": ("sampdoria",),
    "切塞纳": ("cesena",),
    "斯佩齐亚": ("spezia",),
    "奥萨苏纳": ("osasuna",),
    "毕尔巴鄂": ("athletic", "bilbao"),
    "西班牙人": ("espanyol",),
    "巴列卡诺": ("rayo", "vallecano"),
    "巴伦西亚": ("valencia",),
    "瓦伦西亚": ("valencia",),
    "塞维利亚": ("sevilla",),
    "马略卡": ("mallorca",),
    "阿拉维斯": ("alaves", "alavés"),
    "赫罗纳": ("girona",),
    "拉斯帕尔马斯": ("las palmas",),
    "巴利亚多利德": ("valladolid",),
    "莱万特": ("levante",),
    "埃尔切": ("elche",),
    "桑坦德": ("racing santander", "santander"),
    "拉科": ("deportivo", "coruna", "coruña"),
    "马拉加": ("malaga", "málaga"),
    "阿尔梅里亚": ("almeria", "almería"),
    "格拉纳达": ("granada",),
    "埃瓦尔": ("eibar",),
    "萨拉戈萨": ("zaragoza",),
    "希洪": ("gijon", "gijón"),
    "奥维耶多": ("oviedo",),
    "加的斯": ("cadiz", "cádiz"),
    "莱加内斯": ("leganes", "leganés"),
    "门兴": ("monchengladbach", "mönchengladbach", "gladbach"),
    "法兰克福": ("frankfurt",),
    "奥格斯堡": ("augsburg",),
    "科隆": ("cologne", "köln", "koln"),
    "不来梅": ("werder", "bremen"),
    "不莱梅": ("werder", "bremen"),
    "柏林联合": ("union berlin",),
    "柏林联": ("union berlin",),
    "美因茨": ("mainz",),
    "沃尔夫斯堡": ("wolfsburg",),
    "狼堡": ("wolfsburg",),
    "圣保利": ("st. pauli", "st pauli"),
    "柏林赫塔": ("hertha",),
    "波鸿": ("bochum",),
    "海登海姆": ("heidenheim",),
    "基尔": ("holstein kiel", " kiel "),
    "汉堡": ("hamburger", "hamburg"),
    "沙尔克": ("schalke",),
    "汉诺威": ("hannover",),
    "帕德博恩": ("paderborn",),
    "埃沃斯堡": ("elversberg",),
    "马格德堡": ("magdeburg",),
    "纽伦堡": ("nurnberg", "nürnberg"),
    "凯泽斯劳滕": ("kaiserslautern",),
    "比勒费尔德": ("bielefeld",),
    "卡尔斯鲁厄": ("karlsruhe", "karlsruher"),
    "达姆施塔": ("darmstadt",),
    "菲尔特": ("fürth", "furth", "greuther"),
    "不伦瑞克": ("braunschweig",),
    "德累斯顿": ("dresden",),
    "奥斯纳": ("osnabrück", "osnabruck"),
    "科特布斯": ("cottbus",),
    "摩纳哥": ("monaco",),
    "尼斯": (" nice ", "ogc nice"),
    "斯特拉斯": ("strasbourg",),
    "布雷斯特": ("brest",),
    "勒阿弗尔": ("le havre", "havre"),
    "欧塞尔": ("auxerre",),
    "图卢兹": ("toulouse",),
    "南特": ("nantes",),
    "兰斯": ("reims",),
    "蒙彼利埃": ("montpellier",),
    "昂热": ("angers",),
    "圣埃蒂安": ("saint-etienne", "saint-étienne", "st etienne"),
    "洛里昂": ("lorient",),
    "梅斯": ("metz",),
    "克莱蒙": ("clermont",),
    "费耶诺德": ("feyenoord",),
    "海伦芬": ("heerenveen",),
    "前进之鹰": ("go ahead",),
    "乌德勒支": ("utrecht",),
    "兹沃勒": ("zwolle", "pec "),
    "格罗宁根": ("groningen",),
    "威廉二世": ("willem ii",),
    "特尔斯达": ("telstar",),
    "SBV精英": ("excelsior",),
    "福图纳": ("fortuna sittard", "sittard"),
    "鹿斯巴达": ("sparta rotterdam",),
    "鹿特丹斯巴达": ("sparta rotterdam",),
    "海牙": ("den haag", "ado "),
    "坎布尔": ("cambuur",),
    "赫拉克勒": ("heracles",),
    "福伦丹": ("volendam",),
    "格拉夫": ("graafschap",),
    "布雷达": ("breda", "nac "),
    "瓦尔韦克": ("waalwijk", "rkc"),
    "阿尔梅勒": ("almere",),
    "罗达JC": ("roda",),
    "埃门": ("emmen",),
    "芬洛": ("venlo", "vvv"),
    "登博思": ("den bosch",),
    "邓伯什": ("den bosch",),
    "多德雷赫特": ("dordrecht",),
    "吉维森特": ("gil vicente",),
    "吉尔维森特": ("gil vicente",),
    "阿罗卡": ("arouca",),
    "卡萨皮亚": ("casa pia",),
    "法马利康": ("famalicao", "famalicão"),
    "吉马良斯": ("guimaraes", "guimarães", "vitoria sc"),
    "圣克拉拉": ("santa clara",),
    "摩雷伦斯": ("moreirense",),
    "埃斯托里尔": ("estoril",),
    "里奥阿维": ("rio ave",),
    "葡国民": ("nacional",),
    "亨克": ("genk",),
    "鲁汶": ("leuven",),
    "标准列日": ("standard liege", "standard liège", "standard"),
    "沙勒罗瓦": ("charleroi",),
    "安特卫普": ("antwerp",),
    "流浪者": ("rangers",),
    "阿伯丁": ("aberdeen",),
    "希伯尼安": ("hibernian",),
    "邓迪联": ("dundee united",),
    "巴塞尔": ("basel",),
    "年轻人": ("young boys",),
    "苏黎世": ("zurich", "zürich"),
    "加拉塔萨": ("galatasaray",),
    "贝红星": ("crvena zvezda", "red star belgrade"),
    "雅典AEK": ("aek athens", "aek "),
    "塞萨洛尼基": ("paok",),
    "神户胜利": ("vissel", "kobe"),
    "清水心跳": ("shimizu",),
    "清水鼓动": ("shimizu",),
    "大阪钢巴": ("gamba", "gosaka"),
    "东京绿茵": ("tokyo verdy", "verdy"),
    "广岛三箭": ("hiroshima", "sanfrecce"),
    "鹿岛鹿角": ("kashima",),
    "磐田喜悦": ("iwata", "jubilo"),
    "新潟天鹅": ("niigata", "albirex"),
    "大阪樱花": ("cerezo", "cosaka"),
    "町田泽维": ("machida",),
    "柏太阳神": ("kashiwa", "reysol"),
    "浦和红钻": ("urawa",),
    "川崎前锋": ("kawasaki", "frontale"),
    "横滨水手": ("marinos", "fmarinos"),
    "横滨FC": ("yokohama fc",),
    "FC东京": ("fc tokyo", "fctokyo"),
    "东京FC": ("fc tokyo", "fctokyo"),
    "名古屋鲸": ("nagoya", "grampus"),
    "福冈黄蜂": ("fukuoka", "avispa"),
    "京都": ("kyoto", "sanga"),
    "湘南海洋": ("shonan", "bellmare"),
    "冈山绿雉": ("okayama", "fagiano"),
    "水户蜀葵": ("mito", "hollyhock"),
    "长崎航海": ("nagasaki", "v-varen"),
    "千叶市原": ("jef united", "chiba"),
    "仙台七夕": ("vegalta", "sendai"),
    "大宫松鼠": ("omiya", "ardija"),
    "鸟栖砂岩": ("sagan", "tosu"),
    "札幌冈萨多": ("consadole", "sapporo"),
    "阿德莱德": ("adelaide",),
    "麦克阿瑟": ("macarthur",),
    "珀斯": ("perth",),
    "墨尔本城": ("melbourne city",),
    "墨胜利": ("melbourne victory",),
    "墨尔本胜利": ("melbourne victory",),
    "纽喷气机": ("newcastle jets",),
    "中央海岸": ("central coast", "mariners"),
    "布里斯班": ("brisbane", "roar"),
    "悉尼": ("sydney",),
    "奥克兰": ("auckland",),
    "惠灵顿": ("wellington", "phoenix"),
    "西悉尼": ("western sydney", "wanderers"),
    "温哥华": ("vancouver", "whitecaps"),
    "新英格兰": ("new england", "revolution"),
    "迈阿密": ("inter miami", "miami"),
    "圣路易斯": ("st. louis", "st louis"),
    "洛杉矶FC": ("lafc", "los angeles fc"),
    "洛杉矶银河": ("la galaxy", "galaxy"),
    "哥伦布": ("columbus", "crew"),
    "辛辛那提": ("cincinnati",),
    "西雅图": ("seattle", "sounders"),
    "纽约红牛": ("new york red bulls", "ny red bulls"),
    "纽约城": ("new york city", "nycfc"),
    "奥兰多": ("orlando",),
    "亚特兰大联": ("atlanta united",),
    "休斯敦": ("houston", "dynamo"),
    "全北现代": ("jeonbuk",),
    "蔚山": ("ulsan",),
    "首尔FC": ("fc seoul",),
    "浦项": ("pohang",),
    "仁川联": ("incheon",),
    "大田": ("daejeon",),
    "江原": ("gangwon",),
    "金泉尚武": ("gimcheon",),
    "济州": ("jeju",),
    "维京": (" viking ", "viking fk"),
    "利勒斯特": ("lillestrom", "lillestrøm"),
    "罗森博格": ("rosenborg",),
    "莫尔德": ("molde",),
    "马尔默": ("malmo", "malmö"),
    "哈马比": ("hammarby",),
    "佐加顿斯": ("djurgarden", "djurgården"),
    "索尔纳": (" aik ", "solna"),
    "赫尔辛基": ("hjk", "helsinki"),
    "库奥皮奥": ("kups", "kuopio"),
    "弗拉门戈": ("flamengo",),
    "弗鲁米嫩": ("fluminense",),
    "帕梅拉斯": ("palmeiras",),
    "帕尔梅拉斯": ("palmeiras",),
    "博塔弗戈": ("botafogo",),
    "科林蒂安": ("corinthians",),
    "格雷米奥": ("gremio", "grêmio"),
    "桑托斯": ("santos",),
    "圣保罗": ("sao paulo", "são paulo"),
    "巴西国际": ("internacional",),
    "米竞技": ("atletico mineiro", "atlético-mg", "mineiro"),
    "利雅得新月": ("al-hilal", "al hilal"),
    "利雅得胜利": ("al-nassr", "al nassr"),
    "吉达国民": ("al-ahli", "al ahli"),
    "吉达联合": ("al-ittihad", "al ittihad"),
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
    s = dt_str.strip()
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
        if kw in cn:
            if any(al.lower() in en for al in aliases):
                return True
    return False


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

    # 1. Official China Sporttery API
    try:
        sp_url = (
            "https://webapi.sporttery.cn/gateway/uniform/football/"
            "getMatchCalculatorV1.qry?poolCode=had,hhad&channel=c"
        )
        r = sess.get(sp_url, timeout=8)
        if r.status_code == 200:
            data = r.json()
            for sub in ((data.get("value") or {}).get("matchInfoList") or []):
                for m in (sub.get("subMatchList") or []):
                    code = str(m.get("matchNumStr") or "").strip()
                    if not code:
                        continue
                    lg = str(m.get("leagueAbbName") or m.get("leagueAllName") or "").strip()
                    home_cn = str(m.get("homeTeamAbbName") or m.get("homeTeamAllName") or "").strip()
                    away_cn = str(m.get("awayTeamAbbName") or m.get("awayTeamAllName") or "").strip()
                    m_date = str(m.get("matchDate") or "").strip()
                    m_time = str(m.get("matchTime") or "").strip()
                    ko_cst = f"{m_date} {m_time[:5]}".strip() if (m_date and m_time) else ""
                    had = m.get("had") or {}
                    hhad = m.get("hhad") or {}
                    spf = (
                        [round(float(had["h"]), 2), round(float(had["d"]), 2), round(float(had["a"]), 2)]
                        if (had.get("h") and had.get("d") and had.get("a"))
                        else None
                    )
                    rqspf = (
                        [round(float(hhad["h"]), 2), round(float(hhad["d"]), 2), round(float(hhad["a"]), 2)]
                        if (hhad.get("h") and hhad.get("d") and hhad.get("a"))
                        else None
                    )
                    rq_raw = hhad.get("fixedodds") or m.get("goalLine") or "-1"
                    try:
                        rq_val = int(float(str(rq_raw).replace("+", "")))
                    except ValueError:
                        rq_val = -1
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
        pass

    # 2. Fallback: 500.com JCZQ live trade board
    if not discovered:
        try:
            r2 = sess.get("https://trade.500.com/jczq/", timeout=8)
            if r2.status_code == 200:
                html = r2.content.decode("gb18030", errors="ignore")
                rows = re.findall(r'<tr[^>]*class="[^"]*bet-tb-tr[^"]*"[^>]*>[\s\S]*?</tr>', html)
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
                    try:
                        rq_val = int(float(rq_m.group(1))) if rq_m else -1
                    except ValueError:
                        rq_val = -1

                    sp_pairs = re.findall(r'data-type="nspf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                    nmap = {k: float(v) for k, v in sp_pairs if v and v != "--"}
                    spf = [round(nmap["3"], 2), round(nmap["1"], 2), round(nmap["0"], 2)] if all(k in nmap for k in ("3", "1", "0")) else None

                    rq_pairs = re.findall(r'data-type="spf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                    rmap = {k: float(v) for k, v in rq_pairs if v and v != "--"}
                    rqspf = [round(rmap["3"], 2), round(rmap["1"], 2), round(rmap["0"], 2)] if all(k in rmap for k in ("3", "1", "0")) else None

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
            pass

    # 3. Overseas runner WAF resilience fallback: reuse today's active matches from watch_state.json
    if not discovered and state:
        saved_matches = ((state.get("baseline") or {}).get("matches") or {})
        for code, sm in saved_matches.items():
            lg = sm.get("league", "")
            espn_slug, sw_path = route_league(lg)
            spf = sm.get("jczq_spf")
            rqspf = sm.get("jczq_rqspf")
            if sm.get("rq") is not None:
                rq_val = int(sm["rq"])
            elif spf and rqspf and len(spf) == 3 and len(rqspf) == 3:
                rq_val = 1 if float(rqspf[0]) < float(spf[0]) else -1
            else:
                rq_val = -1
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
                    "rq": rq_val,
                    "jczq_spf": spf,
                    "jczq_rqspf": rqspf,
                    "fundamental_note": "",
                }
            )
        if discovered:
            source_label = "已缓存当期竞彩盘面(海外节点防拦截兜底)"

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
                    "rq": int(ov.get("rq", -1)),
                    "jczq_spf": ov.get("fallback_jczq_spf"),
                    "jczq_rqspf": ov.get("fallback_jczq_rqspf"),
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

    return discovered, source_label


def _fetch_one_sw_match(sess: requests.Session, sw_p: str, href: str) -> Optional[Dict[str, Any]]:
    try:
        raw = sess.get("https://steamwatch.io" + href, timeout=6).text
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
            idx_html = sess.get("https://steamwatch.io" + sw_p, timeout=6).text
            anchors = re.findall(r'<a[^>]*href="(/match/[a-f0-9]{20,40})"[^>]*>([\s\S]*?)</a>', idx_html)
            for href, inner in anchors[:40]:
                if href in seen_hrefs:
                    continue
                label = " ".join(re.sub(r"<[^>]+>", " ", inner).split())
                if " vs " not in label:
                    continue
                lhs, rhs = label.split(" vs ", 1)
                if not any(cn_matches_en(m["home_cn"], lhs) or cn_matches_en(m["away_cn"], rhs) for m in all_matches):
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
        if r.status_code != 200:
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

            ol = c0.get("odds") or []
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
    Fetch a team's last 4 completed matches in this league/competition from ESPN,
    including real possession %, total shots, shots on target, and last round's 11v11 starters!
    Directly prevents 'fake unbeaten bubble' blind spots (like Fri007 Sheffield United <40% poss).
    """
    res: Dict[str, Any] = {
        "venue_wdl": "",
        "recent_scores": [],
        "avg_poss": None,
        "avg_shots": None,
        "avg_shots_against": None,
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
        last4 = completed[-4:]
        poss_list: List[float] = []
        sh_for_list: List[int] = []
        sh_ag_list: List[int] = []

        for idx, (_, eid, c0) in enumerate(last4):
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
                    # Save starters & red-card suspensions from the single most recent completed match
                    if idx == len(last4) - 1:
                        res["last_match_label"] = f"{ha}{my_sc}-{op_sc} {op_nm}"
                        my_roster_names = set()
                        for r_team in (sdata.get("rosters") or []):
                            if str((r_team.get("team") or {}).get("id") or "") == str(team_id):
                                for p in (r_team.get("roster") or []):
                                    pnm = (p.get("athlete") or {}).get("displayName", "")
                                    if pnm:
                                        my_roster_names.add(pnm)
                                    if p.get("starter") and pnm:
                                        res["last_starters"].append(pnm)
                        for ke in (sdata.get("keyEvents") or []):
                            tp_txt = ((ke.get("type") or {}).get("text") or "").lower()
                            if "red card" in tp_txt or "second yellow" in tp_txt:
                                ke_tid = str(((ke.get("team") or {}).get("id") or ""))
                                stxt = (ke.get("shortText") or ke.get("text") or "").strip()
                                clk = ((ke.get("clock") or {}).get("displayValue") or "")
                                if ke_tid == str(team_id) or any(rn in stxt for rn in my_roster_names):
                                    res["last_red_cards"].append(f"{stxt}({clk})")

        if poss_list:
            res["avg_poss"] = round(sum(poss_list) / len(poss_list), 1)
        if sh_for_list:
            res["avg_shots"] = round(sum(sh_for_list) / len(sh_for_list), 1)
        if sh_ag_list:
            res["avg_shots_against"] = round(sum(sh_ag_list) / len(sh_ag_list), 1)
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
    if h_hits and not a_hits:
        return f"🔋 【周中体能剪刀差】：主队[{h_cn}]近5天多踢周中杯赛/欧战（{', '.join(h_hits)}），客队[{a_cn}]周中无赛满休以逸待劳！"
    if a_hits and not h_hits:
        return f"🔋 【周中体能剪刀差】：客队[{a_cn}]近5天多踢周中杯赛/欧战（{', '.join(a_hits)}），主队[{h_cn}]周中无赛满休以逸待劳！"
    if h_hits and a_hits:
        return f"🔋 周中双线消耗：主[{h_cn}]踢了 {', '.join(h_hits)} ｜ 客[{a_cn}]踢了 {', '.join(a_hits)}"
    return ""


def _fetch_deep_team_news_excerpts(
    sess: requests.Session,
    en_home: str,
    en_away: str,
) -> List[Dict[str, str]]:
    """
    Real-time deep web article injury/suspension/lineup paragraph extractor ($0 cost).
    Queries Bing News RSS for cleaned team names, visits top non-spam sports articles,
    and extracts the concrete sentences naming injured/suspended/dropped/returning players!
    """
    excerpts: List[Dict[str, str]] = []
    if not en_home or not en_away:
        return excerpts
    hc = _clean_en_search_name(en_home)
    ac = _clean_en_search_name(en_away)
    queries = [
        f"{hc} {ac} team news injuries lineup",
        f"{hc} OR {ac} injury suspended ruled out squad",
    ]
    ad_noise = (
        "betting sites",
        "free bets",
        "promo code",
        "bonus code",
        "gambleaware",
        "cookie",
        "subscribe",
        "advertisement",
        "@media",
        "display:",
    )
    inj_kws = (
        "injur",
        "suspend",
        "ruled out",
        "leave out",
        "left out",
        "doubt",
        "sidelined",
        "unavailable",
        "miss ",
        "misses ",
        "missing ",
        "return to the starting",
        "returned to",
        "squad",
        "absence",
        "absent",
        "starting xi",
        "fit to ",
        "fitness",
        "knock",
        "hamstring",
        "illness",
        "sent off",
    )
    seen_urls = set()
    for q in queries:
        if len(excerpts) >= 3:
            break
        url = f"https://www.bing.com/news/search?q={urllib.parse.quote(q)}&format=rss"
        try:
            r = sess.get(url, timeout=6)
            if r.status_code != 200:
                continue
            root = ET.fromstring(r.content)
            for item in root.findall(".//item")[:6]:
                title = (item.findtext("title") or "").strip()
                desc = html_lib.unescape(re.sub(r"<[^>]+>", " ", item.findtext("description") or "")).strip()
                link = (item.findtext("link") or "").strip()
                m_u = re.search(r"[?&]url=([^&]+)", link)
                real_u = urllib.parse.unquote(m_u.group(1)) if m_u else link
                if not real_u.startswith("http") or real_u in seen_urls:
                    continue
                if _is_spam_news(f"{title} {real_u}"):
                    continue
                seen_urls.add(real_u)

                body_hits: List[str] = []
                try:
                    ar = sess.get(real_u, timeout=4)
                    if ar.status_code == 200 and len(ar.text) > 800:
                        cleaned_html = re.sub(r"<(?:script|style|noscript)[^>]*>[\s\S]*?</(?:script|style|noscript)>", " ", ar.text, flags=re.I)
                        paras = re.findall(r"<(?:p|li)[^>]*>(.*?)</(?:p|li)>", cleaned_html, flags=re.S | re.I)
                        for raw_p in paras:
                            cp = re.sub(r"\s+", " ", html_lib.unescape(re.sub(r"<[^>]+>", " ", raw_p))).strip()
                            if "{" in cp or "}" in cp:
                                continue
                            low_p = cp.lower()
                            if 45 <= len(cp) <= 460 and not any(ad in low_p for ad in ad_noise):
                                if any(kw in low_p for kw in inj_kws) and (hc.lower() in low_p or ac.lower() in low_p or len(body_hits) < 2):
                                    body_hits.append(cp)
                                    if len(body_hits) >= 2:
                                        break
                except Exception:
                    pass

                if body_hits:
                    excerpts.append({"title": title[:72], "body": " ".join(body_hits)[:440]})
                elif desc and len(desc) > 35 and any(kw in f"{title} {desc}".lower() for kw in inj_kws):
                    excerpts.append({"title": title[:72], "body": desc[:260]})
                if len(excerpts) >= 3:
                    break
        except Exception:
            continue
    return excerpts


def _search_google_news_rss(sess: requests.Session, query: str, lang: str = "en") -> List[str]:
    if lang == "zh":
        url = f"https://www.bing.com/news/search?q={urllib.parse.quote(query)}&mkt=zh-CN&format=rss"
    else:
        url = f"https://news.google.com/rss/search?q={urllib.parse.quote(query)}&hl=en-US&gl=US&ceid=US:en"
    items_out: List[str] = []
    try:
        r = sess.get(url, timeout=6)
        if r.status_code == 200 and r.text.strip():
            root = ET.fromstring(r.content)
            for item in root.findall(".//item"):
                title = (item.findtext("title") or "").strip()
                source = (item.findtext("source") or "").strip()
                pub = (item.findtext("pubDate") or "").strip()
                low = f"{title} {source}".lower()
                if _is_spam_news(low):
                    continue
                if source and title.endswith(f" - {source}"):
                    title = title[: -len(f" - {source}")].strip()
                if title:
                    items_out.append(f"[{source or '体育媒体'}] {title} ({pub[:16]})")
                if len(items_out) >= 3:
                    break
    except Exception:
        pass
    return items_out


def _annotate_en_tags(en_text: str) -> str:
    tags = []
    low = en_text.lower()
    if any(k in low for k in ("leave out", "left out", "excluded", "dropped from squad")):
        tags.append("排除出大名单")
    if any(k in low for k in ("ruled out", "injured", "injury", "sidelined", "absent", "miss", "absences", "out for")):
        tags.append("伤缺/缺阵")
    if any(k in low for k in ("suspend", "ban", "red card", "sent off", "yellow card")):
        tags.append("染红/停赛")
    if any(k in low for k in ("doubt", "late fitness", "knock", "illness")):
        tags.append("出战存疑/生病")
    if any(k in low for k in ("return", "back in", "fit to", "boost")):
        tags.append("主力回归利好")
    return f"【{'/'.join(tags)}】" if tags else ""


def _translate_en_to_zh(en_text: str) -> str:
    """Zero-cost fast EN->ZH football news translator with clean terminology polish & fallback."""
    t = (en_text or "").strip()
    if not t:
        return ""
    # Skip if already predominantly Chinese
    if sum(1 for ch in t if "\u4e00" <= ch <= "\u9fff") >= max(6, len(t) // 5):
        return t
    try:
        u = (
            "https://translate.googleapis.com/translate_a/single?client=gtx&sl=en&tl=zh-CN&dt=t&q="
            + urllib.parse.quote(t[:480])
        )
        r = requests.get(u, headers={"User-Agent": HEADERS["User-Agent"]}, timeout=5)
        if r.status_code == 200:
            arr = r.json()
            if isinstance(arr, list) and arr and isinstance(arr[0], list):
                zh = "".join(seg[0] for seg in arr[0] if isinstance(seg, list) and seg and seg[0]).strip()
                if zh:
                    for old_w, new_w in (
                        ("东道主", "主队"),
                        ("转会报告", "转会传闻"),
                        ("首发十一人", "首发11人"),
                        ("首发十一", "首发11人"),
                        ("伤病问题", "伤病"),
                    ):
                        zh = zh.replace(old_w, new_w)
                    return zh
    except Exception:
        pass
    return f"{_annotate_en_tags(t)}{t}"


def _translate_rss_item_to_zh(item: str) -> str:
    """Translate '[Source] English Headline (Date)' into '[Source] 中文直译标题 (Date)'."""
    m = re.match(r"^(\[[^\]]+\]\s*)(.+?)(\s*\([A-Za-z]{3},\s*\d{1,2}\s+[A-Za-z]{3}\s+\d{4}[^)]*\))?$", item.strip())
    if not m:
        return _translate_en_to_zh(item)
    src_part, title_part, date_part = m.group(1) or "", m.group(2) or "", m.group(3) or ""
    tag_prefix = _annotate_en_tags(title_part)
    zh_title = _translate_en_to_zh(title_part)
    return f"{src_part}{tag_prefix}{zh_title}{date_part}"


def investigate_external_move_reason(
    sess: requests.Session,
    m_cfg: Dict[str, Any],
    cur: Dict[str, Any],
    base: Dict[str, Any],
    prev: Dict[str, Any],
    now_dt: datetime,
) -> Dict[str, Any]:
    """
    Deep Multi-Dimensional Root-Cause Investigator for an external odds adjustment.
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

    p_now = cur["ext_probs_pct"]
    p_prev = prev.get("ext_probs_pct") or p_now
    p_open = [round(x * 100.0, 1) for x in devig_power(cur["ext_open_1x2"])] if cur.get("ext_open_1x2") else (base.get("ext_probs_pct") or p_now)

    dh_step = round(p_now[0] - p_prev[0], 2)
    da_step = round(p_now[2] - p_prev[2], 2)
    dh_open = round(p_now[0] - p_open[0], 2)
    da_open = round(p_now[2] - p_open[2], 2)

    eff_dh = dh_step if (abs(dh_step) >= 0.4 or abs(da_step) >= 0.4) else dh_open
    eff_da = da_step if (abs(dh_step) >= 0.4 or abs(da_step) >= 0.4) else da_open
    if eff_dh <= -0.8 or eff_da >= 0.8:
        backed_cn, backed_en = a_cn, ea_clean
        weakened_cn, weakened_en = h_cn, eh_clean
        move_dir_summary = f"资金流向【客队 {a_cn}】（客胜真率 {eff_da:+.1f}pp / 主胜 {eff_dh:+.1f}pp）"
    elif eff_dh >= 0.8 or eff_da <= -0.8:
        backed_cn, backed_en = h_cn, eh_clean
        weakened_cn, weakened_en = a_cn, ea_clean
        move_dir_summary = f"资金流向【主队 {h_cn}】（主胜真率 {eff_dh:+.1f}pp / 客胜 {eff_da:+.1f}pp）"
    else:
        backed_cn, backed_en = h_cn, eh_clean
        weakened_cn, weakened_en = a_cn, ea_clean
        move_dir_summary = "亚盘/大小球线或水口结构调整"

    # Concurrent HTTP fetches for speed
    with ThreadPoolExecutor(max_workers=7) as ex:
        f_h4 = ex.submit(_fetch_team_recent_4_stats, sess, slug, h_tid)
        f_a4 = ex.submit(_fetch_team_recent_4_stats, sess, slug, a_tid)
        f_cup = ex.submit(_check_midweek_cup_load, sess, h_tid, a_tid, h_cn, a_cn, eh, ea, now_dt)
        f_deep = ex.submit(_fetch_deep_team_news_excerpts, sess, eh, ea)
        f_n_weak = ex.submit(
            _search_google_news_rss,
            sess,
            f'"{weakened_en}" (soccer OR football) (injury OR injured OR "ruled out" OR "leave out" OR doubt OR suspended OR lineup) when:3d',
            "en",
        )
        f_n_back = ex.submit(
            _search_google_news_rss,
            sess,
            f'"{backed_en}" (soccer OR football) ("team news" OR return OR fit OR injury OR suspended OR lineup) when:3d',
            "en",
        )
        f_n_zh = ex.submit(
            _search_google_news_rss,
            sess,
            f"{h_cn} {a_cn} 伤停 OR 缺阵 OR 停赛 OR 首发",
            "zh",
        )
        h4 = f_h4.result()
        a4 = f_a4.result()
        cup_load_line = f_cup.result()
        deep_excerpts = f_deep.result()
        news_weak = f_n_weak.result()
        news_back = f_n_back.result()
        news_zh = f_n_zh.result()

    # Check last-round red card suspensions!
    red_parts = []
    if h4.get("last_red_cards"):
        red_parts.append(f"主[{h_cn}]上轮染红本场停赛预警：{', '.join(h4['last_red_cards'])}")
    if a4.get("last_red_cards"):
        red_parts.append(f"客[{a_cn}]上轮染红本场停赛预警：{', '.join(a4['last_red_cards'])}")
    red_card_line = "🟥 " + " ｜ ".join(red_parts) if red_parts else ""

    # Check today's match ESPN summary (official 11v11 starters + listed injuries)
    lineup_line = ""
    espn_inj_line = ""
    has_official_xi = False
    ko_dt = parse_cst(m_cfg.get("kickoff_cst", ""))
    hrs_to_ko = round((ko_dt - now_dt).total_seconds() / 3600.0, 1) if ko_dt else None

    if slug and eid:
        try:
            sr = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={eid}", timeout=6)
            if sr.status_code == 200:
                sdata = sr.json()
                rosters = sdata.get("rosters") or []
                starter_diffs = []
                for r_t in rosters:
                    tid_cur = str((r_t.get("team") or {}).get("id") or "")
                    t_starters = [
                        (p.get("athlete") or {}).get("displayName", "")
                        for p in (r_t.get("roster") or [])
                        if p.get("starter") and (p.get("athlete") or {}).get("displayName")
                    ]
                    if len(t_starters) >= 11:
                        has_official_xi = True
                        ref_4 = h4 if tid_cur == str(h_tid) else a4
                        t_label = h_cn if tid_cur == str(h_tid) else a_cn
                        prev_xi = set(ref_4.get("last_starters") or [])
                        cur_xi = set(t_starters)
                        if prev_xi:
                            dropped = sorted(prev_xi - cur_xi)
                            added = sorted(cur_xi - prev_xi)
                            starter_diffs.append(
                                f"{t_label}(对比上轮{ref_4.get('last_match_label','')}): "
                                f"少上主力[{', '.join(dropped) or '无变化'}] / 新增首发[{', '.join(added) or '无变化'}]"
                            )
                        else:
                            starter_diffs.append(f"{t_label}官宣11人: {', '.join(t_starters[:11])}")
                if has_official_xi:
                    lineup_line = "🚨 【官宣11v11首发已出 · 本次调盘直接核验】" + " ｜ ".join(starter_diffs)
                else:
                    hrs_txt = f"距开球 {hrs_to_ko} 小时，" if hrs_to_ko is not None else ""
                    lineup_line = f"⏳ {hrs_txt}尚未进入赛前1小时官宣首发窗口（属赛前伤停/体能/盘口修正调盘）"

                inj_blocks = sdata.get("injuries") or []
                inj_parts = []
                for ib in inj_blocks:
                    tnm = (ib.get("team") or {}).get("displayName") or ""
                    injs = ib.get("injuries") or []
                    names = [
                        f"{(x.get('athlete') or {}).get('displayName','')}({x.get('status','')})"
                        for x in injs[:6]
                        if (x.get("athlete") or {}).get("displayName")
                    ]
                    if names:
                        inj_parts.append(f"{tnm}: {', '.join(names)}")
                if inj_parts:
                    espn_inj_line = "🏥 ESPN官方伤停表：" + " ； ".join(inj_parts)
        except Exception:
            pass

    if not lineup_line:
        hrs_txt = f"距开球 {hrs_to_ko} 小时，" if hrs_to_ko is not None else ""
        lineup_line = f"⏳ {hrs_txt}尚未到赛前1小时官宣首发窗口"

    # Dim 1: Fundamental Fair-Value Anchor vs Opener Overpricing Diagnosis
    fair_1x2 = _estimate_fundamental_fair_probs(cur.get("home_record", ""), cur.get("away_record", ""))
    is_fair_reversion = False
    if fair_1x2:
        open_gap_h = round(p_open[0] - fair_1x2[0], 1)
        now_gap_h = round(p_now[0] - fair_1x2[0], 1)
        if abs(open_gap_h) >= 4.5 and abs(now_gap_h) < abs(open_gap_h) - 1.2 and abs(now_gap_h) <= 4.0:
            is_fair_reversion = True
            nature_verdict = (
                f"📌 【初盘偏深/偏浅后的正常价值回归】：赛季基本面公允概率约为 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}% "
                f"（主战绩 {cur.get('home_record','-')} vs 客战绩 {cur.get('away_record','-')}）；初盘主胜({p_open[0]:.1f}%)偏离基本面 {open_gap_h:+.1f}pp，"
                f"当前调至 {p_now[0]:.1f}% 属于回归公允实力位，并非突发崩盘信号！"
            )
        elif abs(now_gap_h) >= 5.5 and abs(now_gap_h) > abs(open_gap_h) + 1.0:
            nature_verdict = (
                f"🚨 【实质击穿赛季基本面公允位】：赛季纯实力公允约为 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}% "
                f"（主 {cur.get('home_record','-')} vs 客 {cur.get('away_record','-')}），当前外盘({p_now[0]:.1f}%)已大幅偏离纯实力 {now_gap_h:+.1f}pp，"
                f"高度指向赛前伤停/体能差或强情报驱动！"
            )
        else:
            nature_verdict = (
                f"📊 【基本面公允区间内调水】：赛季纯实力公允约 胜{fair_1x2[0]}%/平{fair_1x2[1]}%/负{fair_1x2[2]}% "
                f"（主 {cur.get('home_record','-')} vs 客 {cur.get('away_record','-')}），当前外盘真率 胜{p_now[0]:.1f}%/平{p_now[1]:.1f}%/负{p_now[2]:.1f}%。"
            )
    else:
        nature_verdict = (
            f"📊 【杯赛/跨级或季初样本】：当前外盘去水真概率 胜{p_now[0]:.1f}% / 平{p_now[1]:.1f}% / 负{p_now[2]:.1f}% "
            f"（较初盘 主{dh_open:+.1f}pp / 客{da_open:+.1f}pp）。"
        )

    # Symmetric recent-4-match real possession & shots check
    form_parts = []
    if h4.get("avg_poss") is not None or h4.get("recent_scores"):
        h_warn = "⚠️连续低控球被动" if (h4.get("avg_poss") is not None and h4["avg_poss"] < 40.5) else ""
        form_parts.append(
            f"主[{h_cn}]近4场({', '.join(h4['recent_scores'][-3:])}): 均控球 {h4.get('avg_poss','-')}%{h_warn} / 均射门 {h4.get('avg_shots','-')} : {h4.get('avg_shots_against','-')}"
        )
    if a4.get("avg_poss") is not None or a4.get("recent_scores"):
        a_warn = "⚠️连续低控球被动" if (a4.get("avg_poss") is not None and a4["avg_poss"] < 40.5) else ""
        form_parts.append(
            f"客[{a_cn}]近4场({', '.join(a4['recent_scores'][-3:])}): 均控球 {a4.get('avg_poss','-')}%{a_warn} / 均射门 {a4.get('avg_shots','-')} : {a4.get('avg_shots_against','-')}"
        )
    recent_form_line = "🔍 近4轮真实场面验真：" + (" ｜ ".join(form_parts) if form_parts else "暂无同赛事底层控球射门明细")

    # Dim 2: Dual-book sync & O/U co-movement clue
    pin_now = cur.get("pin_now_1x2")
    dk_now = cur.get("dk_now_1x2")
    dual_book_line = f"🏦 外盘源核对：{cur['ext_source']}"
    if pin_now and dk_now:
        dual_book_line = f"🏦 双庄交叉核对：Pinnacle 现 {pin_now} ｜ DraftKings 现 {dk_now}"
    prev_ou = prev.get("ou")
    cur_ou = cur.get("ou")
    if prev_ou and cur_ou and abs(float(cur_ou[0]) - float(prev_ou[0])) >= 0.25:
        ou_dir = "上调(倾向防线/门将缺阵或对攻预期升温)" if float(cur_ou[0]) > float(prev_ou[0]) else "下调(倾向锋线/组织核心缺阵或天气/保守战术)"
        dual_book_line += f" ｜ ⚽ 大小球线同步从 {prev_ou[0]} 球 -> {cur_ou[0]} 球 {ou_dir}"
    elif cur_ou:
        dual_book_line += f" ｜ 大小球线 {cur_ou[0]} 球(大@{cur_ou[1]}/小@{cur_ou[2]})"

    # Dim 4: Merge deep body excerpts + media headlines, translating all English clues into fluent Chinese!
    seen_titles = set()
    raw_tasks: List[Tuple[str, str, str]] = []
    for ex_item in deep_excerpts:
        raw_tasks.append(("deep", ex_item.get("title", ""), ex_item.get("body", "")))
    for bucket, tag in ((news_zh, "中文快讯"), (news_weak, f"受挫方[{weakened_cn}]"), (news_back, f"受捧方[{backed_cn}]")):
        for item in bucket:
            key = item[:42].lower()
            if key not in seen_titles:
                seen_titles.add(key)
                raw_tasks.append(("rss", tag, item))
            if len(raw_tasks) >= 7:
                break
        if len(raw_tasks) >= 7:
            break

    def _render_news_task(tsk: Tuple[str, str, str]) -> Tuple[str, str]:
        kind, lbl, payload = tsk
        if kind == "deep":
            zh_b = _translate_en_to_zh(payload)
            tag_p = _annotate_en_tags(payload)
            return ("deep", f"🔎 外媒正文深挖{tag_p}：{zh_b}")
        if lbl == "中文快讯":
            return ("rss", f"{lbl}: {payload}")
        return ("rss", f"{lbl}: {_translate_rss_item_to_zh(payload)}")

    with ThreadPoolExecutor(max_workers=6) as ex:
        rendered_pairs = list(ex.map(_render_news_task, raw_tasks))

    merged_news: List[str] = [txt for _, txt in rendered_pairs[:6]]
    cn_deep_clues: List[str] = [
        txt.replace("🔎 外媒正文深挖", "") for k, txt in rendered_pairs if k == "deep"
    ]
    cn_rss_clues: List[str] = [txt for k, txt in rendered_pairs if k == "rss"]

    # Sporttery lag / return-rate check
    spf = cur.get("jczq_spf") or []
    rqspf = cur.get("jczq_rqspf") or []
    prev_spf = prev.get("jczq_spf") or []
    ext_now = cur.get("ext_now_1x2") or []
    lag_note = f"竞彩当前0球SP={spf} | 让({m_cfg['rq']:+d})SP={rqspf}"
    if len(spf) == 3 and len(p_now) == 3:
        pw, pd, pl = p_now[0] / 100.0, p_now[1] / 100.0, p_now[2] / 100.0
        ret_h = round(pw * float(spf[0]) * 100.0, 1)
        ret_a = round(pl * float(spf[2]) * 100.0, 1)
        rq_ret_txt = ""
        if len(rqspf) == 3:
            if m_cfg["rq"] == 1:
                rq_ret_txt = f" ｜ (+1)让胜@{rqspf[0]}(主不败真率{pw*100+pd*100:.1f}%/返还{(pw+pd)*float(rqspf[0])*100:.1f}%)"
            elif m_cfg["rq"] == -1:
                rq_ret_txt = f" ｜ (-1)让负@{rqspf[2]}(客不败真率{pl*100+pd*100:.1f}%/返还{(pl+pd)*float(rqspf[2])*100:.1f}%)"
        if len(ext_now) == 3 and dh_step >= 1.2 and (len(prev_spf) == 3 and spf[0] >= prev_spf[0]):
            inv_tag = "🔥倒挂高于外盘！" if spf[0] > ext_now[0] else ""
            lag_note = f"⚡ 体彩0球主胜仍停在 @{spf[0]:.2f} 尚未跟砍（真返还率 {ret_h}% {inv_tag}）{rq_ret_txt}"
        elif len(ext_now) == 3 and da_step >= 1.2 and (len(prev_spf) == 3 and spf[2] >= prev_spf[2]):
            inv_tag = "🔥倒挂高于外盘！" if spf[2] > ext_now[2] else ""
            lag_note = f"⚡ 体彩0球客胜仍停在 @{spf[2]:.2f} 尚未跟砍（真返还率 {ret_a}% {inv_tag}）{rq_ret_txt}"
        else:
            lag_note = f"竞彩0球SP={spf}(主返{ret_h}%/客返{ret_a}%){rq_ret_txt}"

    # Synthesize plain-Chinese root-cause conclusion:
    # 1) Optional GEMINI_API_KEY if configured by user
    # 2) Built-in $0 Deterministic Full-Chinese Multi-Dimensional Causal Synthesizer (zero quota risk, 100% Chinese!)
    gemini_summary = ""
    gemini_key = (os.environ.get("GEMINI_API_KEY") or "").strip()

    if gemini_key:
        ai_prompt = (
            "你是竞彩足球盘口异动中文查因助手。请严格根据下方刚抓取到的【一手伤停正文、官宣首发对比、上轮红牌停赛、周中杯赛体能差、基本面公允位】，"
            "用 2~3 句直白简体中文（180字以内，纯干货不写废话）直接说明：\n"
            "1. 这场外盘赔率调整的具体原因（点名具体伤缺/停赛/排除名单球员、官宣轮换或周中杯赛消耗；若无伤停明确写初盘价值回归或纯资金调水，严禁编造球员）；\n"
            "2. 当前竞彩水位是否有滞后高返还价值。\n\n"
            f"比赛：{code} [{m_cfg['league']}] {h_cn} vs {a_cn} ｜ 外盘：{cur.get('ext_open_1x2')} -> {cur.get('ext_now_1x2')} ({move_dir_summary})\n"
            f"{nature_verdict}\n{cup_load_line}\n{red_card_line}\n{lineup_line}\n{espn_inj_line}\n"
            f"外媒中文伤停深挖：{' || '.join(merged_news) if merged_news else '无突发主力伤停报道'}\n竞彩：{lag_note}"
        )
        for g_model in ("gemini-2.5-flash", "gemini-2.0-flash"):
            try:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{g_model}:generateContent?key={gemini_key}"
                resp = requests.post(url, json={"contents": [{"parts": [{"text": ai_prompt}]}]}, timeout=12)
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
        if has_official_xi:
            reason_bits.append(f"① 官宣首发变动：{lineup_line.replace('🚨 【官宣11v11首发已出 · 本次调盘直接核验】', '')}")
        if cup_load_line:
            reason_bits.append(f"体能与赛程差：{cup_load_line.replace('🔋 ', '')}")
        if red_card_line:
            reason_bits.append(f"红牌停赛：{red_card_line.replace('🟥 ', '')}")
        if espn_inj_line:
            zh_espn_inj = _translate_en_to_zh(espn_inj_line.replace("🏥 ESPN官方伤停表：", ""))
            reason_bits.append(f"官方伤停表：{zh_espn_inj}")
        if cn_deep_clues:
            reason_bits.append(f"赛前伤停/名单实锤{cn_deep_clues[0][:210]}")
        if cn_rss_clues:
            # Also surface top weak-side headline clue if distinct from deep excerpt
            top_weak = next((x for x in cn_rss_clues if f"受挫方[{weakened_cn}]" in x and "【" in x), "")
            if top_weak:
                reason_bits.append(top_weak)
            elif not cn_deep_clues:
                reason_bits.append(f"媒体快讯：{cn_rss_clues[0][:180]}")
        if is_fair_reversion:
            reason_bits.append("盘口性质：初盘偏离赛季基本面较深，本次调水包含向公允实力位正常回归成分")
        if not reason_bits:
            reason_bits.append("已核查赛前官宣窗口、上轮红牌、周中杯赛及近72h外媒正文，均无突发主力伤停报道，属机构基于赛季基本面与市场资金做的纯水口修正")
        gemini_summary = f"{move_dir_summary}。\n• " + "\n• ".join(reason_bits[:4]) + f"\n• 买点参考：{lag_note}"

    return {
        "code": code,
        "match_title": f"{code} [{m_cfg['league']}] {h_cn} vs {a_cn}（开球 {m_cfg.get('kickoff_cst','')}）",
        "move_dir_summary": move_dir_summary,
        "odds_path_line": (
            f"外盘({cur['ext_source']}): 初盘 {cur.get('ext_open_1x2')} → 上次 {prev.get('ext_now_1x2')} → "
            f"当前 {cur.get('ext_now_1x2')}（本次主{dh_step:+.1f}pp/客{da_step:+.1f}pp ｜ 较初盘主{dh_open:+.1f}pp/客{da_open:+.1f}pp）"
        ),
        "nature_verdict": nature_verdict,
        "cup_load_line": cup_load_line,
        "red_card_line": red_card_line,
        "recent_form_line": recent_form_line,
        "dual_book_line": dual_book_line,
        "lineup_line": lineup_line,
        "espn_inj_line": espn_inj_line,
        "news_items": merged_news,
        "lag_note": lag_note,
        "gemini_summary": gemini_summary,
    }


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

    p_now = cur["ext_probs_pct"]
    p_prev = prev.get("ext_probs_pct") or p_now
    p_base = base.get("ext_probs_pct") or p_prev

    dh_step = round(p_now[0] - p_prev[0], 2)
    da_step = round(p_now[2] - p_prev[2], 2)
    max_step_pp = max(abs(dh_step), abs(da_step))

    dh_base = round(p_now[0] - p_base[0], 2)
    da_base = round(p_now[2] - p_base[2], 2)
    max_base_pp = max(abs(dh_base), abs(da_base))

    step_th = float(th.get("ext_prob_step_pp", 1.5))
    cum_th = float(th.get("ext_prob_cum_from_baseline_pp", 2.0))
    min_step_with_cum = float(th.get("ext_prob_min_step_with_cum_pp", 1.2))

    # 1. Direct single-step external probability jump >= 1.5pp, OR cumulative >= 2.0pp with >= 1.2pp fresh step
    if max_step_pp >= step_th or (max_base_pp >= cum_th and max_step_pp >= min_step_with_cum):
        return f"外盘1X2调盘 {prev['ext_now_1x2']} -> {cur['ext_now_1x2']} (主{dh_step:+.1f}pp/客{da_step:+.1f}pp)"

    # 2. Decimal price move >= 0.07 on a <2.65 favorite/co-favorite side with >= 1.2pp probability shift
    e_now = cur["ext_now_1x2"]
    e_prev = prev["ext_now_1x2"]
    for idx, side_lbl in ((0, "主胜"), (2, "客胜")):
        if min(e_now[idx], e_prev[idx]) <= 2.65 and abs(e_now[idx] - e_prev[idx]) >= 0.07 and max_step_pp >= 1.2:
            return f"外盘{side_lbl}赔率调整 {e_prev[idx]:.2f} -> {e_now[idx]:.2f} (真率变化 {p_now[idx]-p_prev[idx]:+.1f}pp)"

    # 3. External Asian Handicap line shift >= 0.25 goals
    if cur.get("ah") and prev.get("ah"):
        if abs(float(cur["ah"][0]) - float(prev["ah"][0])) >= 0.25:
            return f"外盘亚盘让球线变盘 {prev['ah'][0]:+g} -> {cur['ah'][0]:+g}"

    # 4. External Over/Under total goals line shift (>= 0.50 goal jump OR >= 0.25 goal coupled with >= 0.8pp 1X2 move)
    if cur.get("ou") and prev.get("ou"):
        ou_diff = abs(float(cur["ou"][0]) - float(prev["ou"][0]))
        if ou_diff >= 0.50 or (ou_diff >= 0.25 and max_step_pp >= 0.8):
            return f"外盘大小球线变盘 {prev['ou'][0]:g}球 -> {cur['ou'][0]:g}球"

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
    hdr_title = (
        f"🧪 云端外盘查因哨兵自检（当前在售 {len(all_matches)} 场 · 模拟展示查因报告格式）"
        if is_test_mode
        else f"📡 外盘显著调整提醒（共 {len(investigations)} 场异动 · 已自动联网排查变盘原因）"
    )

    lines = [
        f"【{hdr_title}】",
        f"检测时间：{now_str} ｜ 盘口源：{jczq_src} + Pinnacle/DraftKings",
        f"异动场次：{', '.join(moved_codes) if moved_codes else '无'}（规则：外盘无调整绝不发信打扰）",
        "",
    ]

    inv_cards_html = []
    for inv in investigations:
        code = inv["code"]
        trig = trigger_map.get(code, "外盘显著调整")
        lines.append(f"==================================================")
        lines.append(f"🚨 {inv['match_title']}")
        lines.append(f"▶ 触发信号：{trig} ｜ {inv['move_dir_summary']}")
        lines.append(f"▶ {inv['odds_path_line']}")
        if inv.get("gemini_summary"):
            lines.append(f"▶ 🧠 赔率变化核心原因：{inv['gemini_summary']}")
        lines.append(f"  1) {inv['nature_verdict']}")
        if inv.get("cup_load_line"):
            lines.append(f"  2) {inv['cup_load_line']}")
        if inv.get("red_card_line"):
            lines.append(f"  3) {inv['red_card_line']}")
        lines.append(f"  4) {inv['recent_form_line']}")
        lines.append(f"  5) {inv['dual_book_line']}")
        lines.append(f"  6) {inv['lineup_line']}")
        if inv.get("espn_inj_line"):
            lines.append(f"     {inv['espn_inj_line']}")
        if inv["news_items"]:
            lines.append("  7) 📰 近72h一手体育媒体正文伤停/发布会深挖：")
            for ni in inv["news_items"]:
                lines.append(f"     • {ni}")
        else:
            lines.append("  7) 📰 近72h媒体排查：未检出突发主力伤停报道，倾向于机构盘口公允修正或资金调水")
        lines.append(f"  8) 🎯 {inv['lag_note']}")
        lines.append("")

        news_li = (
            "".join(f"<li style='margin-bottom:4px;'>{html_lib.escape(ni)}</li>" for ni in inv["news_items"])
            if inv["news_items"]
            else "<li>未检出近72h突发主力伤停快讯，倾向于机构盘口公允回归或资金面调水（非公开伤病导致）。</li>"
        )
        gem_box = (
            f"<div style='background:#faf5ff;border-left:4px solid #8b5cf6;padding:10px 12px;margin:8px 0;font-size:13.5px;color:#3b0764;line-height:1.6;'>"
            f"<b>🧠 赔率变化核心原因（中文直译归因）：</b><br>{html_lib.escape(inv['gemini_summary']).replace(chr(10), '<br>')}</div>"
            if inv.get("gemini_summary")
            else ""
        )
        cup_html = (
            f"<div style='margin-top:4px;color:#b45309;font-weight:600;'>{html_lib.escape(inv['cup_load_line'])}</div>"
            if inv.get("cup_load_line")
            else ""
        )
        red_html = (
            f"<div style='margin-top:4px;color:#dc2626;font-weight:600;'>{html_lib.escape(inv['red_card_line'])}</div>"
            if inv.get("red_card_line")
            else ""
        )
        inj_html = f"<div style='margin-top:4px;color:#991b1b;'>{html_lib.escape(inv['espn_inj_line'])}</div>" if inv.get("espn_inj_line") else ""

        inv_cards_html.append(
            f"""
            <div style="background:#ffffff;border:2px solid #2563eb;border-radius:10px;padding:14px 16px;margin:14px 0;box-shadow:0 1px 3px rgba(0,0,0,0.06);">
              <div style="font-size:15.5px;font-weight:700;color:#1e3a8a;">🚨 {html_lib.escape(inv['match_title'])}</div>
              <div style="font-size:13px;color:#b91c1c;font-weight:600;margin-top:4px;">触发异动：{html_lib.escape(trig)} ｜ {html_lib.escape(inv['move_dir_summary'])}</div>
              <div style="font-size:12.5px;color:#374151;background:#f3f4f6;padding:6px 10px;border-radius:6px;margin-top:6px;">{html_lib.escape(inv['odds_path_line'])}</div>
              {gem_box}
              <div style="font-size:13px;line-height:1.6;margin-top:8px;color:#111827;">
                <div>{html_lib.escape(inv['nature_verdict'])}</div>
                {cup_html}
                {red_html}
                <div style="margin-top:4px;">{html_lib.escape(inv['recent_form_line'])}</div>
                <div style="margin-top:4px;">{html_lib.escape(inv['dual_book_line'])}</div>
                <div style="margin-top:4px;">{html_lib.escape(inv['lineup_line'])}</div>
                {inj_html}
                <div style="margin-top:6px;"><b>📰 近72h一手体育媒体正文伤停深挖（已过滤垃圾预测站）：</b>
                  <ul style="margin:4px 0 6px 18px;color:#1f2937;">{news_li}</ul>
                </div>
                <div style="background:#ecfdf5;border:1px solid #6ee7b7;border-radius:6px;padding:6px 10px;color:#065f46;font-weight:600;">
                  🎯 {html_lib.escape(inv['lag_note'])}
                </div>
              </div>
            </div>
            """
        )

    lines.append(f"📊 当期在售全盘 {len(all_matches)} 场外盘与竞彩实时总览：")
    html_rows = []
    moved_set = set(moved_codes)
    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        p_now = cur["ext_probs_pct"]
        p_b0 = b0.get("ext_probs_pct") or p_now
        dh = round(p_now[0] - p_b0[0], 1)
        da = round(p_now[2] - p_b0[2], 1)
        flag = "🚨异动 " if code in moved_set else ""
        lines.append(
            f"  [{flag}{code}] {m_cfg['league']} {m_cfg['home_cn']}vs{m_cfg['away_cn']} | "
            f"外盘({cur['ext_source']}): 基线{b0.get('ext_now_1x2')}->现{cur.get('ext_now_1x2')} (主{dh:+.1f}pp/客{da:+.1f}pp) | "
            f"竞彩0球:{cur.get('jczq_spf')} | 让({m_cfg['rq']:+d}):{cur.get('jczq_rqspf')}"
        )
        bg = "background:#fef2f2;" if code in moved_set else ""
        html_rows.append(
            f"""
            <tr style="{bg}">
              <td style="padding:7px;border:1px solid #e5e7eb;"><b>{flag}{code}</b><br>{html_lib.escape(m_cfg['league'])}<br>{html_lib.escape(m_cfg['home_cn'])} vs {html_lib.escape(m_cfg['away_cn'])}</td>
              <td style="padding:7px;border:1px solid #e5e7eb;">{html_lib.escape(cur['ext_source'])}<br>初: {cur.get('ext_open_1x2')}<br>基线: {b0.get('ext_now_1x2')}<br><b>现: {cur.get('ext_now_1x2')}</b></td>
              <td style="padding:7px;border:1px solid #e5e7eb;">胜 {p_now[0]:.1f}% ({dh:+.1f}pp)<br>平 {p_now[1]:.1f}%<br>负 {p_now[2]:.1f}% ({da:+.1f}pp)</td>
              <td style="padding:7px;border:1px solid #e5e7eb;">0球: <b>{cur.get('jczq_spf')}</b><br>让({m_cfg['rq']:+d}): <b>{cur.get('jczq_rqspf')}</b></td>
            </tr>
            """
        )

    ask_cmd = f"刚收到云端外盘异动查因邮件（异动场次：{', '.join(moved_codes)}），结合查到的原因帮我拍板这场能不能买！"
    html_body = f"""
    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;max-width:740px;margin:0 auto;color:#111827;line-height:1.5;">
      <h2 style="margin-bottom:4px;color:#1d4ed8;">{html_lib.escape(hdr_title)}</h2>
      <p style="margin:2px 0;color:#4b5563;font-size:12.5px;">检测时间：{now_str} ｜ 数据源：{html_lib.escape(jczq_src)} + Pinnacle/DraftKings（静默规则：无外盘调整绝不发邮件）</p>
      <div style="background:#fff7ed;border:1px dashed #f97316;border-radius:8px;padding:10px 14px;margin:10px 0;font-size:13px;color:#9a3412;">
        <b>📋 需要终审买点时，复制下面这句发给 AI：</b><br>
        <code style="display:block;margin-top:4px;background:#ffedd5;padding:6px 8px;border-radius:4px;color:#7c2d12;">{html_lib.escape(ask_cmd)}</code>
      </div>
      {''.join(inv_cards_html)}
      <h3 style="font-size:14px;margin:18px 0 6px;">📊 当期在售全盘 {len(all_matches)} 场实时外盘与竞彩SP对照表</h3>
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
    if not all_matches:
        print(f"[{now_str}] No active JCZQ matches on sale. Exiting silently.")
        return 0

    sw_paths = [m.get("steamwatch_path", "") for m in all_matches if m.get("steamwatch_path")]
    espn_slugs = [m.get("espn_slug", "") for m in all_matches if m.get("espn_slug")]
    date_tokens = [
        (now_dt - timedelta(days=1)).strftime("%Y%m%d"),
        now_dt.strftime("%Y%m%d"),
        (now_dt + timedelta(days=1)).strftime("%Y%m%d"),
        (now_dt + timedelta(days=2)).strftime("%Y%m%d"),
    ]

    with ThreadPoolExecutor(max_workers=2) as ex:
        f_sw = ex.submit(fetch_steamwatch_league_quotes, sess, sw_paths, all_matches)
        f_es = ex.submit(fetch_espn_quotes, sess, espn_slugs, date_tokens)
        sw_quotes = f_sw.result()
        espn_quotes = f_es.result()

    baseline_matches: Dict[str, Dict[str, Any]] = dict((state.get("baseline") or {}).get("matches") or {})
    last_alerted: Dict[str, Dict[str, Any]] = dict(state.get("last_alerted_matches") or {})

    # Prune stale matches no longer on the active board to keep watch_state.json compact
    active_codes = {m["jczq_num"] for m in all_matches}
    state_dirty = False
    for old_k in list(baseline_matches.keys()):
        if old_k not in active_codes:
            del baseline_matches[old_k]
            last_alerted.pop(old_k, None)
            state_dirty = True

    snapshots: Dict[str, Dict[str, Any]] = {}
    newly_seeded_codes: List[str] = []

    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        b0 = baseline_matches.get(code) or {}
        spf = m_cfg.get("jczq_spf") or b0.get("jczq_spf")
        rqspf = m_cfg.get("jczq_rqspf") or b0.get("jczq_rqspf")

        pin_q = next((q for q in sw_quotes if match_quote_to_fixture(m_cfg, q)), None)
        dk_q = next((q for q in espn_quotes if match_quote_to_fixture(m_cfg, q)), None)

        chosen = pin_q if (pin_q and pin_q.get("now_1x2")) else dk_q
        if chosen and chosen.get("now_1x2"):
            is_live_ext = True
            ext_src = "Pinnacle+DK" if (pin_q and pin_q.get("now_1x2") and dk_q and dk_q.get("now_1x2")) else chosen["source"]
            ext_open = chosen.get("open_1x2") or (dk_q or {}).get("open_1x2") or b0.get("ext_open_1x2") or chosen["now_1x2"]
            ext_now = chosen["now_1x2"]
            probs = [round(p * 100.0, 2) for p in devig_power(ext_now)]
            ah = (pin_q or {}).get("ah") or (dk_q or {}).get("ah") or b0.get("ah")
            ou = (pin_q or {}).get("ou") or (dk_q or {}).get("ou") or b0.get("ou")
        else:
            is_live_ext = False
            ext_src = b0.get("ext_source") or ("竞彩反推基线" if spf else "未匹配外盘")
            ext_open = b0.get("ext_open_1x2") or spf
            ext_now = b0.get("ext_now_1x2") or spf
            probs = b0.get("ext_probs_pct") or ([round(p * 100.0, 2) for p in devig_power(spf)] if spf else [45.0, 27.0, 28.0])
            ah = b0.get("ah")
            ou = b0.get("ou")

        snap = {
            "home_cn": m_cfg["home_cn"],
            "away_cn": m_cfg["away_cn"],
            "league": m_cfg["league"],
            "kickoff_cst": m_cfg.get("kickoff_cst", ""),
            "is_live_ext": is_live_ext,
            "ext_source": ext_src,
            "ext_open_1x2": ext_open,
            "ext_now_1x2": ext_now,
            "pin_now_1x2": (pin_q or {}).get("now_1x2"),
            "dk_now_1x2": (dk_q or {}).get("now_1x2"),
            "ext_probs_pct": probs,
            "ah": ah,
            "ou": ou,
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
        if code not in baseline_matches or (is_live_ext and not baseline_matches[code].get("is_live_ext")):
            baseline_matches[code] = snap
            last_alerted[code] = snap
            newly_seeded_codes.append(code)
            state_dirty = True

    th = cfg.get("alert_thresholds") or {
        "ext_prob_step_pp": 1.5,
        "ext_prob_cum_from_baseline_pp": 2.0,
        "ext_prob_min_step_with_cum_pp": 1.2,
    }

    adjusted_matches: List[Dict[str, Any]] = []
    trigger_map: Dict[str, str] = {}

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
        prev = last_alerted.get(code) or baseline_matches.get(code) or {}
        base = baseline_matches.get(code) or prev
        trig = detect_external_adjustment(cur, prev, base, th)
        if trig:
            adjusted_matches.append(m_cfg)
            trigger_map[code] = trig

    # Strictly enforce: NO external adjustment => NO email in auto mode!
    should_send = False
    is_test_mode = args.mode == "test"

    if is_test_mode:
        should_send = True
        if not adjusted_matches:
            # For manual test/dry-run inspection only: pick the match with largest opener->now drift to demo cause lookup
            best_demo = max(
                all_matches,
                key=lambda m: abs(
                    snapshots[m["jczq_num"]]["ext_probs_pct"][0]
                    - (
                        devig_power(snapshots[m["jczq_num"]]["ext_open_1x2"])[0] * 100.0
                        if snapshots[m["jczq_num"]].get("ext_open_1x2")
                        else snapshots[m["jczq_num"]]["ext_probs_pct"][0]
                    )
                ),
            )
            adjusted_matches = [best_demo]
            trigger_map[best_demo["jczq_num"]] = "手动自检演示（初盘→当前外盘偏差最大场次查因样例）"
    elif adjusted_matches:
        should_send = True

    if not should_send:
        print(
            f"[{now_str}] Silent check OK: {len(all_matches)} active JCZQ matches monitored "
            f"(newly seeded baseline: {len(newly_seeded_codes)}). Zero external odds adjustments -> NO email sent."
        )
        if state_dirty and not args.dry_run:
            state["watch_date"] = now_dt.strftime("%Y-%m-%d")
            state["baseline"] = {"ts_cst": now_str, "matches": baseline_matches}
            state["last_alerted_matches"] = last_alerted
            state["last_silent_seed_cst"] = now_str
            STATE_PATH.parent.mkdir(parents=True, exist_ok=True)
            STATE_PATH.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
            print(f"[STATE SAVED] Initialized/updated baseline for {len(newly_seeded_codes)} matches.")
        return 0

    # External odds adjusted! Automatically investigate root causes for every adjusted match before emailing!
    investigations: List[Dict[str, Any]] = []
    for m_cfg in adjusted_matches:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        base = baseline_matches.get(code) or cur
        prev = last_alerted.get(code) or base
        inv = investigate_external_move_reason(sess, m_cfg, cur, base, prev, now_dt)
        investigations.append(inv)
        if not is_test_mode:
            last_alerted[code] = cur

    moved_brief = " / ".join(f"{m['jczq_num']}{m['home_cn']}vs{m['away_cn']}" for m in adjusted_matches[:3])
    if len(adjusted_matches) > 3:
        moved_brief += f" 等{len(adjusted_matches)}场"

    subject = (
        f"🧪 [自检样例] 竞足外盘异动自动查因报告 ({moved_brief})"
        if is_test_mode
        else f"📡 [外盘异动+原因排查] {moved_brief} 外盘调整归因报告"
    )

    text_body, html_body = build_adjustment_email(
        now_str=now_str,
        jczq_src=jczq_src,
        all_matches=all_matches,
        snapshots=snapshots,
        baseline_matches=baseline_matches,
        investigations=investigations,
        trigger_map=trigger_map,
        is_test_mode=is_test_mode,
    )

    print(text_body)

    if not args.dry_run:
        send_qq_email(subject=subject, text_body=text_body, html_body=html_body)
        print(f"\n[EMAIL SENT] Subject: {subject}")
        if not is_test_mode:
            today_d = now_dt.strftime("%Y-%m-%d")
            prev_ts = (state.get("baseline") or {}).get("ts_cst") if state.get("watch_date") == today_d else None
            state["watch_date"] = today_d
            state["baseline"] = {"ts_cst": prev_ts or now_str, "matches": baseline_matches}
            state["last_alerted_matches"] = last_alerted
            state["last_alert_sent_cst"] = now_str
            STATE_PATH.parent.mkdir(parents=True, exist_ok=True)
            STATE_PATH.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
