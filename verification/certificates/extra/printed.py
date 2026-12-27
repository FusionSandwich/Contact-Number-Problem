"""Exact checks of numbers printed in the analytical proof (Theorem 1.1).

    python -IB printed.py [--all]

Each entry evaluates one inequality as it is printed, with the outward rounded intervals of intervals.py.
No floats enter a comparison. The entries were written from the text and do not call complete.py or geometry.py,
which test most of the same steps in their own way. WHERE gives the place in the LaTeX source, as file and line.
The script checks arithmetic only. It does not check that the printed inequalities imply the theorem.
Without --all only the thin margins are listed, those below 10^-3 absolutely or relative to the larger side.
"""
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'evidence'))
from intervals import Box, box, rat, root, at, sn, cs, pi, T, B

# ---------------------------------------------------------------- arithmetic


def q(x):
    if isinstance(x, Box):
        return x
    a = F(str(x))
    return rat(a.numerator, a.denominator)


def _sinpt(n):
    return sn(Box(n)) if n >= 0 else -sn(Box(-n))


def sin(x):
    """Sine for any modest argument, by period and reflection."""
    k = (x.l + x.h + T.l) // (2 * T.l)
    y = x - k * T
    half = pi / 2
    if y.l > half.h:
        y = pi - y
    elif y.h < -half.h:
        y = -pi - y
    if y.h > half.l and y.l < half.h:          # straddles a maximum
        return Box(min(_sinpt(y.l).l, _sinpt((pi - Box(y.h)).l).l), B)
    if y.l < -half.l and y.h > -half.h:
        return -sin(-x)
    return Box(_sinpt(y.l).l, _sinpt(y.h).h)


def cos(x):
    return sin(pi / 2 - x)


def tan(x):
    return sin(x) / cos(x)


def atan(x):
    lo = at(Box(x.l)).l if x.l >= 0 else -at(Box(-x.l)).h
    hi = at(Box(x.h)).h if x.h >= 0 else -at(Box(-x.h)).l
    return Box(lo, hi)


def asin(x):
    return atan(x / root(1 - x * x))


def acos(x):
    return pi / 2 - asin(x)


def mn(a, b):
    return Box(min(a.l, b.l), min(a.h, b.h))


def mx(a, b):
    return Box(max(a.l, b.l), max(a.h, b.h))


def pos(a):
    return mx(box(0), a)


WHERE = {
    'poleproof.tex:34': 'poleproof.tex:56',
    'poleproof.tex:35': 'poleproof.tex:57',
    'poleproof.tex:36': 'poleproof.tex:58',
    'poleproof.tex:37': 'poleproof.tex:59',
    'poleproof.tex:38': 'poleproof.tex:60',
    'poleproof.tex:44': 'poleproof.tex:66',
    'poleproof.tex:45': 'poleproof.tex:67',
    'poleproof.tex:47': 'poleproof.tex:69',
    'poleproof.tex:146': 'poleproof.tex:154',
    'poleproof.tex:147': 'poleproof.tex:155',
    'poleproof.tex:149': 'poleproof.tex:157',
    'poleproof.tex:161': 'poleproof.tex:169',
    'poleproof.tex:204': 'poleproof.tex:210',
    'poleproof.tex:211': 'poleproof.tex:215',
    'poleproof.tex:212': 'poleproof.tex:216',
    'poleproof.tex:224': 'poleproof.tex:228',
    'poleproof.tex:226': 'poleproof.tex:230',
    'poleproof.tex:231': 'poleproof.tex:233',
    'poleproof.tex:237': 'poleproof.tex:239',
    'poleproof.tex:240': 'poleproof.tex:242',
    'poleproof.tex:255': 'poleproof.tex:256',
    'poleproof.tex:245': 'poleproof.tex:248',
    'poleproof.tex:252': 'poleproof.tex:253',
    'poleproof.tex:254': 'poleproof.tex:255',
    'poleproof.tex:287': 'poleproof.tex:285',
    'poleproof.tex:289': 'poleproof.tex:288',
    'poleproof.tex:296': 'poleproof.tex:294',
    'poleproof.tex:297': 'poleproof.tex:296',
    'poleproof.tex:299': 'poleproof.tex:296',
    'poleproof.tex:300': 'poleproof.tex:138',
    'poleproof.tex:302': 'poleproof.tex:300',
    'poleproof.tex:304': 'poleproof.tex:288',
    'poleproof.tex:319': 'poleproof.tex:317',
    'poleproof.tex:322': 'poleproof.tex:320',
    'poleproof.tex:335': 'poleproof.tex:332',
    'poleproof.tex:336': 'poleproof.tex:333',
    'poleproof.tex:337': 'poleproof.tex:334',
    'poleproof.tex:338': 'poleproof.tex:336',
    'poleproof.tex:341': 'poleproof.tex:339',
    'poleproof.tex:351': 'poleproof.tex:349',
    'poleproof.tex:357': 'poleproof.tex:355',
    'poleproof.tex:360': 'poleproof.tex:355',
    'poleproof.tex:378': 'poleproof.tex:377',
    'poleproof.tex:379': 'poleproof.tex:384',
    'poleproof.tex:384': 'poleproof.tex:384',
    'poleproof.tex:403': 'poleproof.tex:401',
    'poleproof.tex:409': 'poleproof.tex:410',
    'poleproof.tex:415': 'poleproof.tex:413',
    'poleproof.tex:416': 'poleproof.tex:414',
    'poleproof.tex:417': 'poleproof.tex:415',
    'poleproof.tex:421': 'poleproof.tex:421',
    'poleproof.tex:422': 'poleproof.tex:420',
    'poleproof.tex:426': 'poleproof.tex:421',
    'poleproof.tex:430': 'poleproof.tex:211',
    'poleproof.tex:438': 'poleproof.tex:436',
    'extraA.tex:16': 'handproof.tex:156',
    'extraA.tex:17': 'handproof.tex:157',
    'extraA.tex:55': 'handproof.tex:195',
    'extraA.tex:56': 'handproof.tex:196',
    'extraA.tex:57': 'handproof.tex:197',
    'extraA.tex:67': 'handproof.tex:55',
    'extraA.tex:84': 'handproof.tex:223',
    'extraA.tex:87': 'handproof.tex:226',
    'extraA.tex:90': 'handproof.tex:229',
    'extraA.tex:93': 'handproof.tex:219',
    'extraA.tex:111': 'handproof.tex:125',
    'extraA.tex:118': 'handproof.tex:258',
    'extraA.tex:125': 'handproof.tex:265',
    'pole.tex:108': 'handproof.tex:80',
    'initial.tex:55': 'handproof.tex:374',
    'pole.tex:109': 'handproof.tex:81',
    'pole.tex:118': 'handproof.tex:90',
    'pole.tex:122': 'handproof.tex:94',
    'pole.tex:133': 'handproof.tex:109',
    'pole.tex:135': 'handproof.tex:109',
    'pole.tex:140': 'handproof.tex:125',
    'pole.tex:116': 'handproof.tex:88',
    'pole.tex:151': 'handproof.tex:135',
    'pole.tex:161': 'handproof.tex:139',
    'extraA.tex:131': 'handproof.tex:312',
    'extraA.tex:134': 'handproof.tex:315',
    'extraA.tex:136': 'handproof.tex:317',
    'extraA.tex:144': 'handproof.tex:325',
    'extraA.tex:157': 'handproof.tex:409',
    'extraA.tex:179': 'handproof.tex:431',
    'extraA.tex:161': 'handproof.tex:413',
    'extraA.tex:163': 'handproof.tex:415',
    'extraA.tex:177': 'handproof.tex:429',
    'initial.tex:35': 'handproof.tex:354',
    'extraA.tex:182': 'handproof.tex:358',
    'extraA.tex:202': 'handproof.tex:454',
    'extraA.tex:199': 'handproof.tex:451',
    'initial.tex:53': 'handproof.tex:372',
    'extraA.tex:189': 'handproof.tex:441',
    'initial.tex:57': 'handproof.tex:376',
    'motion.tex:133': 'handproof.tex:620',
    'extraA.tex:210': 'handproof.tex:462',
    'extraA.tex:208': 'handproof.tex:460',
    'initial.tex:76': 'handproof.tex:395',
    'initial.tex:78': 'handproof.tex:397',
    'initial.tex:80': 'handproof.tex:399',
    'winding.tex:71': 'handproof.tex:702',
    'initial.tex:85': 'handproof.tex:404',
    'initial.tex:86': 'handproof.tex:404',
    'profiles.tex:2': 'transfer.tex:16',
    'moments.tex:56': 'transfer.tex:16',
    'profiles.tex:21': 'transfer.tex:43',
    'profiles.tex:30': 'profiles.tex:32',
    'motion.tex:20': 'handproof.tex:483',
    'motion.tex:7': 'handproof.tex:470',
    'motion.tex:24': 'handproof.tex:487',
    'motion.tex:36': 'handproof.tex:499',
    'motion.tex:31': 'handproof.tex:499',
    'extraA.tex:238': 'handproof.tex:354',
    'motion.tex:121': 'handproof.tex:608',
    'motion.tex:60': 'handproof.tex:519',
    'motion.tex:62': 'handproof.tex:521',
    'motion.tex:64': 'handproof.tex:523',
    'motion.tex:78': 'handproof.tex:565',
    'motion.tex:98': 'handproof.tex:585',
    'motion.tex:99': 'handproof.tex:586',
    'motion.tex:110': 'handproof.tex:597',
    'extraA.tex:246': 'handproof.tex:635',
    'extraA.tex:247': 'handproof.tex:636',
    'extraA.tex:248': 'handproof.tex:637',
    'extraA.tex:249': 'handproof.tex:638',
    'extraA.tex:250': 'handproof.tex:639',
    'extraA.tex:251': 'handproof.tex:640',
    'extraA.tex:218': 'handproof.tex:531',
    'extraA.tex:219': 'handproof.tex:532',
    'extraA.tex:220': 'handproof.tex:533',
    'extraA.tex:221': 'handproof.tex:534',
    'extraA.tex:222': 'handproof.tex:535',
    'extraA.tex:223': 'handproof.tex:536',
    'extraA.tex:224': 'handproof.tex:537',
    'extraA.tex:232': 'handproof.tex:545',
    'extraA.tex:233': 'handproof.tex:546',
    'extraA.tex:234': 'handproof.tex:547',
    'extraA.tex:235': 'handproof.tex:548',
    'motion.tex:139': 'handproof.tex:628',
    'extraA.tex:260': 'handproof.tex:719',
    'extraA.tex:261': 'handproof.tex:720',
    'extraA.tex:262': 'handproof.tex:721',
    'extraA.tex:263': 'handproof.tex:722',
    'extraA.tex:264': 'handproof.tex:723',
    'extraA.tex:265': 'handproof.tex:724',
    'moments.tex:42': 'handproof.tex:767',
    'motion.tex:129': 'handproof.tex:616',
    'winding.tex:11': 'handproof.tex:649',
    'winding.tex:12': 'handproof.tex:650',
    'winding.tex:16': 'handproof.tex:654',
    'winding.tex:20': 'handproof.tex:658',
    'winding.tex:22': 'handproof.tex:660',
    'winding.tex:25': 'handproof.tex:663',
    'winding.tex:27': 'handproof.tex:665',
    'winding.tex:31': 'handproof.tex:669',
    'winding.tex:33': 'handproof.tex:671',
    'winding.tex:50': 'handproof.tex:688',
    'winding.tex:51': 'handproof.tex:689',
    'winding.tex:53': 'handproof.tex:691',
    'motion.tex:136': 'handproof.tex:625',
    'motion.tex:137': 'handproof.tex:626',
    'winding.tex:67': 'handproof.tex:698',
    'winding.tex:78': 'handproof.tex:709',
    'moments.tex:35': 'handproof.tex:760',
    'transfer.tex:19': 'transfer.tex:13',
    'transfer.tex:21': 'transfer.tex:34',
    'transfer.tex:23': 'handproof.tex:782',
    'transfer.tex:55': 'handproof.tex:835',
    'transfer.tex:36': 'handproof.tex:789',
    'extraA.tex:294': 'handproof.tex:789',
    'transfer.tex:43': 'handproof.tex:802',
    'cutoffs.tex:12': 'cutoffs.tex:29',
    'cutoffs.tex:43': 'cutoffs.tex:62',
    'cutoffs.tex:13': 'cutoffs.tex:30',
    'cutoffs.tex:44': 'cutoffs.tex:63',
    'cutoffs.tex:14': 'cutoffs.tex:31',
    'cutoffs.tex:45': 'cutoffs.tex:64',
    'cutoffs.tex:15': 'cutoffs.tex:32',
    'cutoffs.tex:46': 'cutoffs.tex:65',
    'cutoffs.tex:16': 'cutoffs.tex:33',
    'cutoffs.tex:47': 'cutoffs.tex:66',
    'poleproof.tex:82': 'poleproof.tex:99',
    'poleproof.tex:87': 'poleproof.tex:104',
    'poleproof.tex:333': 'poleproof.tex:330',
    'initial.tex:11': 'hand.tex:51',
    'moments.tex:18': 'handproof.tex:742',
    'moments.tex:22': 'handproof.tex:746',
    'winding.tex:63': 'handproof.tex:694',
    'initial.tex:12': 'hand.tex:52',
    'moments.tex:19': 'handproof.tex:743',
    'moments.tex:23': 'handproof.tex:747',
    'initial.tex:13': 'hand.tex:53',
    'moments.tex:20': 'handproof.tex:744',
    'moments.tex:24': 'handproof.tex:748',
    'initial.tex:14': 'hand.tex:54',
    'moments.tex:21': 'handproof.tex:745',
    'initial.tex:15': 'hand.tex:55',
    'initial.tex:16': 'hand.tex:56',
    'initial.tex:17': 'hand.tex:57',
    'transfer.tex:65': 'transfer.tex:46',
    'cutoffs.tex:21': 'cutoffs.tex:38',
    'cutoffs.tex:23': 'cutoffs.tex:42',
    'transfer.tex:73': 'transfer.tex:54',
    'transfer.tex:67': 'transfer.tex:48',
    'transfer.tex:69': 'transfer.tex:50',
    'cutoffs.tex:25': 'cutoffs.tex:44',
    'transfer.tex:70': 'transfer.tex:51',
    'transfer.tex:79': 'transfer.tex:60',
}

# ---------------------------------------------------------------- ledger

ROWS = []


def dec(v, digits=3):
    """Scientific notation of a Fraction, truncated toward zero, no floats."""
    if v == 0:
        return "0"
    s, v = ("-" if v < 0 else ""), abs(v)
    e = len(str(v.numerator)) - len(str(v.denominator))
    if v < F(10) ** e:
        e -= 1
    m = int(v / F(10) ** (e - digits + 1))
    t = str(m)
    return f"{s}{t[0]}.{t[1:]}e{e}"


def bounds(x):
    """Exact rational enclosure of a Box, Fraction, int, decimal string or pair."""
    if isinstance(x, Box):
        return F(x.l, B), F(x.h, B)
    if isinstance(x, tuple):
        return x
    v = F(str(x))
    return v, v


def lt(loc, text, lhs, rhs, ver="new", strict=True, value=None):
    """Record lhs < rhs (or <= with strict=False)."""
    if loc not in WHERE:
        return
    loc = WHERE[loc]
    a, b = bounds(lhs), bounds(rhs)
    lo, hi = b[0] - a[1], b[1] - a[0]
    if lo > 0 or (not strict and lo == 0):
        state = "PASS"
    elif hi < 0 or (strict and hi == 0):
        state = "FAIL"
    else:
        state = "UNDECIDED"
    size = max(abs(a[0]), abs(a[1]), abs(b[0]), abs(b[1]))
    rel = lo / size if size else F(0)
    thin = lo < F(1, 1000) or rel < F(1, 1000)
    ROWS.append(dict(loc=loc, text=text, margin=lo, rel=rel, state=state,
                     thin=thin, ver=ver, lhs=a, rhs=b))


def gt(loc, text, lhs, rhs, ver="new", strict=True):
    lt(loc, text, rhs, lhs, ver, strict)


def between(loc, text, lo, x, hi, ver="new"):
    gt(loc, text + " [lower]", x, lo, ver)
    lt(loc, text + " [upper]", x, hi, ver)


# ---------------------------------------------------------------- constants
tau = acos(q("1/3"))
a0 = 3 * tau - pi
eta = T - 5 * tau
P8, Z = q("1/8"), q("9/16")
half = q("1/2")


def A(x, y, b):
    return acos((b - x * y) / root((1 - x * x) * (1 - y * y)))


def E(x, y, b):
    return 2 * atan(root(1 + 2 * x * y * b - x * x - y * y - b * b) / (1 + x + y + b))


def lens(g, x):
    """Equal cap lens with cos radius g, centre product x."""
    return T - 4 * g * acos(g * root((1 - x) / (1 + x) / (1 - g * g))) \
        - 4 * asin(root((1 - x) / (2 * (1 - g * g))))


def H(y):
    return root(y * (2 * T - y))


def Psi(p):
    return T - root(T * T - p * p)


# ================================================================ pole proof
g34 = q("3/4")
C = T * (1 - g34)
Lh, Lz = lens(g34, half), lens(g34, Z)
ep = E(Z, Z, half)
A0, U0, U = A(Z, Z, half), A(Z, Z, P8), A(half, half, P8)
pp = "poleproof.tex"
lt(pp + ":34", "2T-22a < 0.4381", 2 * T - 22 * a0, "0.4381", "geometry.py:41")
lt(pp + ":35", "(C-3L_1/2)/(2g)-a < 0", (C - 3 * Lh) / (2 * g34) - a0, 0, "geometry.py:41")
gt(pp + ":36", "(C-2L_1/2)/g-2a > 0.2353", (C - 2 * Lh) / g34 - 2 * a0, "0.2353", "geometry.py:42")
lt(pp + ":37", "(L_z-L_1/2)/g < 0.1014", (Lz - Lh) / g34, "0.1014", "geometry.py:42")
between(pp + ":38", "0.0597 < a-E(z,z,1/2) < 0.0598", "0.0597", a0 - ep, "0.0598", "geometry.py:43")
between(pp + ":44", "0.06792 < A0-tau < 0.06794", "0.06792", A0 - tau, "0.06794", "geometry.py:45")
between(pp + ":45", "0.62362 < U0-tau < 0.62364", "0.62362", U0 - tau, "0.62364", "geometry.py:45")
gt(pp + ":45", "U-tau-eta > 0.3788", U - tau - eta, "0.3788", "geometry.py:46")
gt(pp + ":47", "5A0-T > 0.211", 5 * A0 - T, "0.211", "geometry.py:46")
gt(pp + ":47", "2A0+2U0-T > 0.0237", 2 * A0 + 2 * U0 - T, "0.0237", "geometry.py:46")
p_ = P8
gt(pp + ":146", "secant (E(p,1/2,1/2)-a)/(1/2-p) > 0.316", (E(p_, half, half) - a0) / (half - p_), "0.316", "geometry.py:48")
gt(pp + ":147", "secant (E(p,z,z)-E(1/2,z,z))/(1/2-p) > 0.202", (E(p_, Z, Z) - ep) / (half - p_), "0.202", "geometry.py:48")
gt(pp + ":149", "secant (E(p,z,1/2)-E(z,z,1/2))/(z-p) > 0.2898", (E(p_, Z, half) - ep) / (Z - p_), "0.2898", "geometry.py:49")
gt(pp + ":161", "L_1/2/(2g(1/2-p)) > 0.504", Lh / (2 * g34 * (half - p_)), "0.504", "geometry.py:50")
gt(pp + ":161", "L_z/(2g(z-p)) > 0.548", Lz / (2 * g34 * (Z - p_)), "0.548", "geometry.py:50")
lt(pp + ":204", "0.45*0.64 < 0.2898", q("0.45") * q("0.64"), "0.2898")
lt(pp + ":204", "0.45*1.10 < 0.548", q("0.45") * q("1.10"), "0.548")
lt(pp + ":211", "2(0.22)(0.64+0.52) < 0.518", F("0.44") * F("1.16"), "0.518")
lt(pp + ":212", "2(0.22)(0.64+0.96) < 0.706", F("0.44") * F("1.60"), "0.706")
gt(pp + ":224", "0.45(6A0-T) > 0.679", q("0.45") * (6 * A0 - T), "0.679", "geometry.py:64")
gt(pp + ":226", "0.632(6tau-T)/1.04 > 0.669", q("0.632") * (6 * tau - T) / q("1.04"), "0.669", "geometry.py:65")
gt(pp + ":231", "6tau-T-0.128 > 0.974", 6 * tau - T - q("0.128"), "0.974", "geometry.py:64")
k = F("0.632") / F("1.04")
lt(pp + ":237", "J const: 0.591 <= (0.632/1.04)(0.974)", F("0.591"), k * F("0.974"), strict=False)
lt(pp + ":237", "J coeff of W: -0.188 <= 0.518-(0.632/1.04)(1.16)", F("-0.188"), F("0.518") - k * F("1.16"), strict=False)
lt(pp + ":237", "J coeff of Y: -0.031 <= 0.5796-0.632/1.04", F("-0.031"), F("0.5796") - k, strict=False)
lt(pp + ":237", "J coeff of WY: 0.607 <= 0.632/1.04", F("0.607"), k, strict=False)


def J(W, Y):
    return F("0.591") - F("0.188") * W - F("0.031") * Y + F("0.607") * W * Y


Ys = [F(0), F("0.4375")]
for bnd, lo_, hi_, strict, txt in [("0.450", 0, "0.75", False, "J >= 0.450 on [0,.75]x[0,.4375]"),
                                   ("0.515", 0, "0.4", True, "J > 0.515 for W <= 0.4"),
                                   ("0.497", 0, "0.5", False, "J >= 0.497 for W <= 0.5"),
                                   ("0.4876", 0, "0.55", False, "J >= 0.4876 for W <= 0.55 (l.300)")]:
    m = min(J(F(w), y) for w in (lo_, hi_) for y in Ys)     # bilinear: corners
    lt(pp + ":240", txt, F(bnd), m, strict=strict)
gt(pp + ":255", "coefficient of Y at W=0.5: 0.607/2-0.031 > 0.272", F("0.607") / 2 - F("0.031"), "0.272")
gt(pp + ":245", "two ring sixes 0.450+0.450-0.518(0.375) = 0.70575 > 0.4381-0.4706+5(0.1014)", F("0.70575"), F("0.4381") - F("0.4706") + 5 * F("0.1014"))
gt(pp + ":252", "0.497+0.450-0.518(0.375) > 0.4381+5(0.0598)", F("0.947") - F("0.518") * F("0.375"), F("0.4381") + 5 * F("0.0598"))
gt(pp + ":254", "0.70575+0.272(0.711/1.28) > 0.4381+5(0.0598)", F("0.70575") + F("0.272") * F("0.711") / F("1.28"), F("0.4381") + 5 * F("0.0598"))
gt(pp + ":287", "boundary pole five loss > 0.766", 4 * A0 + U0 - T, "0.766", "geometry.py:47")
gt(pp + ":289", "0.450+2(0.2353)-5(0.0598) > 0.4381", F("0.450") + 2 * F("0.2353") - 5 * F("0.0598"), "0.4381")
lt(pp + ":296", "0.16(1.28) <= 0.607(0.4)-0.031", F("0.16") * F("1.28"), F("0.607") * F("0.4") - F("0.031"), strict=False)
need1 = F("0.4381") - F("0.2353")
gt(pp + ":297", "W<=0.4, b0=1: 0.515+0.579(0.766-1.28(0.4375))/1.74 > demand", F("0.515") + F("0.579") * (F("0.766") - F("1.28") * F("0.4375")) / F("1.74"), need1 + 4 * F("0.0598") + F("0.1014"))
gt(pp + ":299", "3A0+U0-T > -0.533", 3 * A0 + U0 - T, "-0.533", "geometry.py:47")
lt(pp + ":300", "0.23(1.28) <= 0.607(0.55)-0.031", F("0.23") * F("1.28"), F("0.607") * F("0.55") - F("0.031"), strict=False)
gt(pp + ":300", "J >= 0.4876 exceeds demand 0.4381-0.2353+3(0.0598)+0.1014", F("0.4876"), need1 + 3 * F("0.0598") + F("0.1014"))
gt(pp + ":302", "0.591-0.188W+0.23(W-0.533) > 0.4836 (min at W=0.55)", F("0.591") - F("0.188") * F("0.55") + F("0.23") * (F("0.55") - F("0.533")), "0.4836")
gt(pp + ":304", "0.450 > demand 0.4381-0.2353+4(0.0598)", F("0.450"), need1 + 4 * F("0.0598"))


def corner(c, v):
    return 2 * atan(c * sin(v) / (1 + c * cos(v)))


gt(pp + ":319", "corner(1/3) increases by > 0.04005 from tau to tau+eta", corner(q("1/3"), tau + eta) - corner(q("1/3"), tau), "0.04005")
gt(pp + ":319", "corner(1/3,tau+eta)-a > 0.04", corner(q("1/3"), tau + eta) - a0, "0.04", "geometry.py:62")
gt(pp + ":322", "0.312 > 0.04/eta", q("0.312"), q("0.04") / eta, "geometry.py:63")
kk = root((1 - Z) / (3 * (1 + Z)))
gt(pp + ":335", "one charged corner excess > 0.0198 at tau", corner(kk, tau) - ep, "0.0198", "geometry.py:61")
gt(pp + ":336", "excess > 0.0557 at tau+eta", corner(kk, tau + eta) - ep, "0.0557", "geometry.py:61")
lt(pp + ":337", "0.0157 <= 0.0557-0.04", F("0.0157"), F("0.0557") - F("0.04"), strict=False)
gt(pp + ":338", "0.0157 > 0.081(0.192)", F("0.0157"), F("0.081") * F("0.192"), "geometry.py:66")
gt(pp + ":341", "(0.2898-0.081)(0.192)-0.04 = 0.0000896 > 0", (F("0.2898") - F("0.081")) * F("0.192") - F("0.04"), 0, "geometry.py:66")
assert (F("0.2898") - F("0.081")) * F("0.192") - F("0.04") == F("0.0000896")
gt(pp + ":351", "2tau+A0-pi-ep > 0.1276", 2 * tau + A0 - pi - ep, "0.1276", "geometry.py:62")
for v in (box(0), 2 * eta):
    cost = q("0.04") * v / eta
    base = (q("0.1276") + v) / q("0.9298")
    lt(pp + ":357", "charge 0.04v/eta < (0.2898-0.081)(0.1276+v)/0.9298 at v=%s" % ("0" if v.h == 0 else "2eta"), cost, (q("0.2898") - q("0.081")) * base, "geometry.py:70")
    lt(pp + ":360", "charge+0.015 < 0.2898(0.1276+v)/0.9298 at v=%s" % ("0" if v.h == 0 else "2eta"), cost + q("0.015"), q("0.2898") * base, "geometry.py:71")
gt(pp + ":378", "0.7059-4(0.0598) suffices for surrounded d<=4", F("0.7059") - 4 * F("0.0598"), "0.4381")
gt(pp + ":379", "0.7059-5(0.0598)+0.45(0.211) > 0.4381", F("0.7059") - 5 * F("0.0598") + F("0.45") * F("0.211"), "0.4381")
for b0 in (0, 1, 2):
    gt(pp + ":384", "0.7059+0.04b0-0.0598(4-b0)-0.1014b0 > 0.4381, b0=%d" % b0, F("0.7059") + F("0.04") * b0 - F("0.0598") * (4 - b0) - F("0.1014") * b0, "0.4381")
gt(pp + ":403", "0.4706+0.24+0.081(0.211)/0.64-5(0.0598) = 0.4383046875 > 0.4381", F("0.4706") + F("0.24") + F("0.081") * F("0.211") / F("0.64") - 5 * F("0.0598"), "0.4381", "geometry.py:67")
assert F("0.4706") + F("0.24") + F("0.081") * F("0.211") / F("0.64") - 5 * F("0.0598") == F("0.4383046875")
needP = F("0.4381") - F("0.4706")
for txt, v in [("2(0.28)(0.3788)", 2 * F("0.28") * F("0.3788")),
               ("0.28(0.3788)+2(0.22)(0.2508)", F("0.28") * F("0.3788") + F("0.44") * F("0.2508")),
               ("4(0.22)(0.2508)", 4 * F("0.22") * F("0.2508"))]:
    gt(pp + ":409", txt + " + 0.45(0.211) > 0.4381-0.4706+5(0.0598)", v + F("0.45") * F("0.211"), needP + 5 * F("0.0598"))
gt(pp + ":415", "d<=3,b0=1: 5(0.04) > demand", 5 * F("0.04"), needP + 2 * F("0.0598") + F("0.1014"))
gt(pp + ":416", "d<=3,b0=2: 6(0.04) > demand", 6 * F("0.04"), needP + F("0.0598") + 2 * F("0.1014"))
gt(pp + ":417", "d=4,b0=1,H<=6: 7(0.04) > demand", 7 * F("0.04"), needP + 3 * F("0.0598") + F("0.1014"))
gt(pp + ":421", "0.49(0.0237) > 0.4381+2(0.0598+0.1014)-0.4706-0.28", F("0.49") * F("0.0237"), F("0.4381") + 2 * F("0.1612") - F("0.4706") - F("0.28"))
gt(pp + ":422", "0.548 > 0.49(1.10)", F("0.548"), F("0.49") * F("1.10"))
gt(pp + ":426", "0.22(4(0.3788)-6(0.064)) > 0.4381+3(0.0598)+0.1014-0.4706", F("0.22") * (4 * F("0.3788") - 6 * F("0.064")), needP + 3 * F("0.0598") + F("0.1014"))
gt(pp + ":430", "0.22(4(0.3788)-4(0.064)+4(0.052)) > 0.2899", F("0.22") * (4 * F("0.3788") - 4 * F("0.064") + 4 * F("0.052")), "0.2899", "geometry.py:125")
gt(pp + ":438", "0.322784-0.000152h >= 0.322176 > 0.2899", F("0.322176"), "0.2899", "geometry.py:125")

# ================================================================ pole.tex and Supplement (ana:*)
s = root(q("3/2"))
gR = root(q("2/3"))
R = tau / 2
L = lens(gR, half)
L98 = lens(gR, q("47/128"))
h98 = q("9/8")


def cap(v):
    return T * (1 - cos(v))


def sector(d):
    j = (2 - d * d) / root(4 - d * d)
    w = acos(j / root(s * s - d * d))
    area = T * (1 - asin(d * sin(w) / root(d * d + j * j)) / w)
    vol = T * d * j * j * tan(w) / (6 * w)
    return area, 2 * T * vol / area


A1, B1 = sector(box(1))
_, B98 = sector(h98)
ea = "extraA.tex"
between(ea + ":16", "0.93797 < A_1 < 0.938", "0.93797", A1, "0.938", "geometry.py:80")
gt(ea + ":16", "B_1 > 5.3727", B1, "5.3727", "geometry.py:79")
gt(ea + ":17", "B_9/8 > 6.695", B98, "6.695", "geometry.py:79")
av = 1 - atan(tan(R) / s) / R
bv = (s * s - 1) * sin(2 * R) / (12 * R)
a1 = 1 - s / (1 + (s * s - 1) * cos(R) ** 2)
b1 = (s * s - 1) * cos(2 * R) / 6
gt(ea + ":55", "2T(b-b1)/(a-a1) > 6.677", 2 * T * (bv - b1) / (av - a1), "6.677", "geometry.py:83")
lt(ea + ":56", "T a(R0) < 0.937976", T * av, "0.937976", "geometry.py:83")
gt(ea + ":57", "2T b/a > 5.37275", 2 * T * bv / av, "5.37275", "geometry.py:84")
gt(ea + ":67", "6.677-(6.677-5.37275)12(0.937976)/(2T) > 5.5087", q("6.677") - q("1.30425") * 12 * q("0.937976") / (2 * T), "5.5087", "geometry.py:84")
z98 = q("47/128")
third = q("1/3")
lt(ea + ":84", "A(1/2,1/2;1/3)+2A(1/2,47/128;1/2)+2tau < 6.256", A(half, half, third) + 2 * A(half, z98, half) + 2 * tau, "6.256")
lt(ea + ":87", "A(1/2,47/128;1/3)+A(1/2,47/128;1/2)+3tau < 6.244", A(half, z98, third) + A(half, z98, half) + 3 * tau, "6.244")
gt(ea + ":90", "3tau+2A(1/2,1/3;47/128) > 6.338", 3 * tau + 2 * A(half, third, z98), "6.338")
lt(ea + ":93", "A(.5,1/3;47/128)-A(.5,1/3;.5) < A(.5,.5;47/128)-tau", A(half, third, z98) - A(half, third, half), A(half, half, z98) - tau)
v0 = acos(h98 / s)
gam = acos(h98 / 2)


def bearing(x, y, z):
    return acos((cos(z) - cos(x) * cos(y)) / (sin(x) * sin(y)))


def mixed(x, y, z):
    return T - 2 * (cos(x) * bearing(x, z, y) + cos(y) * bearing(y, z, x) + bearing(x, y, z))


lt(ea + ":111", "L_q < 0.010264 at q=9/8", mixed(R, v0, gam), "0.010264", "geometry.py:91")
gt(ea + ":111", "w > 0.51171", cap(v0), "0.51171", "geometry.py:91")
gt(ea + ":118", "1-cos(arccos(s/2)-R0) > 0.53(1-(9/8)/s)", 1 - cos(acos(s / 2) - R), q("0.53") * (1 - h98 / s), "geometry.py:92")
lt(ea + ":125", "ratio of square roots < 0.293", root((s * s - h98 * h98) / (4 - h98 * h98)), "0.293", "geometry.py:92")

pt = "pole.tex"
gt(pt + ":108", "contact cap area > 1.1529859", cap(R), "1.1529859", "geometry.py:85")
lt(pt + ":108", "unit lens < 0.0842468", L, "0.0842468", "geometry.py:85")
gt("initial.tex:55", "L > 0.0842467", L, "0.0842467", "geometry.py:85")
lt(pt + ":109", "nonunit short lens < 0.007633", L98, "0.007633", "geometry.py:86")
gt(pt + ":118", "ball minus 12 caps > 5.505802", 2 * T * s ** 3 / 3 - 12 * pi * (s - 1) ** 2 * (2 * s + 1) / 3, "5.505802", "geometry.py:87")
gt(pt + ":122", "unit lens volume > 0.0035653", (s ** 3 * L - 2 * (s * s - 1) * (R - sin(R) * cos(R))) / 3, "0.0035653", "geometry.py:88")
gt(pt + ":133", "cos(R0+h) > 0.521", cos(R + v0), "0.521", "geometry.py:90")
lt(pt + ":133", "q/2 < s/2 < 0.613", s / 2, "0.613")
lt(pt + ":135", "(0.5-0.521^2)/(1-0.521^2) < 0.5", (F("0.5") - F("0.521") ** 2) / (1 - F("0.521") ** 2), "0.5")
p8=s-q(".8")*(s-h98)
low_projection,high_projection=q(".5217"),q(".55")
gt(pt + ":140", "cos(R+h)>0.5217", cos(R+v0),low_projection)
gt(pt + ":140", "six gaps",6*A(low_projection,low_projection,q(".5"))-T,"1.23")
gt(pt + ":140", "five gaps",2*A(low_projection,high_projection,q(".5"))+3*A(low_projection,low_projection,q(".5"))-T,".00829")
gt(pt + ":140", "cos(R+h(p))",cos(R+acos(p8/s)),".5583")
gt(pt + ":140", "five overlaps",cap(v0)-5*mixed(R,v0,acos(high_projection))/q(".8"),".47481")
gt(pt + ":140", "four overlaps",cap(v0)-4*mixed(R,v0,gam),".470656")
gt(pt + ":140", "smaller cap",cap(v0)-4*mixed(R,acos(p8/s),acos(p8/2))/q(".8"),".50121")


def f_a(a):
    return 2 * T - 12 * q("1.1529859") + q("0.0842468") * a + q("0.007633") * ((30 if a < 24 else 28) - a)


def K(y):
    v = (s - h98) * y
    return pi * v * v * (3 * s - v) / 3


lt(pt + ":116", "f_13 < 0", f_a(13), 0, "geometry.py:98")
for a in range(14, 25):
    lt(pt + ":151", "0 < f_a < 0.920, a=%d" % a, f_a(a), "0.920", "geometry.py:99")
for a in range(14,25):
    f=f_a(a)
    u=f/q(".47065")
    loss=K(u) if a<=19 else K(q(1))+K((f-q(".47065"))/q(".501"))
    if a==24: loss=mx(loss,K(u-q(".8"))+K(q(".8")))
    vol=q("5.505802")+q(".0035653")*a-loss
    gt(pt + ":161", "clean cell volume, a=%d" % a,vol,"5.53979" if a<24 else "5.5395009")

# sign test for the positive definite kernel


def G(t):
    return q("1.005") * (q("4.8") * sin(2 * t) + q("1.8") * sin(3 * t))


def dG(t, lam):
    return q("1.005") * (q("9.6") * cos(2 * t) + q("5.4") * cos(3 * t)) - lam


def gq(x):
    t = q("1.692") * root(x)
    return G(t) / t


x5 = 2 - 2 / root(box(5))
pts = [("1", box(1)), ("2-2/sqrt5", x5), ("2", box(2)), ("8/3", q("8/3")), ("3", box(3)), ("4", box(4))]
for (nm, x), pr in zip(pts, ("-1.6836", "-1.9218", "-1.4205", "-0.6054", "-0.3089", "0.3090")):
    lt(ea + ":131", "g(%s) <= %s" % (nm, pr), gq(x), pr)
for (i, kmax) in enumerate((5, 4, 3, 2, 1)):
    lam = 1 - q("0.535") * kmax
    for nm, x in pts[i:i + 2]:
        lt(ea + ":131", "g(%s) <= 1-0.535*%d (printed bound against threshold)" % (nm, kmax), gq(x), lam, strict=False)
gt(ea + ":134", "derivative at x=-1 positive for largest lambda (0.465)", q("1.005") * q("4.2") - q("0.465"), 0)
gt(ea + ":134", "derivative at t'=3.384 positive (lambda=0.465)", dG(q("3.384"), q("0.465")), 0)
gt(ea + ":136", "derivative of G(t)-t at 4.16 positive", dG(q("4.16"), box(1)), 0)
lt(ea + ":136", "derivative of G(t)-t at 4.17 negative", dG(q("4.17"), box(1)), 0)
lt(ea + ":136", "G(4.164)-4.164 < -0.0063", G(q("4.164")) - q("4.164"), "-0.0063")
d = dG(q("4.164"), box(1))
lt(ea + ":136", "|derivative at 4.164| < 0.009", mx(d, -d), "0.009")
lt(ea + ":136", "second derivative bound 1.005(4.8*4+1.8*9) < 36", F("1.005") * (F("4.8") * 4 + F("1.8") * 9), 36)
lt(ea + ":136", "Taylor: -0.0063+0.009(0.006)+36(0.006)^2/2 < 0", F("-0.0063") + F("0.009") * F("0.006") + 18 * F("0.006") ** 2, 0)
gt(ea + ":136", "derivative at 2pi..6.633 positive (at 6.633)", dG(q("6.633"), box(1)), 0)
lt(ea + ":136", "amplitude 1.005(4.8+1.8) <= 6.633", F("1.005") * F("6.6"), "6.633", strict=False)
# small.tex link-count algebra: (1+1.683)2E and 0.535*20+2*2.683 = 16.066

# unit edge and face bounds
for n, p in ((4, "1.600"), (5, "2.820")):
    lt(ea + ":144", "cap area for %d unit sides < %s" % (n, p), Psi(n * pi / 3), p, "check.py 'minor'")
gt(ea + ":144", "sector area tau(1-sqrt3/2) > 0.164", tau * (1 - root(box(3)) / 2), "0.164", "check.py 'sector'")
lt(ea + ":157", "E(1/3,1/3,1/3) < 0.82", E(third, third, third), "0.82")

# face estimates at r=16/9
r = q("16/9")
alpha = acos(Z)
sa = sin(alpha)
c0 = Z
C0 = cap(R)
gt(ea + ":157", "(C0-2L)/g > 1.20", (C0 - 2 * L) / gR, "1.20")
lt(ea + ":157", "perimeter 4tau: smaller area < 2.39", Psi(4 * tau), "2.39", "geometry.py:257")
lt(ea + ":179", "perimeter 5tau: smaller area < 5.020", Psi(5 * tau), "5.020", "geometry.py:257")
gt(ea + ":179", "9a+3(0.04) > 5.020", 9 * a0 + q("0.12"), "5.020", "geometry.py:257")
loss = L - lens(gR, (1 + 3 * cos(tau + eta)) / 4)
gt(ea + ":161", "five spoke lens loss > 0.0594", loss, "0.0594", "geometry.py:233")
lt(ea + ":161", "log derivative at w=0 <= -1.5", F(-3, 2) + F(1, 3) - F(1, 2), "-1.5", strict=False)
lt(ea + ":161", "cot tau <= 0.36", cos(tau) / sin(tau), "0.36")
between(ea + ":163", "third angle argument in [0.33,0.5] (lower at tau, upper at tau+eta)",
        "0.33", q("1/2") * sin(tau) ** 2 - cos(tau) ** 2, "0.5")
lt(ea + ":163", "third angle argument at tau+eta < 0.5", sin(tau + eta) ** 2 / 2 - cos(tau + eta) ** 2, "0.5")


def GG(j, e):
    return 2 * T - j * C0 + e * L


def Bl(l):
    return ((l - 2) * C0 - l * L) / (2 * gR)


def hexagon(j):
    sub = (2 * j - 4 - 1 - 3) * a0 + q("0.04") * max(0, j - 6)
    return gR * (2 * T - sub - Bl(6))


for j, pr in zip((8, 9, 10, 11), ("4.541", "3.608", "2.676", "1.743")):
    lt(ea + ":177", "hexagon bound at j=%d below %s" % (j, pr), hexagon(j), pr,
       "geometry.py:255 (j=8 only)" if j == 8 else "new")
lower = ("7.392", "6.432", "5.448", "4.541", "3.622", "2.722", "1.822")
glob = ("7.392", "6.432", "5.507", "4.607", "3.791", "2.975", "2.075")
for j, e0, em, fo, fg in zip(range(5, 12), (7, 9, 11, 14, 17, 20, 23), (7, 10, 12, 15, 19, 23, 26), lower, glob):
    lt("initial.tex:35", "G(%d,%d) below %s" % (j, e0, fo), GG(j, e0), fo, "geometry.py:248")
    lt(ea + ":182", "G(%d,%d)%s below global %s" % (j, em, "-loss" if j == 6 else "", fg),
       GG(j, em) - (loss if j == 6 else 0), fg, "geometry.py:249")
lt(ea + ":202", "G(6,10) < 6.49093", GG(6, 10), "6.49093")
lt(ea + ":202", "G(7,12) < 5.50644", GG(7, 12), "5.50644")
lt(ea + ":202", "6.49093-0.1600 <= 6.331", F("6.49093") - F("0.1600"), "6.331", strict=False)
lt(ea + ":202", "5.50644-0.1600 <= 5.3465", F("5.50644") - F("0.1600"), "5.3465", strict=False)
lt(ea + ":202", "0.1600 <= 0.0451+3(0.0383)", F("0.1600"), F("0.0451") + 3 * F("0.0383"), strict=False)
for h, pr in ((1, "0.04513"), (2, "0.05057"), (3, "0.05545")):
    val = gR * (E(*([z98] * h + [half] * (3 - h))) - a0) / h
    gt(ea + ":202", "g(E-a)/h > %s (h=%d)" % (pr, h), val, pr, "geometry.py:259")
gt(ea + ":199", "nonunit nontriangle side (L-L(9/8))/2 >= 0.0383", (L - L98) / 2, "0.0383")
gt("initial.tex:53", "L-L(9/8) >= 0.0766", L - L98, "0.0766")
# "at most 9, 11 short edges follow by the lens deduction"
for j, e, nn, pr in ((6, 8, 0, "6.331"), (6, 9, 1, "6.331"), (6, 10, 3, "6.331"),
                     (7, 10, 0, "5.3465"), (7, 11, 1, "5.3465"), (7, 12, 3, "5.3465")):
    lt(ea + ":189", "G(%d,%d)-%d(0.0766) < %s" % (j, e, nn, pr), GG(j, e) - nn * q("0.0766"), pr)
for e in (13, 14, 15):
    lt("initial.tex:57", "G(8,%d)-0.0766(%d-13) < 4.454" % (e, e), GG(8, e) - (e - 13) * q("0.0766"), "4.454")
lt("motion.tex:133", "G(9,17)-0.0766 < 3.5452", GG(9, 17) - q("0.0766"), "3.5452")


def fface(j, ll):
    sub = (2 * j - 4 - len(ll) - sum(x - 3 for x in ll)) * a0 + q("0.04") * max(0, j - sum(ll))
    out = box(0)
    for l in ll:
        ymax = 2 * T - sub - sum(Bl(x) for x in ll) + Bl(l)
        for y0 in (box(0), ymax):
            out = mx(out, gR * (y0 - Bl(l)) - L / (2 * (tau - pi / 3)) * (H(y0) - l * pi / 3))
    return out


lt("motion.tex:133", "single face (4,5) bound < 3.467", fface(9, [4, 5]), "3.467", "geometry.py:256")
lt("motion.tex:133", "pentagon bound < 3.420", fface(9, [5]), "3.420", "geometry.py:256")
# paths and star at v=0.91
v = q("0.91")
cv = cos(v)
lv = lens(cv, half)
jv = 3 * tau * cv - pi + 3 * lv / 2


def Phi(f, dd):
    cd = T * (1 - cos(dd))
    if f.h <= cd.l:
        return box(0)
    assert f.l > cd.h
    return T - (T - f) * cos(dd) - H(f) * sin(dd)


for j, pr, top, b in ((6, "3.984193", "3.61839", "2.028"), (7, "2.845531", "2.51927", "1.848")):
    free = 2 * T - j * cap(v) + (2 * j - 3) * lv - (j - 2) * jv
    lt(ea + ":210", "initial free area of exceptional link j=%d below %s" % (j, pr), free, pr)
    lt(ea + ":210", "Phi_0.91 of exact area below %s" % top, Phi(free, alpha - v), top, "geometry.py:108")
    lt(ea + ":210", "%s < 0.94M (j=%d, b=%s)" % (top, j, b), q(top), q("0.94") * (12 - j) * q(b) / r ** 2, "geometry.py:108")
gt(ea + ":208", "cos 0.91 > 1/sqrt3", cv, 1 / root(box(3)))
lt(ea + ":208", "arcsin(sin v/sin(pi/3)) < 1.148", asin(sin(v) / sin(pi / 3)), "1.148")
lt(ea + ":208", "1.148 < tau", q("1.148"), tau)

# initial.tex mixed caps
dlt = alpha - acos(h98 / r)
hh = R - dlt
gt("initial.tex:76", "h_9/8 > 0.52770", hh, "0.52770")
gt("initial.tex:76", "cap area > 0.85473", cap(hh), "0.85473", "geometry.py:177")
gt("initial.tex:76", "cos(R+h) > 0.4146", cos(R + hh), "0.4146")
lt("initial.tex:78", "unequal lens < 0.07137", mixed(R, hh, alpha), "0.07137", "geometry.py:177")
gt("initial.tex:80", "0.85473-5(0.07137) > 0.497", F("0.85473") - 5 * F("0.07137"), "0.497")
lt("winding.tex:71", "mixed lens < 0.04629", mixed(R, hh, acos(q("0.526"))), "0.04629", "geometry.py:177")
gt("winding.tex:71", "0.85473-5(0.04629) > 0.623", F("0.85473") - 5 * F("0.04629"), "0.623")


def dD(D):
    return alpha - acos(D / r)


D1, D2, D3 = box(1), q("1.052"), h98
for (D, Ee), pr in zip(((D1, D2), (D1, D3), (D2, D2), (D2, D3), (D3, D3)),
                       ("0.0055", "0.0139", "0.0150", "0.0287", "0.0494")):
    d1 = box(0) if D is D1 else dD(D)
    slack = acos((D * D + Ee * Ee - 1) / (2 * D * Ee)) - (pi / 3 - d1 - dD(Ee))
    gt("initial.tex:85", "separation slack > %s" % pr, slack, pr)
for D, pr in ((D2, "0.75125"), (D3, "0.601")):
    gt("initial.tex:86", "T(1-cos h_D)-3L > %s" % pr, cap(R - dD(D)) - 3 * L, pr, "geometry.py:262")

# front and profile constants
S = F("39.716")
gt("profiles.tex:2", "S=39.716 > 4 pi r^2", q(S), 4 * pi * r * r)
gt("moments.tex:56", "S=39.716 > 2T r^2", q(S), 2 * T * r * r)
Bs = F("1.62") - 3 * F("1.62") ** 2 / S


def cube_of_C():
    return 9 * pi * q("5.5395") ** 2 / (2 * q(Bs) ** 3)


gt("profiles.tex:21", "permanent entry 5.321 < C", cube_of_C(), q("5.321") ** 3)
oldB = F("1.775") - 4 * F("1.775") ** 2 / S - F("0.035")
gt("profiles.tex:21", "permanent entry C_o < C", cube_of_C(), 9 * pi * q("5.5087") ** 2 / (2 * q(oldB) ** 3))
beta = F("1.23")
lt("profiles.tex:30", "last step 6.196 < K/beta", q("6.196") ** 3, 144 * pi / q(beta) ** 3)

# ================================================================ moving caps


def theta(v, mu):
    return 2 * asin(mu / sin(v))


def omega(v, mu):
    return acos(mu * cos(v) / sin(v) / root(1 - mu * mu))


def Bf(v, mu):
    return theta(v, mu) - cos(v) * (pi - 2 * omega(v, mu))


bstar = cos(R) / c0


def Delta(mu):
    return bstar * Bf(alpha, mu) - Bf(R, mu)


mu1, mu0 = q("0.48"), half
between("motion.tex:20", "0.65702 < Delta < 0.65703 (mu=.48)", "0.65702", Delta(mu1), "0.65703")
between("motion.tex:20", "2.736 < b* theta(alpha)/Delta < 2.737", "2.736", bstar * theta(alpha, mu1) / Delta(mu1), "2.737")
between("motion.tex:20", "0.69184 < Delta < 0.69185 (mu=.5)", "0.69184", Delta(mu0), "0.69185")
gt("motion.tex:7", "mixed turn root > 0.4811", root((cos(dlt) - c0) * sa / (2 * sin(alpha - dlt))), "0.4811", "geometry.py:178")
gt("motion.tex:24", "C'=0.854 <= mixed cap 0.85473", q("0.85473"), q("0.854"))
cot = c0 / sa
lt("motion.tex:36", "cot(alpha-delta)-cot alpha < 0.137", cos(alpha - dlt) / sin(alpha - dlt) - cot, "0.137", "geometry.py:179")
lt("motion.tex:36", "Phi(7.392) < 5.156", Phi(q("7.392"), alpha - R), "5.156")
lt("motion.tex:36", "5.156 > ... one component threshold: Phi(f)<2(2Tc0^2)", q("5.156"), 4 * T * c0 * c0)
gt("motion.tex:31", "6 theta(alpha) > 7.7933", 6 * theta(alpha, mu0), "7.7933", "geometry.py:110")
gt("motion.tex:36", "7 theta(alpha) > 8.671 (mu=.48)", 7 * theta(alpha, mu1), "8.671")


def D(qq):
    return 2 * atan(c0 * tan(qq / 2)) - c0 * qq


def Qnu(p, nu):
    return Psi(p) - 2 * nu * D(p / (nu * sa))


def corr(f):
    ph = Phi(q(f), alpha - R)
    return pos(ph - cot * H(ph))


lt("extraA.tex:238", "other-disk correction < 0.96 at j=5", corr("7.392"), "0.96")
for f in ("3.622", "2.722", "1.822"):
    lt("extraA.tex:238", "other-disk correction <= 0 at f*=%s" % f, corr(f), 0, strict=False)
for f in ("6.331", "6.432"):
    lt("motion.tex:121", "other-disk correction < 0.20 at six, f*=%s" % f, corr(f), "0.20")

gt("motion.tex:60", "pi(1-81/128) > 1.15", pi * (1 - q("81/128")), "1.15")
lt("motion.tex:60", "6 D(T/(6 s0)) < 1.15", 6 * D(T / (6 * sa)), "1.15", "geometry.py:267")
lt("motion.tex:62", "w = tan(T/(12 s0)) <= 0.735", tan(T / (12 * sa)), "0.735", strict=False)
gt("motion.tex:62", "1/T > 0.159", 1 / T, "0.159")


def Psi2(p):
    d = T * T - p * p
    return T * T / (d * root(d))


gt("motion.tex:64", "Psi''(4) >= 0.347", Psi2(box(4)), "0.347", strict=False)
for nu, x0, pr in ((5, box(4), "0.128"), (5, T, "0.247"), (6, T, "0.155")):
    w = tan(x0 / (2 * nu * sa))
    lt("motion.tex:62" if nu == 6 else "motion.tex:64", "subtracted second derivative (nu=%d) < %s" % (nu, pr),
       2 * c0 * w * (1 + w * w) / (nu * (1 + c0 * c0 * w * w) ** 2), pr, "geometry.py:269")
gt("motion.tex:64", "D(pi) > 1.374", pi * (1 - c0), "1.374", "geometry.py:267")
lt("motion.tex:64", "5 D(T/(5 s0)) < 1.374", 5 * D(T / (5 * sa)), "1.374", "geometry.py:267")
th3 = T / 3
lt("motion.tex:78", "theta sec^2 - 2 tan(theta/2) at 2pi/3 < 4.92", th3 / cos(th3 / 2) ** 2 - 2 * tan(th3 / 2), "4.92")

# improved ordinary comparison
s0 = sa


def rho(v):
    th = theta(v, mu0)
    return 2 * tan(th / 2) / th


def dfun(v):
    return gR * (Bf(alpha, mu0) / c0 - Bf(v, mu0) / cos(v))


def efun(v):
    return 4 * gR / (3 * rho(alpha)) * (root(s0 * s0 - q("1/4")) / c0 - root(sin(v) ** 2 - q("1/4")) / cos(v))


Dl = dfun(R)


class Imp:
    def __init__(self, h):
        self.h = h
        self.ah = rho(alpha) / rho(h)

    def Dh(self, v):
        return efun(mx(v, self.h)) + pos(dfun(v) - dfun(self.h)) / self.ah


ImpR, Imp82 = Imp(R), Imp(q("0.82"))
between("motion.tex:98", "0.70689 < a_h < 0.70690 (h=R)", "0.70689", ImpR.ah, "0.70690")
between("motion.tex:98", "0.93935 < a_h < 0.93937 (h=.82)", "0.93935", Imp82.ah, "0.93937")
between("motion.tex:99", "D_h(R)/Delta in (1.09966,1.09967), h=R", "1.09966", ImpR.Dh(R) / Dl, "1.09967")
between("motion.tex:99", "D_h(R)/Delta in (1.04489,1.04491), h=.82", "1.04489", Imp82.Dh(R) / Dl, "1.04491")
for nm, I in (("R", ImpR), ("0.82", Imp82)):
    gt("motion.tex:110", "(g/c0) theta(alpha)/D_h(R) > 2.47, h=%s" % nm, gR / c0 * theta(alpha, mu0) / I.Dh(R), "2.47")

M_ = lambda j, b: (12 - j) * q(b) / r ** 2


def d_small(qq):
    return 2 * asin(s0 * sin(qq / 2))


def F5(p):
    return 10 * asin(cos(pi / 5) / cos(p / 10)) - 3 * pi


ROWS_I = [(6, "6,0", "6.331", "2.028", "9.72", "9.24", "5.85", "3.8500", "6.701", "6.272", "3.839", ImpR),
          (6, "6,1", "6.432", "2.0875", "9.75", "9.16", "5.75", "3.9629", "6.593", "6.280", "3.863", ImpR),
          (7, "7,0", "5.3465", "1.848", "9.51", "8.57", "5.90", "2.9235", "7.316", "5.815", "2.913", ImpR),
          (7, "7,1", "5.448", "1.909", "9.54", "8.54", "5.83", "3.0200", "7.250", "5.860", "3.001", ImpR),
          (8, "8,0", "4.454", "1.719", "9.17", "8.06", "5.993", "2.1756", "7.706", "5.289", "2.160", Imp82),
          (8, "8,1", "4.541", "1.775", "9.20", "8.09", "5.97", "2.2464", "7.677", "5.351", "2.231", Imp82)]
nodes8 = [R + i * (alpha - R) / 8 for i in range(9)]
mass = q("1.1529")
for j, nm, f, b, L0p, Up, backp, Mp, Jp, Pp, areap, I in ROWS_I:
    f = q(f)
    M = M_(j, b)
    Y0 = q("0.94") * M if j == 6 else M
    DhR = I.Dh(R)

    def Zf(y):
        return 5 + ((f - T - gR / c0 * (y - T)) / Dl - 5) * Dl / DhR

    L0 = H(mass) + mn(H(mass + Y0), H(mass + f))
    Uc = box(0)
    for i in range(8):
        v, w = nodes8[i], nodes8[i + 1]
        ell = mn(rho(v) / rho(alpha), 1 / I.ah)
        jc = theta(v, mu0) * (5 + (Zf(Y0) - 5) * ell)
        yc = T + cos(v) / gR * ((Y0 - T) * gR / c0 + 5 * dfun(v) + (Zf(Y0) - 5) * I.Dh(v))
        val = sin(w) / cos(v) * (jc - T + yc)
        Uc = val if i == 0 else mx(Uc, val)
    loc = "extraA.tex:%d" % (246 + [x[1] for x in ROWS_I].index(nm))
    tag = "row (j,iota)=(%s): " % nm
    gt(loc, tag + "L0 > " + L0p, L0, L0p)
    lt(loc, tag + "U_c < " + Up, Uc, Up)
    gt(loc, tag + "L0 > U_c (printed bounds)", F(L0p), F(Up))
    lt(loc, tag + "back 5+(Z(Y0)-5)/a_h < " + backp, 5 + (Zf(Y0) - 5) / I.ah, backp)
    lt(loc, tag + "back < 6", 5 + (Zf(Y0) - 5) / I.ah, 6, "geometry.py:148")
    gt(loc, tag + "M > " + Mp, M, Mp)
    JM = theta(alpha, mu0) * Zf(M)
    PcM = s0 / c0 * (JM - T + M)
    lt(loc, tag + "theta(alpha)Z(M) < " + Jp, JM, Jp)
    lt(loc, tag + "P_c(M) < " + Pp, PcM, Pp)
    if j == 6:
        qq = PcM / (5 * s0)
        area = F5(5 * d_small(qq)) - 5 * D(qq)
    else:
        area = Qnu(PcM, 5)
    lt(loc, tag + "area below " + areap, area, areap)
    gt(loc, tag + "area bound %s < M" % areap, M, areap, "geometry.py:171-174 (exact area)")

# moving cap comparison rows (mixed, ordinary, close extra, nine without receipt)


def compare(f, M, Y0, mixed_, panels):
    mu = mu1 if mixed_ else mu0
    Cp = q("0.854") if mixed_ else q("1.1529")
    Dt = Delta(mu)
    th = theta(alpha, mu)

    def zs(y):
        return (f - T - bstar * (y - T)) / Dt

    def Ps(y):
        return sa / c0 * (zs(y) * th - T + y)

    L0 = H(Cp) + mn(H(Cp + Y0), H(Cp + f))
    U = None
    for i in range(panels):
        v = R + i * (alpha - R) / panels
        w = R + (i + 1) * (alpha - R) / panels
        val = sin(w) * (Ps(Y0) / sa + 2 * zs(Y0) * (omega(alpha, mu) - omega(v, mu)))
        U = val if U is None else mx(U, val)
    ph = Phi(f, alpha - R)
    other = pos(ph - cot * H(ph))
    turn = zs(M) * th + (q("0.138") * Ps(M) if mixed_ else 0) + other
    return L0, U, zs(M) * th, turn, Ps(M)


mixed_rows = [(5, "6.895", "2.039", "4.5160", "9.27", "8.96", "7.39", "6.208", "4.491"),
              (6, "5.935", "1.882", "3.5728", "9.09", "8.97", "7.59", "5.955", "3.561"),
              (7, "5.010", "1.729", "2.7353", "8.758", "8.748", "8.08", "5.530", "2.731"),
              (8, "4.110", "1.575", "1.9933", "8.42", "7.89", "8.33", "4.930", "1.990"),
              (9, "3.294", "1.459", "1.3849", "7.97", "7.41", "8.36", "4.222", "1.383"),
              (10, "2.478", "1.333", "0.8435", "7.45", "6.69", "8.18", "3.342", "0.842"),
              (11, "1.578", "1.079", "0.3413", "6.84", "5.57", "7.69", "2.130", "0.3412")]
for idx, (j, f, b, Mp, L0p, Up, Tp, Pp, areap) in enumerate(mixed_rows):
    M = M_(j, b)
    Y0 = q("0.94") * M if j <= 7 else M
    L0, U, _, turn, PM = compare(q(f), M, Y0, True, 4)
    loc, tag = "extraA.tex:%d" % (218 + idx), "mixed row j=%d: " % j
    gt(loc, tag + "M > " + Mp, M, Mp)
    gt(loc, tag + "L0 > " + L0p, L0, L0p)
    lt(loc, tag + "U* < " + Up, U, Up)
    gt(loc, tag + "L0 > U* (printed bounds)", F(L0p), F(Up))
    lt(loc, tag + "turn < " + Tp, turn, Tp)
    lt(loc, tag + "P*(M) < " + Pp, PM, Pp)
    lt(loc, tag + "area Q6(P*(M)) below " + areap, Qnu(PM, 6), areap)
    lt(loc, tag + "area bound %s < M" % areap, q(areap), M)
ord_rows = [(5, "7.392", "2.264", "9.48", "9.02", "5.0144", "5.540", "6.278", "4.744"),
            (9, "3.622", "1.676", "8.81", "7.86", "1.5908", "7.792", "4.555", "1.499"),
            (10, "2.722", "1.534", "8.33", "7.15", "0.9707", "7.792", "3.644", "0.936"),
            (11, "1.822", "1.407", "7.81", "6.11", "0.4451", "7.535", "2.493", "0.445")]
for idx, (j, f, b, L0p, Up, Mp, Jp, Pp, areap) in enumerate(ord_rows):
    M = M_(j, b)
    Y0 = q("0.94") * M if j == 5 else M
    L0, U, Jv, turn, PM = compare(q(f), M, Y0, False, 4)
    loc, tag = "extraA.tex:%d" % (232 + idx), "ordinary row j=%d: " % j
    gt(loc, tag + "L0 > " + L0p, L0, L0p)
    lt(loc, tag + "U* < " + Up, U, Up)
    gt(loc, tag + "M > " + Mp, M, Mp)
    lt(loc, tag + "J=theta z*(M) < " + Jp, Jv, Jp)
    lt(loc, tag + "J bound %s < 7.7933 < 6 theta" % Jp, q(Jp), q("7.7933"))
    lt(loc, tag + "turn J+correction < 6 theta(alpha)", turn, 6 * theta(alpha, mu0), "geometry.py:167")
    lt(loc, tag + "P*(M) < " + Pp, PM, Pp)
    lt(loc, tag + "area Q5(P*(M)) below " + areap, Qnu(PM, 5), areap)
    lt(loc, tag + "area bound %s < M" % areap, q(areap), M)
# nine contacts, no receipt
M = M_(9, "1.620")
L0, U, Jv, turn, PM = compare(q("3.5452"), M, M, False, 4)
gt("motion.tex:139", "nine: L0 > 8.78", L0, "8.78")
lt("motion.tex:139", "nine: U* < 7.80", U, "7.80")
lt("motion.tex:139", "nine: turn sum < 7.792", turn, "7.792")
lt("motion.tex:139", "nine: 7.792 < 7.7933", q("7.792"), q("7.7933"))
lt("motion.tex:139", "nine: perimeter < 4.478", PM, "4.478")
lt("motion.tex:139", "nine: reflected area < 1.443", Qnu(PM, 5), "1.443")
lt("motion.tex:139", "nine: 1.443 < M", q("1.443"), M)
close_rows = [(6, "5.809", "1.882", "3.465", "9.13", "7.76", "7.63", "5.879", "3.38"),
              (7, "4.884", "1.729", "2.653", "8.79", "7.64", "8.05", "5.390", "2.53"),
              (8, "3.984", "1.575", "1.933", "8.38", "7.29", "8.23", "4.733", "1.81"),
              (9, "3.168", "1.459", "1.343", "7.93", "6.77", "8.20", "3.978", "1.22"),
              (10, "2.352", "1.333", "0.818", "7.43", "6.03", "7.97", "3.058", "0.71"),
              (11, "1.452", "1.079", "0.307", "6.80", "5.00", "7.51", "1.868", "0.27")]
for idx, (j, f, b, Y0p, L0p, Up, Tp, Pp, areap) in enumerate(close_rows):
    Y0 = q("0.90" if j == 11 else "0.97") * M_(j, b)
    L0, U, _, turn, PM = compare(q(f), Y0, Y0, True, 8)
    loc, tag = "extraA.tex:%d" % (260 + idx), "close-extra row j=%d: " % j
    gt(loc, tag + "Y0 > " + Y0p, Y0, Y0p)
    gt(loc, tag + "L0 > " + L0p, L0, L0p)
    lt(loc, tag + "U* < " + Up, U, Up)
    lt(loc, tag + "turn < " + Tp, turn, Tp)
    lt(loc, tag + "turn bound %s < 7 theta(alpha)" % Tp, q(Tp), 7 * theta(alpha, mu1))
    lt(loc, tag + "P*(Y0) < " + Pp, PM, Pp)
    lt(loc, tag + "Q6(P*) < " + areap, Qnu(PM, 6), areap)
    lt(loc, tag + "%s < Y0" % areap, q(areap), Y0)

# moments.tex:42 ordinary seven and eight
for j, fs, bs, L0p, Up in ((7, ("5.3465", "5.448"), ("1.848", "1.909"), "9.44", "9.35"),
                           (8, ("4.454", "4.541"), ("1.719", "1.775"), "9.10", "8.99")):
    for f, b in zip(fs, bs):
        M = M_(j, b)
        L0, U, *_ = compare(q(f), M, q("0.94") * M, False, 4)
        gt("moments.tex:42", "j=%d f*=%s: L0 > %s" % (j, f, L0p), L0, L0p)
        lt("moments.tex:42", "j=%d f*=%s: U* < %s" % (j, f, Up), U, Up)

# shortcut estimates, motion.tex:129
m = "motion.tex:129"
gt(m, "semicircle length saving pi s0 - 2 alpha > 0.650", pi * sa - 2 * alpha, "0.650")
gt(m, "semicircle area gain > 1.374", pi * (1 - c0), "1.374", "geometry.py:267")
lt(m, "Psi(5.7)+Psi(0.584) < 3.667", Psi(q("5.7")) + Psi(q("0.584")), "3.667")
lt(m, "Psi(6.28-0.650)-1.374+Psi(0.584) < 2.3", Psi(q("6.28") - q("0.650")) - q("1.374") + Psi(q("0.584")), "2.3")
qa, qb = q("5.7") / (5 * sa), q("6.28") / (5 * sa)


def dprime(qq):
    return cos(qq / 2) / root(1 - (sa * sin(qq / 2)) ** 2)


def Dprime(qq):
    t = tan(qq / 2)
    return (c0 * (1 + t * t) / (1 + c0 * c0 * t * t) - c0) / sa


def F5prime(p):
    c5 = cos(pi / 5)
    u = c5 / cos(p / 10)
    return c5 * sin(p / 10) / cos(p / 10) ** 2 / root(1 - u * u)


gt(m, "5d(q) > 5.53 at p=5.7", 5 * d_small(qa), "5.53")
gt(m, "F5'(5d(q)) > 1 at p=5.7", F5prime(5 * d_small(qa)), 1)
gt(m, "d'(q)/s0 > 0.88 at p=6.28", dprime(qb), "0.88")
lt(m, "D'(q)/s0 < 0.33 at p=6.28", Dprime(qb), "0.33")
lt(m, "Psi'(0.584) < 0.094", q("0.584") / root(T * T - q("0.584") ** 2), "0.094")

# winding.tex
w_ = "winding.tex"
M = M_(6, "2.028")
gt(w_ + ":11", "Y* = 0.9931M > 3.8234", q("0.9931") * M, "3.8234")
lt(w_ + ":11", "M < 3.851", M, "3.851")


def Zs(y):
    return 5 + ((q("6.331") - T - gR / c0 * (y - T)) / Dl - 5) * Dl / ImpR.Dh(R)


Ys_ = q("0.9931") * M
lt(w_ + ":12", "theta Z(Y*) < 6.7659", theta(alpha, mu0) * Zs(Ys_), "6.7659", "geometry.py:173")
lt(w_ + ":12", "P_c(Y*) < 6.3295", sa / c0 * (theta(alpha, mu0) * Zs(Ys_) - T + Ys_), "6.3295", "geometry.py:173")
lt(w_ + ":16", "Psi(5.7)+Psi(0.630) < 3.672", Psi(q("5.7")) + Psi(q("0.630")), "3.672", "geometry.py:119")
lt(w_ + ":16", "Psi(0.630) < 0.032", Psi(q("0.630")), "0.032", "geometry.py:119")
gt(w_ + ":16", "3.8234-0.032 > 3.791", F("3.8234") - F("0.032"), "3.791")
gt(w_ + ":16", "3.672 < Y* (3.8234)", F("3.8234"), "3.672")
gt(w_ + ":20", "saving/gain ratio cot(alpha)/2 > 0.34", cot / 2, "0.34")
lt(w_ + ":20", "Psi(6.330-0.34(1.3)) < 4.10", Psi(q("6.330") - q("0.442")), "4.10", "geometry.py:120")
lt(w_ + ":22", "4d(6.330/(4s)) < 5.95", 4 * d_small(q("6.33") / (4 * sa)), "5.95", "geometry.py:121")
gt(w_ + ":22", "4D(5.7/(4s)) > 0.765", 4 * D(q("5.7") / (4 * sa)), "0.765", "geometry.py:122")
lt(w_ + ":22", "Psi(5.95)-0.765 < 3.51", Psi(q("5.95")) - q("0.765"), "3.51", "geometry.py:122")
th = theta(alpha, mu0)
gt(w_ + ":25", "3theta+4arcsin((9/8)/(2s)) > 6.88", 3 * th + 4 * asin(h98 / (2 * sa)), "6.88", "geometry.py:110")
chord = 2 * sa * sin((q("6.766") - 4 * th) / 2)
lt(w_ + ":27", "nonunit chord < 1.1696", chord, "1.1696", "geometry.py:266")
gt(w_ + ":27", "1-1.1696^2/2 > 0.316", 1 - F("1.1696") ** 2 / 2, "0.316", "geometry.py:112")
lt(w_ + ":27", "arccos 0.316 < 1.250", acos(q("0.316")), "1.250", "geometry.py:113")
lt(w_ + ":27", "4pi/3+1.250 < 5.44", 4 * pi / 3 + q("1.250"), "5.44", "geometry.py:113")
lt(w_ + ":31", "Psi(5.44) < 3.14", Psi(q("5.44")), "3.14", "geometry.py:114")
lt(w_ + ":33", "0.5/sqrt(1-1.170^2/4) < cos 0.90", half / root(1 - q("1.170") ** 2 / 4), cos(q("0.90")), "geometry.py:114")
gt(w_ + ":33", "cos 1.82 > -0.25", cos(q("1.82")), "-0.25", "geometry.py:115")
lt(w_ + ":50", "A(.5,.5;.316)+2A(.5,z;.5)+2tau < 6.279", A(half, half, q("0.316")) + 2 * A(half, z98, half) + 2 * tau, "6.279", "geometry.py:116")
lt(w_ + ":50", "6.279 < T", q("6.279"), T, "geometry.py:116")
lt(w_ + ":51", "A(.5,z;.316)+A(.5,z;.5)+3tau < 6.266", A(half, z98, q("0.316")) + A(half, z98, half) + 3 * tau, "6.266", "geometry.py:117")
gt(w_ + ":53", "4tau+A(.5,.5;z) > 6.337", 4 * tau + A(half, half, z98), "6.337", "geometry.py:118")
gt(w_ + ":53", "6.337 > T", q("6.337"), T, "geometry.py:118")
lt("motion.tex:136", "A(.5,.5;1/3)+2A(.5,z;.5)+2tau < 6.256", A(half, half, third) + 2 * A(half, z98, half) + 2 * tau, "6.256")
lt("motion.tex:137", "A(.5,z;1/3)+A(.5,z;.5)+3tau < 6.244", A(half, z98, third) + A(half, z98, half) + 3 * tau, "6.244")
lt(w_ + ":67", "0.601/4 < T(1-cos(alpha-R))", q("0.601") / 4, cap(alpha - R))
for j, b, pr in zip(range(6, 12), ("1.753", "1.612", "1.441", "1.221", "0.909", "0.400"),
                    ("0.978", "0.973", "0.965", "0.950", "0.915", "0.761")):
    Gj = 2 * T - j * C0 + (3 * j - 6) * L
    val = r * r * Phi(Gj - 2 * q("0.601") - q("0.0842467"), alpha - R) / ((12 - j) * q(b))
    lt(w_ + ":78", "w=2 ratio at j=%d <= %s" % (j, pr), val, pr, strict=False)

# moments.tex:35 residual kernel, exact rationals
t_ = F("1.884")
aa, bb = F("0.116"), F("0.177")


def Kl(x):
    return 2 - (t_ / 2 + (1 - x) / t_) - aa - bb * (5 * x ** 3 - 3 * x) / 2


def dKl(x):
    return 1 / t_ - bb * (15 * x * x - 3) / 2


ml = "moments.tex:35"
gt(ml, "cubic lower bound at x=0 positive", Kl(F(0)), 0)
gt(ml, "cubic lower bound at x=1 positive", Kl(F(1)), 0)
lt(ml, "derivative negative at -0.78", dKl(F("-0.78")), 0)
gt(ml, "derivative positive at -0.77", dKl(F("-0.77")), 0)
gt(ml, "value at -0.775 > 0.000069", Kl(F("-0.775")), "0.000069")
lt(ml, "|derivative at -0.775| < 0.0011", abs(dKl(F("-0.775"))), "0.0011")
gt(ml, "tangent over the bracket: 0.000069-0.0011(0.005) > 0", F("0.000069") - F("0.0011") * F("0.005"), 0)

# ================================================================ finite transfer
tr = "transfer.tex"
gt(tr + ":19", "0.3491 > pi/9", q("0.3491"), pi / 9, "verify.py:74")
lt(tr + ":21", "2(5.322) < 2*3*27^(1/3)", 2 * F("5.322"), 18)
lt(tr + ":21", "2(5.322)/(3*63^(1/3)) < 1", (2 * F("5.322") / 3) ** 3, 63)
lt(tr + ":23", "14.137 < 9pi/2", q("14.137"), 9 * pi / 2, "verify.py:74")
lt(tr + ":55", "14.13716 < 9pi/2", q("14.13716"), 9 * pi / 2, "verify.py:74")
gt(tr + ":55", "0.349066 > pi/9", q("0.349066"), pi / 9, "verify.py:74")


def hcheck(loc, label, x, pr):
    h = F(pr)
    lt(loc, "rounding %s: x^2 <= h^3" % label, x * x, h ** 3, "verify.py:84 (recomputes h)", strict=False)
    lt(loc, "rounding %s: (h-1e-7)^3 < x^2" % label, (h - F(1, 10 ** 7)) ** 3, x * x, "verify.py:84 (recomputes h)")


for n_, pr in (("3", "0.4807499"), ("4", "0.3968503"), ("10.07", "0.2144439"), ("11.561", "0.1955854"), ("36", "0.0917203")):
    hcheck(tr + ":36", "n=" + n_, 1 / F(n_), pr)
for n_, pr in zip(("10.07", "10.093", "10.113", "10.146", "11.561", "11.573", "11.598", "11.628"),
                  ("0.2144439", "0.2141180", "0.2138356", "0.2133717", "0.1955854", "0.1954502", "0.1951692", "0.1948334")):
    hcheck("extraA.tex:294", "n=" + n_, 1 / F(n_), pr)

# rows of the finite comparison, from the printed local tables
SITE = {5: ("2.264", "14.059", "2.039", "13.296", "1.875", "12.536", "12.50"),
        6: ("2.028/2.0875", "12.333/12.498", "1.882", "11.873", "1.753", "11.255", "11.00"),
        7: ("1.848/1.909", "10.907/11.052", "1.729", "10.569", "1.612", "10.020", "9.50"),
        8: ("1.719/1.775", "9.710/9.820", "1.575", "9.372", "1.441", "8.837", "8.00"),
        9: ("1.620/1.676", "8.647/8.733", "1.459", "8.345", "1.221", "7.727", "6.50"),
        10: ("1.534", "7.654", "1.333", "7.381", "0.909", "6.695", "5.00"),
        11: ("1.407", "6.660", "1.079", "6.405", "0.400", "5.781", "3.50")}
LAG = {(0, 5): ("0.941", "4.73"), (0, 6): ("0.983/0.982", "4.92/4.79"), (0, 7): ("0.999/1.000", "5.82/5.65"),
       (0, 8): ("1.014/1.014", "6.33/6.14"), (1, 5): ("0.968", "5.27"), (1, 6): ("1.029", "5.51"), (1, 7): ("1.065", "6.22")}


def row(j, k, iota, u, high, c, d, lam):
    rec = SITE[j]
    m = 12 - j
    pick = lambda s: F(s.split("/")[iota if "/" in s else 0])
    b, U1, Kj = pick(rec[2 * k]), pick(rec[1 + 2 * k]), F(rec[6])
    U0 = F("5.372") if k <= 1 else F("4.914 5.063 5.184 5.275 5.275 5.335 5.335".split()[j - 5])
    top = F("0.98") if (k == 2 and j >= 6) else F(1)
    eta_ = F("0.90") if j == 11 else F("0.97")
    z = lam * (-iota if k == 0 else (F(5, 2) if (j == 5 or u <= eta_) else 2) if k == 1 else 2 * (Kj - (Kj - 2) * u / top))
    q0 = 2 * u - 1
    q1 = F(16, 9) * q0
    if high:
        Iv, Pv = (pick(s) for s in LAG[k, j])
        q1 = (8 * q0 - 4 * (Iv - Pv * (1 - u))) / 3
    S_ = F("39.716")
    r_ = F(16, 9)
    L_ = 2 * (U0 + (U1 - U0) * u - F("5.5395")) / m
    Bv = b * u + z / m - m * b * b * q0 / S_
    Jv = m * b * b * r_ * q1 / S_
    cL, cB, H_ = c * L_, c * Bv, F("0.3491") * d * d + c * Jv / d
    return cL, cB, H_


def icbrt(x, scale=10 ** 30):
    """Enclosure of the cube root of a nonnegative Fraction."""
    n = x.numerator * scale ** 3 // x.denominator
    lo, hi = 0, 1
    while hi ** 3 <= n:
        hi *= 2
    while hi - lo > 1:
        md = (lo + hi) // 2
        lo, hi = (md, hi) if md ** 3 <= n else (lo, md)
    return F(lo, scale), F(lo + 2, scale)


for loc, key, args, Lpr, x_lo, x_hi, gap in (
        (tr + ":43", "six without receipt, upper", (6, 0, 0, F(".9931"), 1), "11.8360497808", "26.39", "26.40", ".0000167"),
        (tr + ":43", "seven with one extra, upper", (7, 1, 0, F(1), 1), None, "58.61", "58.62", ".00219")):
    d_ = F("2.24818") if args[0] == 6 else F("2.201")
    cL, cB, H_ = row(*args, F("5.264"), d_, F(".17785") if args[0] == 6 else F(".1743"))
    H_ -= F(".000034")*d_**2
    M_q = F("14.13716")
    A_ = F("5.5395")
    x0 = A_ * H_ ** 3 / (M_q * cL ** 3 - cL * H_ ** 3)
    if Lpr:
        lt(loc, key + ": |calL - 11.8360497808| <= 5e-7", abs(cL - F(Lpr)), F(5, 10 ** 7), strict=False)
    gt(loc, key + ": 1/x0 > " + x_lo, 1 / x0, x_lo)
    lt(loc, key + ": 1/x0 < " + x_hi, 1 / x0, x_hi)
    root_ = icbrt(A_ * A_ * (M_q - H_ ** 3 / cL ** 2))
    gt(loc, key + ": interior gap cbrt(A^2(14.13716-H^3/L^2))-B > " + gap, (root_[0] - cB, root_[1] - cB), gap, "verify.py:88 (sign only)")

# cutoffs.tex printed signed gaps: 10^-72 root brackets


def atan_series(x, n=80):
    z = sum(F((-1) ** i, (2 * i + 1) * x ** (2 * i + 1)) for i in range(n))
    return z, z + F(1, (2 * n + 1) * x ** (2 * n + 1))


_a, _b = atan_series(5)
_c, _d = atan_series(239)
PL, PH = 16 * _a - 4 * _d, 16 * _b - 4 * _c


def nroot(x, n, scale=10 ** 60):
    v_ = x.numerator * scale ** n // x.denominator
    lo, hi = 0, 1
    while hi ** n <= v_:
        hi *= 2
    while hi - lo > 1:
        md = (lo + hi) // 2
        lo, hi = (md, hi) if md ** n <= v_ else (lo, md)
    return F(lo, scale), F(lo + 2, scale)


Acell = F("5.5395")


def permanent(j):
    """c independent L, B, J of the row (j,0,0), u=1, upper piece iff j=8."""
    c = F(1)
    cL, cB, H_ = row(j, 0, 0, F(1), 1 if j != 9 else 0, c, F(1), F("0.164"))
    return cL, cB, H_ - F("0.3491")


def mul_i(a, b):
    v_ = [x * y for x in a for y in b]
    return min(v_), max(v_)


def sub_i(a, b):
    return a[0] - b[1], a[1] - b[0]


def dstar(c, J_):
    lo, hi = c[0] * J_ / F("0.6982"), c[1] * J_ / F("0.6982")
    return min(F("1.75"),nroot(lo, 3)[0]), min(F("1.75"),nroot(hi, 3)[1])


def gap_iv(N, c, lbj, dc):
    L_, b_, J_ = lbj
    u_ = nroot(F(1, N), 9)
    t3 = mul_i(mul_i(u_, u_), u_)
    Aarg = (Acell + mul_i(c, (L_, L_))[0] * t3[0], Acell + mul_i(c, (L_, L_))[1] * t3[1])
    W = (nroot(9 * PL * Aarg[0] ** 2 / 2, 3)[0], nroot(9 * PH * Aarg[1] ** 2 / 2, 3)[1])
    d2 = mul_i(dc, dc)
    costs = (F(".3491")*d2[0]+c[0]*J_/dc[1], F(".3491")*d2[1]+c[1]*J_/dc[0])
    pen = mul_i(costs, mul_i(u_,u_))
    return sub_i(sub_i(W, mul_i(c, (b_, b_))), pen)


def Co():
    lo = nroot(9 * PL * F("5.5087") ** 2 / (2 * oldB ** 3), 3)[0]
    hi = nroot(9 * PH * F("5.5087") ** 2 / (2 * oldB ** 3), 3)[1]
    return lo, hi


def sci(m_, e):
    return F(m_) * F(10) ** e


ct = "cutoffs.tex"
CUT = [
    ("C_o", 7, 51244089, F("-9.78e-11"), F("6.99e-11"), 51243552, 731371, [51243552, 51243657, 51243762, 51243867, 51243972, 51244077], F("1.61e-8"), F("-8.22e-8")),
    ("5.30125", 7, 51246913, F("-5.67e-11"), F("1.11e-10"), 51246595, 731400, [51246595, 51246700, 51246805, 51246910], F("4.94e-8"), F("-4.88e-8")),
    ("5.31", 8, 809109306, F("-3.13e-12"), F("1.56e-12"), 809108871, 4610689, [809108871, 809109134], F("4.69e-9"), F("-1.34e-9")),
    ("5.32", 9, 454778427986, F("-2.23e-15"), F("5.34e-16"), 454778425937, 314614114, [454778425937], F("8.54e-12"), F("-2.55e-12")),
    ("5.321", 9, 1617596422475, F("-4.91e-16"), F("1.22e-16"), 1617596418173, 733229692, [1617596418173, 1617596421481], F("1.35e-12"), F("-8.87e-14")),
]
for idx, (nm, j, N, gm, gp, first, K0, blocks, above, below) in enumerate(CUT):
    c = Co() if nm == "C_o" else (F(nm), F(nm))
    lbj = permanent(j)
    dc = dstar(c, lbj[2])
    loc = "%s:%d" % (ct, 12 + idx)
    lt(loc, "c=%s: g_c(N0-1) < %s" % (nm, dec(gm)), gap_iv(N - 1, c, lbj, dc), gm, "verify.py:141 (sign only)")
    gt(loc, "c=%s: g_c(N0) > %s" % (nm, dec(gp)), gap_iv(N, c, lbj, dc), gp, "verify.py:141 (sign only)")

    def trial(l, K, dd):
        L_, b_, J_ = lbj
        n13 = nroot(F(1, l), 3)
        n29 = mul_i(nroot(F(1, l), 9), nroot(F(1, l), 9))
        n23 = mul_i(n13, n13)
        n89 = mul_i(mul_i(n29, n29), mul_i(n29, n29))
        arg = Acell + L_ * F(K, l)
        W = (nroot(9 * PL * arg ** 2 / 2, 3)[0], nroot(9 * PH * arg ** 2 / 2, 3)[1])
        v_ = sub_i(W, mul_i((K * b_, K * b_), n23))
        d2 = mul_i(dd, dd)
        v_ = sub_i(v_, mul_i((F("0.3491") * d2[0], F("0.3491") * d2[1]), n29))
        over = mul_i((K * J_, K * J_), (1 / dd[1], 1 / dd[0]))
        return sub_i(v_, mul_i(over, n89))

    loc = "%s:%d" % (ct, 43 + idx)
    for i, l in enumerate(blocks):
        gt(loc, "c=%s: block start %d gap above %s" % (nm, l, dec(above)), trial(l, K0 + i, dc), above, "verify.py:146 (sign only)")
    l = first - 1
    tc = nroot(F(K0 ** 3, l * l), 3)
    lt(loc, "c=%s: previous best gap below %s" % (nm, dec(below)), trial(l, K0, dstar(tc, lbj[2])), below, "verify.py:150 (sign only)")


# ================================================================ second batch: remaining tables and rows
# bearing lower bounds of the pole proof, printed in degrees
for (x, y, vv, deg) in ((half, half, half, 59), (Z, Z, half, 58), (half, Z, Z, 53), (Z, Z, P8, 82)):
    for i in (P8, x):
        for j_ in (P8, y):
            gt(pp + ":82", "bearing exceeds %d degrees (box corner)" % deg, A(i, j_, vv), deg * pi / 180, "geometry.py:58")
lt(pp + ":87", "arccos(-0.28) < 107 degrees", acos(q("-0.28")), 107 * pi / 180)
gt(pp + ":333", "shorter secant (E(z-.05,z,1/2)-E(z,z,1/2))/.05 > 0.46", (E(Z - q("0.05"), Z, half) - ep) / q("0.05"), "0.46", "geometry.py:49")

# face count combinations (links.tex:77-79), exact

# moving cap parameter table and band inequalities, both radii

# initial order kernels (assisted)


P15 = [F(1), F(1, 2)]
for n_ in range(1, 15):
    P15.append(((2 * n_ + 1) * F(1, 2) * P15[n_] - n_ * P15[n_ - 1]) / (n_ + 1))

# large order estimate

# small order floors (small.tex:52), exact
assert [6 * N - int(N * (N + F("40.825")) / F("16.066")) for N in range(8, 28)] == [24, 27, 29, 31, 33, 35, 37, 38, 40, 41, 43, 44, 45, 46, 46, 47, 48, 48, 48, 49]

# local tables used as bounds: volume endpoints, lag columns, multiple-extra areas


def pterm(f, mu, y, imp=False):
    if imp:
        z = 5 + ((f - T - gR / c0 * (y - T)) / Dl - 5) * Dl / ImpR.Dh(R)
    else:
        z = (f - T - bstar * (y - T)) / Delta(mu)
    return sa / c0 * (theta(alpha, mu) * z - T + y)


rh = q("16/9")
for j in range(5, 12):
    m = 12 - j
    rec = SITE[j]
    for k in range(3):
        for i, (bb_, vv_) in enumerate(zip(rec[2 * k].split("/"), rec[1 + 2 * k].split("/"))):
            M = m * q(bb_) / rh ** 2
            lab = "j=%d k=%d iota=%d" % (j, k, i)
            if k == 2:
                count = 8 + 4 * root(box(3))
                u_ = q("1.04 1.06 1.08 1.10 1.10 1.12 1.12".split()[j - 5])
                icpt = q("4.914 5.063 5.184 5.275 5.275 5.335 5.335".split()[j - 5])
                gj = 2 * T - j * cap(R) + (3 * j - 6) * L
                between("initial.tex:%d" % (6 + j), lab + ": K_j <= G_j/0.601 < K_j+0.25", rec[6], gj / q("0.601"), q(rec[6]) + q("0.25"), "geometry.py:206")
                fac = "0.98" if j >= 6 else "1"
                lt("winding.tex:63", lab + ": Phi(G_j-1.202...) < %s M (b=%s)" % (fac, bb_),
                   Phi(gj - q("1.202") - (q("0.0842467") if j >= 6 else 0), alpha - R), M * q(fac), "geometry.py:207")
            else:
                count = box(j + k)
                u_ = h98
                icpt = q("5.372")
            d_ = rh * rh - 1
            w_u = u_ * u_ - 1
            l_ = (d_ - w_u) / 2
            B2 = (d_ * root(d_) - w_u * root(w_u)) / 3
            J0 = (rh ** 3 - u_ ** 3) / 3
            J1 = (l_ + root(d_) * B2) / rh
            J2 = (root(d_) * l_ - B2) / rh
            base = pi / 3 * (4 * u_ ** 3 - count * (u_ - 1) ** 2 * (2 * u_ + 1)) + T * (J0 - J1)
            lt("initial.tex:%d" % (6 + j), lab + ": volume intercept below base", icpt, base, "geometry.py:214")
            lt("initial.tex:%d" % (6 + j), lab + ": U_1=%s below volume at M" % vv_, vv_, base + J1 * M + J2 * H(M), "geometry.py:214")
            if (k, j) not in LAG:
                continue
            v_lag = q({5: "2.40", 6: "1.94", 7: "1.56", 8: "1.30"}[j])
            Iv = LAG[k, j][0].split("/")
            Pv = LAG[k, j][1].split("/")
            Iv, Pv = Iv[i if len(Iv) > 1 else 0], Pv[i if len(Pv) > 1 else 0]
            ff = q(("7.392 6.331 5.3465 4.454" if not i else "7.392 6.432 5.448 4.541").split()[j - 5] if not k else "6.895 5.935 5.010".split()[j - 5])
            mu_ = mu1 if k else mu0
            imp = (j, k) == (6, 0)
            PM = pterm(ff, mu_, M, imp)
            P0_ = pterm(ff, mu_, box(0), imp)
            aa_ = q("0.116" if j > 5 else "0")
            bbb = q("0.177" if j > 5 else "0")
            x = cos(v_lag)
            Bvv = 2 * (1 - x) - 8 * sin(v_lag / 2) ** 3 / 3
            Cvv = v_lag * Bvv - 2 * (v_lag - sin(v_lag)) + 8 * (q("4/3") - 2 * cos(v_lag / 2) + 2 * cos(v_lag / 2) ** 3 / 3) / 3
            Gc = (1 - x * x) * (5 * x * x - 1) / 8
            BV = Bvv - aa_ * (1 - x) - bbb * Gc
            CV = Cvv - aa_ * (sin(v_lag) - v_lag * x) - bbb * (v_lag * Gc - (v_lag / 8 + sin(2 * v_lag) / 4 - 5 * sin(4 * v_lag) / 32) / 8)
            loc = "moments.tex:%d" % ({(0, 5): 18, (0, 6): 19, (0, 7): 20, (0, 8): 21, (1, 5): 22, (1, 6): 23, (1, 7): 24}[k, j])
            lt(loc, lab + ": I=%s below lag bound" % Iv, Iv, aa_ + T * (M * BV - PM * CV / pi) / M ** 2, "geometry.py:226")
            gt(loc, lab + ": P'=%s above lag bound" % Pv, Pv, 2 * aa_ + T * (2 * M * BV + (P0_ - PM) * CV / pi) / M ** 2, "geometry.py:227")

# transfer estimates over the 66 endpoint rows (lambda=0.164)


def all_rows(lam):
    for j in range(6, 12):
        for k in range(3):
            for i in range(len(SITE[j][2 * k].split("/"))):
                top = F("0.9931") if (j, k, i) == (6, 0, 0) else F("0.98") if k == 2 else F(1)
                split = (k, j) in LAG
                eta_ = F("0.90") if j == 11 else F("0.97")
                for high in range(1 + split):
                    lo_ = F("0.94") if high else F(0)
                    hi_ = F("0.94") if split and not high else top
                    ends = [lo_, hi_] + ([eta_] if k == 1 and lo_ < eta_ < hi_ else [])
                    for u_ in ends:
                        L_, B_, H_ = row(j, k, i, u_, high, F(1), F(1), lam)
                        yield L_, B_, H_ - F("0.3491"), (j, k, i, u_, high)


R66 = list(all_rows(F("0.164")))
assert len(R66) == 66
Bstar = F("1.62") - 3 * F("1.62") ** 2 / F("39.716")
gt("transfer.tex:65", "min L > -0.410", min(x[0] for x in R66), "-0.410", "complete.py:11")
lt("transfer.tex:65", "max L < 2.33", max(x[0] for x in R66), "2.33", "complete.py:11")
gt("transfer.tex:65", "min J > -2.081", min(x[2] for x in R66), "-2.081", "complete.py:11")
lt("transfer.tex:65", "max J < 1.831", max(x[2] for x in R66), "1.831", "complete.py:11")
lt("transfer.tex:65", "max B <= B*", max(x[1] for x in R66), Bstar, "complete.py:11", strict=False)
cm, cp = F("5.264"), F("5.325")
g_ = F("0.3491")
for L_, B_, J_, key in R66:
    if B_ == max(x[1] for x in R66):
        lt("transfer.tex:67", "0.912 C L/4 < 2.52", F("0.912") * cp * L_ / 4, "2.52", "complete.py:13")
        gt("transfer.tex:67", "min over d of 0.3491d^2+CJ/d > 2.88 (cubed)", 27 * g_ * (cm * J_) ** 2, 4 * F("2.88") ** 3, "complete.py:13")
    if key[:3] == (6, 0, 1) and key[3] == 1 and key[4]:
        W_hi = icbrt(9 * PH * (F("5.5395") + cm * L_ / 64) ** 2 / 2)[1]
        lt("transfer.tex:73", "gap at n=64 < -0.0015", W_hi - cm * B_ - (g_ * F("1.75") ** 2 + cm * J_ / F("1.75")) / 16, "-0.0015", "complete.py:16")
    if key[3] == 0:
        lt("cutoffs.tex:21", "u=0: B < 1.153", B_, "1.153", "complete.py:18")
    elif key[0] == 11:
        lt("cutoffs.tex:21", "j=11: B < 1.38", B_, "1.38", "complete.py:20")
        lt("cutoffs.tex:21", "j=11: J < 0.16", J_, "0.16", "complete.py:20")
lt("transfer.tex:69", "0.90 < W' (cubed, largest argument)", F("0.90") ** 3, 4 * PL / (3 * (F("5.5395") + cp * F("2.33") / 64)), "complete.py:6")
gt("transfer.tex:69", "0.94 > W' (cubed, smallest argument)", F("0.94") ** 3, 4 * PH / (3 * (F("5.5395") - cp * F("0.410") / 64)), "complete.py:7")
gt("cutoffs.tex:25", "0.912 > W'(A) (cubed)", F("0.912") ** 3, 4 * PH / (3 * F("5.5395")), "complete.py:8")
lt("transfer.tex:70", "|n d_nG| bound < 0.6", F("0.94") * cp * F("2.33") / 64 + F(2, 3) * (g_ * F("1.75") ** 2 + cp * F("2.081") / F("1.68")) / 16, "0.6", "complete.py:9")
for dd_, qq_, l_, t0, e_ in (("1.75", "2.8", "7", "0.25", "0.00092"), ("1.684", "2.10", "6.8", "0.1", "0.000129"), ("1.684", "2.09", "3.8", "0.25", "0.0018")):
    dd_, qq_, l_, t0 = map(F, (dd_, qq_, l_, t0))
    worst = min(cm * (Bstar - B_) + (qq_ * Bstar - g_ * dd_ ** 2 - max(cm * J_, cp * J_) / dd_) * t0 ** 2
                + (min(F("0.90") * cm * L_, F("0.94") * cp * L_) - l_ * Bstar) * t0 ** 3 for L_, B_, J_, key in R66)
    gt("transfer.tex:79", "closed lower estimate at t0 exceeds %s" % e_, worst, e_, "verify.py:120")
# 'Other' column of the cutoff table
oc = Co()
for idx, (nm, j, dl_, tp, e_) in enumerate([('C_o', 7, '1.7500', '0.1392', '.00020'), ('5.30125', 7, '1.7500', '0.1392', '.00020'), ('5.31', 8, '1.7424', '0.10239', '.00015'), ('5.32', 9, '1.6838', '0.0507', '.0014'), ('5.321', 9, '1.6839', '0.0441', '.0015')]):
    cl, ch = oc if nm == "C_o" else (F(nm), F(nm))
    dl_, tp = F(dl_), F(tp)
    dh = min(F("1.75"),dl_ + F("0.0001"))
    J_sel = [x for x in R66 if x[3] == (j, 0, 0, 1, int(j != 9))][0][2]
    if j == 7:
        gt("cutoffs.tex:%d" % (12+idx), "unconstrained optimum exceeds 1.75",cl*J_sel/(2*g_),dh**3)
    else: between("cutoffs.tex:%d" % (12 + idx), "c=%s: d_-^3 < cJ/0.6982 < (d_-+.0001)^3" % nm, dl_ ** 3, cl * J_sel / (2 * g_), dh ** 3, "complete.py:32")
    worst = None
    for L_, B_, J_, key in R66:
        if key[3] and key[0]!=11:
            gt("cutoffs.tex:23","derivative test %s %s"%(nm,key),2*(g_*dl_**2/cp+J_/dh),3*F(".912")*tp*L_)
        if key[3] and key[0] != 11 and key != (j, 0, 0, 1, int(j != 9)):
            val = icbrt(9 * PL * (F("5.5395") + cl * L_ * tp ** 3) ** 2 / 2)[0] - max(ch * B_, cl * B_) - (g_ * dh ** 2 + ch * J_ / dl_) * tp ** 2
            worst = val if worst is None else min(worst, val)
    gt("cutoffs.tex:%d" % (12 + idx), "c=%s: other rows exceed %s" % (nm, e_), worst, e_, "complete.py:35")

# ---------------------------------------------------------------- report
bad = [x for x in ROWS if x["state"] != "PASS"]
thin = [x for x in ROWS if x["thin"]]
for x in (ROWS if "--all" in sys.argv else thin):
    print(x["state"], x["loc"], "|", x["text"], "| margin", dec(x["margin"]))
print("%s %d printed inequalities, %d with a thin margin, %d false or undecided" % ("FAIL" if bad else "PASS", len(ROWS), len(thin), len(bad)))
sys.exit(1 if bad else 0)
