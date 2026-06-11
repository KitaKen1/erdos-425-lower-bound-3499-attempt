# Rigorous re-computation of the 12-band coefficient C12 with exact rational
# interval arithmetic (pure Python, fractions only -- no mpmath, no floats in
# the certified path).
#
# Formula (from the 3499 attempt, records/425_v23_interval_check.py):
#   For a band (a,b;c,d):  P = b-a, D = d-c
#     mid case (c < 1/b < d):  J = (b-a)*(1/b - c) + log(d*b) - a*(d - 1/b)
#     top case (1/b <= c):     J = log(d/c) - a*(d - c)
#   G = sqrt(2)/sqrt(P+D) * (P^2 + 2*J)
#   tail = 2*sqrt(2)*sqrt(a0*(2 - a0*B12))
#   C12 = tail + sum of the 12 band G values
#
# Rigorous bounds used:
#   log x for rational x>1:  t=(x-1)/(x+1), log x = 2*atanh(t)
#     lower bound: 2*sum_{j<=k} t^(2j+1)/(2j+1)             (all terms positive)
#     upper bound: lower + 2*t^(2k+3)/((2k+3)*(1-t^2))      (geometric tail)
#   sqrt x for rational x>0: isqrt-based dyadic bounds r,s with r^2<=x<=s^2.
#
# Every operation is monotone-tracked, so [lo,hi] encloses the true value.

from fractions import Fraction as F
from math import isqrt
import json, os

PREC_LOG_TERMS = 40          # atanh series terms
PREC_SQRT_BITS = 220         # dyadic sqrt precision


def log_bounds(x: F):
    """rigorous [lo,hi] for log(x), x>1 rational"""
    assert x > 1
    t = (x - 1) / (x + 1)
    s = F(0)
    tp = t            # t^(2j+1)
    t2 = t * t
    for j in range(PREC_LOG_TERMS):
        s += tp / (2 * j + 1)
        tp *= t2
    lo = 2 * s
    # tail: sum_{j>k} t^(2j+1)/(2j+1) <= t^(2k+3)/((2k+3)(1-t^2))
    k = PREC_LOG_TERMS - 1
    tail = tp / ((2 * k + 3) * (1 - t2))   # tp == t^(2k+3) here
    hi = lo + 2 * tail
    return lo, hi


def sqrt_bounds(x: F):
    """rigorous [lo,hi] for sqrt(x), x>=0 rational"""
    assert x >= 0
    if x == 0:
        return F(0), F(0)
    # scale to integer: x = num/den ; sqrt(x) = sqrt(num*den)/den
    n = x.numerator * x.denominator
    den = x.denominator
    # dyadic: sqrt(n) ~ isqrt(n * 4^B) / 2^B
    B = PREC_SQRT_BITS
    m = n << (2 * B)
    r = isqrt(m)            # r^2 <= m < (r+1)^2
    lo = F(r, 1 << B) / den
    hi = F(r + 1, 1 << B) / den
    assert lo * lo <= x <= hi * hi
    return lo, hi


class IV:
    """closed rational interval"""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi if hi is not None else lo)
        assert self.lo <= self.hi

    def __add__(s, o):
        o = IV.of(o); return IV(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__

    def __sub__(s, o):
        o = IV.of(o); return IV(s.lo - o.hi, s.hi - o.lo)

    def __mul__(s, o):
        o = IV.of(o)
        c = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]
        return IV(min(c), max(c))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = IV.of(o)
        assert o.lo > 0 or o.hi < 0
        c = [s.lo/o.lo, s.lo/o.hi, s.hi/o.lo, s.hi/o.hi]
        return IV(min(c), max(c))

    @staticmethod
    def of(v):
        return v if isinstance(v, IV) else IV(v)

    @staticmethod
    def log(x):
        x = IV.of(x)
        lo, _ = log_bounds(x.lo) if x.lo > 1 else (F(0), F(0))
        assert x.lo > 1
        _, hi = log_bounds(x.hi)
        return IV(lo, hi)

    @staticmethod
    def sqrt(x):
        x = IV.of(x)
        lo, _ = sqrt_bounds(x.lo)
        _, hi = sqrt_bounds(x.hi)
        return IV(lo, hi)

    def __repr__(self):
        w = float(self.hi - self.lo)
        return f"[{float(self.lo):.18f}, {float(self.hi):.18f}] (w={w:.2e})"


def parse(s: str) -> F:
    return F(s)   # Fraction parses decimal strings exactly


BANDS = [
    ("band_0",  "2.198e-8", "1.183e-7", "3076000", "15190000", "mid"),
    ("band_1",  "1.183e-7", "5.521e-7", "689800",  "3076000",  "mid"),
    ("band_2",  "5.521e-7", "2.395e-6", "162600",  "689800",   "mid"),
    ("band_3",  "2.395e-6", "1.002e-5", "39290",   "162600",   "mid"),
    ("band_4",  "1.002e-5", "4.120e-5", "9609",    "39290",    "mid"),
    ("band_5",  "4.120e-5", "1.679e-4", "2365",    "9609",     "mid"),
    ("band_6",  "1.679e-4", "6.811e-4", "583.6",   "2365",     "mid"),
    ("band_7",  "6.811e-4", "2.757e-3", "144.3",   "583.6",    "mid"),
    ("band_8",  "2.757e-3", "1.115e-2", "35.69",   "144.3",    "mid"),
    ("band_9",  "1.115e-2", "4.509e-2", "8.838",   "35.69",    "mid"),
    ("band_10", "4.509e-2", "1.837e-1", "2.221",   "8.838",    "mid"),
    ("band_11", "1.837e-1", "1",        "1",       "2.221",    "top"),
]


def band_G(a, b, c, d, case):
    P, D = b - a, d - c
    if case == "mid":
        invb = F(1) / b
        assert c < invb < d, "mid case window violated"
        J = IV.of((b - a) * (invb - c)) + IV.log(IV.of(d * b)) - IV.of(a * (d - invb))
    elif case == "top":
        assert F(1) / b <= c
        J = IV.log(IV.of(d / c)) - IV.of(a * (d - c))
    G = IV.sqrt(IV.of(F(2))) / IV.sqrt(IV.of(P + D)) * (IV.of(P * P) + 2 * J)
    return G, J


def main():
    rows = []
    a0, Bm = parse(BANDS[0][1]), parse(BANDS[0][4])
    inner = a0 * (2 - a0 * Bm)
    tail = 2 * IV.sqrt(IV.of(F(2))) * IV.sqrt(IV.of(inner))
    print(f"tail safety a0*B12 = {float(a0*Bm):.6f} (< 2/3 required: {a0*Bm < F(2,3)})")
    total = tail
    rows.append(("layered_tail", tail))
    print("layered_tail", tail)

    # band window sanity: cutoff chains
    avals = [parse(b[1]) for b in BANDS] + [parse(BANDS[-1][2])]
    cvals = [parse(b[3]) for b in BANDS] + [parse(BANDS[-1][4])]
    assert all(avals[i] < avals[i+1] for i in range(len(avals)-1)), "actual cutoffs not increasing"
    # high cutoffs: band j high interval (c_j, d_j], d_{j+1} should equal c_j of previous band
    for j in range(len(BANDS) - 1):
        dj_next = parse(BANDS[j+1][4])
        cj = parse(BANDS[j][3])
        assert dj_next == cj, f"high chain break at band {j}: {dj_next} != {cj}"
    print("cutoff chains: OK (actual increasing, high contiguous)")

    for name, a, b, c, d, case in BANDS:
        G, J = band_G(parse(a), parse(b), parse(c), parse(d), case)
        total = total + G
        rows.append((name, G))
        print(f"{name:12s} J={J}  G={G}")

    print()
    print("C12 total:", total)
    print(f"C12 > 3.499        : {total.lo > F('3.499')}")
    print(f"C12 > 3.4990177880 : {total.lo > F('3.4990177880')}")
    recorded = F("3.49901778803539870460")
    print(f"recorded 3.49901778803539870460 in interval: {total.lo <= recorded <= total.hi}")

    out = {
        "rows": [(n, str(g.lo), str(g.hi)) for n, g in rows],
        "total_lo": str(total.lo), "total_hi": str(total.hi),
        "total_lo_float": float(total.lo), "total_hi_float": float(total.hi),
    }
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "01_interval_c12_result.json"), "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
