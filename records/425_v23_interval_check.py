# Recompute the v23 interval certificate for the 12-band polarity cascade.
# Uses mpmath interval arithmetic.  This is a numerical interval certificate,
# not a Lean proof; for a paper proof one can replace the logarithm intervals
# by rational bounds.
#
# AI Usage Disclosure:
# The solution and code were developed with assistance from Codex 5.5 using
# xhigh reasoning and ChatGPT 5.5 Pro.
#
# References:
# [Reference 1] Erdos Problems forum, thread 425:
# https://www.erdosproblems.com/forum/thread/425
# [Reference 2] Woett, 17:01 on 17 May 2026, in the same thread:
# https://www.erdosproblems.com/forum/thread/425

import mpmath as mp
import csv, json

mp.iv.dps = 80

def iv(s):
    return mp.iv.mpf([str(s), str(s)])

def interval_to_str(x):
    return (mp.nstr(x.a, 90), mp.nstr(x.b, 90))

def G_band(a_s, b_s, c_s, d_s, case):
    a, b, c, d = iv(a_s), iv(b_s), iv(c_s), iv(d_s)
    P = b - a
    D = d - c
    invb = 1 / b
    if case == "mid":  # c < 1/b < d <= 1/a
        J = (b - a) * (invb - c) + mp.iv.log(d / invb) - a * (d - invb)
    elif case == "top":  # 1/b <= c < d <= 1/a
        J = mp.iv.log(d / c) - a * (d - c)
    else:
        raise ValueError(case)
    val = mp.iv.sqrt(2) / mp.iv.sqrt(P + D) * (P**2 + 2 * J)
    return val, J

bands = [
    ("band_0",  "2.198e-8", "1.183e-7", "3076000", "15190000", "mid"),
    ("band_1",  "1.183e-7", "5.521e-7", "689800", "3076000", "mid"),
    ("band_2",  "5.521e-7", "2.395e-6", "162600", "689800", "mid"),
    ("band_3",  "2.395e-6", "1.002e-5", "39290", "162600", "mid"),
    ("band_4",  "1.002e-5", "4.120e-5", "9609", "39290", "mid"),
    ("band_5",  "4.120e-5", "1.679e-4", "2365", "9609", "mid"),
    ("band_6",  "1.679e-4", "6.811e-4", "583.6", "2365", "mid"),
    ("band_7",  "6.811e-4", "2.757e-3", "144.3", "583.6", "mid"),
    ("band_8",  "2.757e-3", "1.115e-2", "35.69", "144.3", "mid"),
    ("band_9",  "1.115e-2", "4.509e-2", "8.838", "35.69", "mid"),
    ("band_10", "4.509e-2", "1.837e-1", "2.221", "8.838", "mid"),
    ("band_11", "1.837e-1", "1", "1", "2.221", "top"),
]

rows = []
total = mp.iv.mpf([0, 0])
a0, Bm = iv("2.198e-8"), iv("15190000")
tail = 2 * mp.iv.sqrt(2) * mp.iv.sqrt(a0 * (2 - a0 * Bm))
total += tail
lo, hi = interval_to_str(tail)
rows.append({"piece":"layered_tail", "lower":lo, "upper":hi,
             "case":"2sqrt2 sqrt(a0(2-a0 Bm))"})

for name, a, b, c, d, case in bands:
    val, J = G_band(a, b, c, d, case)
    total += val
    lo, hi = interval_to_str(val)
    jlo, jhi = interval_to_str(J)
    rows.append({"piece":name, "a":a, "b":b, "c":c, "d":d,
                 "J_lower":jlo, "J_upper":jhi,
                 "lower":lo, "upper":hi, "case":case})

lo, hi = interval_to_str(total)
rows.append({"piece":"total", "lower":lo, "upper":hi, "case":"sum"})

if __name__ == "__main__":
    print("total interval:", lo, hi)
    with open("425_v23_interval_certificate_iv.csv", "w", newline="") as f:
        fieldnames = ["piece", "a", "b", "c", "d", "J_lower", "J_upper", "lower", "upper", "case"]
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        for row in rows:
            w.writerow(row)
    with open("425_v23_interval_certificate_iv.json", "w") as f:
        json.dump(rows, f, indent=2)
