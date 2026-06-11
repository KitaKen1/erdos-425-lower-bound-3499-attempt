# Generate exact-rational witnesses for the Lean proof of  C12 > 3.499.
#
# For each band we need:
#   lam : rational lower bound of log(x)   (x = d*b for "mid", d/c for "top")
#         certified in Lean via  exp(lam) <= S_10(lam) + E_10(lam) <= x
#         (Real.exp_bound' with n = 10), so lam must satisfy the EXACT
#         rational inequality  S_10(lam) + E_10(lam) <= x.
#   s   : rational lower bound of sqrt(2/(P+D)) certified via s^2*(P+D) <= 2.
# For the tail:  t with t^2 <= 8*m,  m = a0*(2 - a0*B12).
#
# Final check (exact rational):  t + sum_i s_i*(P_i^2 + 2*j_i) > 3.499
# where j_i = (b-a)*(1/b - c) + lam_i - a*(d - 1/b)   (mid)
#             lam_i - a*(d - c)                        (top)
#
# Emits Lean `have` blocks to 04_coeff_lean_blocks.txt.

from fractions import Fraction as F
from math import isqrt
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
mod = {}
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "01_interval_c12.py")).read().split('def main')[0], mod)
log_bounds, sqrt_bounds, BANDS, parse = mod['log_bounds'], mod['sqrt_bounds'], mod['BANDS'], mod['parse']

N_TAYLOR = 10
FACT = [1]
for i in range(1, N_TAYLOR + 1):
    FACT.append(FACT[-1] * i)
ERR_COEF = F(N_TAYLOR + 1, FACT[N_TAYLOR] * N_TAYLOR)   # 11/(10!*10)

def taylor_upper(lam: F) -> F:
    """S_10(lam) + lam^10 * 11/(10!*10)  -- exact upper bound for exp(lam)"""
    S = F(0)
    for m in range(N_TAYLOR):
        S += lam ** m / FACT[m]
    return S + lam ** N_TAYLOR * ERR_COEF

def pick_lambda(x: F) -> F:
    """largest lam (denominator 1e9) with taylor_upper(lam) <= x, lam <= log x"""
    lo, hi = log_bounds(x)
    lam = F(int(lo * 10**9), 10**9)
    while taylor_upper(lam) > x:
        lam -= F(1, 10**9)
    assert lam <= lo, "lambda must stay below log x"
    assert 0 <= lam <= 1
    return lam

def pick_sqrt(c: F) -> F:
    """largest s (denominator 1e9) with s^2 * c <= 2  (s <= sqrt(2/c))"""
    lo, hi = sqrt_bounds(F(2) / c)
    s = F(int(lo * 10**9), 10**9)
    while s * s * c > 2:
        s -= F(1, 10**9)
    assert s >= 0
    return s

def fmt(x: F) -> str:
    """Lean-friendly exact decimal literal (witnesses have denominator | 10^9)"""
    for e in range(13):
        scaled = x * 10 ** e
        if scaled.denominator == 1:
            num = scaled.numerator
            s = str(num)
            if e == 0:
                return s
            if len(s) <= e:
                s = "0" * (e - len(s) + 1) + s
            return s[:-e] + "." + s[-e:]
    raise AssertionError(f"non-decimal witness {x}")

bands = []
for name, a_s, b_s, c_s, d_s, case in BANDS:
    a, b, c, d = parse(a_s), parse(b_s), parse(c_s), parse(d_s)
    P, D = b - a, d - c
    x = d * b if case == "mid" else d / c
    lam = pick_lambda(x)
    s = pick_sqrt(P + D)
    if case == "mid":
        j = (b - a) * (F(1) / b - c) + lam - a * (d - F(1) / b)
    else:
        j = lam - a * (d - c)
    val = s * (P * P + 2 * j)
    bands.append(dict(name=name, a=a, b=b, c=c, d=d, case=case, x=x,
                      lam=lam, s=s, j=j, val=val,
                      a_s=a_s, b_s=b_s, c_s=c_s, d_s=d_s))
    assert taylor_upper(lam) <= x
    assert s * s * (P + D) <= 2

# tail
a0, Bm = parse(BANDS[0][1]), parse(BANDS[0][4])
m = a0 * (2 - a0 * Bm)
tlo, thi = sqrt_bounds(8 * m)
t = F(int(tlo * 10**9), 10**9)
while t * t > 8 * m:
    t -= F(1, 10**9)

total = t + sum(bd["val"] for bd in bands)
print("exact certified total >", float(total))
assert total > F("3.499"), f"FAILED: total = {total}"
margin = total - F("3.499")
print(f"margin over 3.499: {float(margin):.3e}")

# ---- emit the complete Lean file ----------------------------------------
gdefs = []
proof = []
jexprs = []
proof.append(f"  -- tail: t = {fmt(t)},  t² ≤ 8·a₀(2-a₀B₁₂)")
proof.append(f"  have htail : ({fmt(t)} : ℝ) ≤ layeredTail {BANDS[0][1]} {BANDS[0][4]} := by")
proof.append(f"    apply tail_lower (by norm_num) (by norm_num)")
proof.append(f"    norm_num")
for i, bd in enumerate(bands):
    a_s, b_s, c_s, d_s = bd["a_s"], bd["b_s"], bd["c_s"], bd["d_s"]
    lam, s = fmt(bd["lam"]), fmt(bd["s"])
    if bd["case"] == "mid":
        xexpr = f"(({d_s} : ℝ) * {b_s})"
        jexpr = f"(({b_s} : ℝ) - {a_s}) * (1/{b_s} - {c_s}) + {lam} - {a_s} * ({d_s} - 1/{b_s})"
        Jexpr = f"bandJmid {a_s} {b_s} {c_s} {d_s}"
        jlemma = "bandJmid_lower"
    else:
        xexpr = f"(({d_s} : ℝ) / {c_s})"
        jexpr = f"({lam} : ℝ) - {a_s} * ({d_s} - {c_s})"
        Jexpr = f"bandJtop {a_s} {b_s} {c_s} {d_s}"
        jlemma = "bandJtop_lower"
    gdefs.append(f"bandG {a_s} {b_s} {c_s} {d_s} ({Jexpr})")
    gterm = f"({s} : ℝ) * ((({b_s} : ℝ) - {a_s}) ^ 2 + 2 * ({jexpr}))"
    jexprs.append(gterm)
    proof.append(f"  -- {bd['name']}: λ = {lam}, s = {s}")
    proof.append(f"  have hlog{i} : ({lam} : ℝ) ≤ Real.log {xexpr} := by")
    proof.append(f"    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)")
    proof.append(f"    simp only [Finset.sum_range_succ, Finset.sum_range_zero]")
    proof.append(f"    norm_num [Nat.factorial]")
    proof.append(f"  have hJ{i} : ({jexpr} : ℝ) ≤ {Jexpr} := {jlemma} hlog{i}")
    proof.append(f"  have hG{i} : {gterm} ≤")
    proof.append(f"      bandG {a_s} {b_s} {c_s} {d_s} ({Jexpr}) :=")
    proof.append(f"    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ{i} (by norm_num)")

proof.append(f"  -- exact rational total: {float(total):.15f} > 3.499")
proof.append(f"  have hnum : (3.499 : ℝ) <")
proof.append(f"      ({fmt(t)} : ℝ)")
for ge in jexprs:
    proof.append(f"      + {ge}")
proof.append(f"      := by norm_num")
proof.append(f"  unfold C12")
proof.append(f"  linarith [htail, " + ", ".join(f"hG{i}" for i in range(12)) + ", hnum]")

c12_body = "  layeredTail 2.198e-8 15190000\n  + " + "\n  + ".join(gdefs)

header = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "04_lean_header.txt")).read()

lean = header.replace("<<C12BODY>>", c12_body).replace("<<PROOF>>", "\n".join(proof))
out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Erdos425", "Coefficient.lean")
with open(out_path, "w") as f:
    f.write(lean)
print("emitted", os.path.abspath(out_path))
print("band values:", [float(bd['val']) for bd in bands])
