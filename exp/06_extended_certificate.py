# Replace the layered tail by 8 explicit cascade bands and produce the
# fully uniform 20-band certificate  C20 > 3.499  as Lean (CoefficientExt.lean).
#
# Tail band l (l = 1..8):  actual (t_l, t_{l-1}],  high (1/t_{l-2}, 1/t_{l-1}]
# (with the l=1 high window starting at B12).  We rationalize the optimized
# cutoffs as t_l := 1/N_l with integers N_l, so every endpoint is an exact
# rational and  d = 1/b  exactly: the log term of bandJmid vanishes
# (log(d*b) = log 1 = 0), certified in Lean with lambda = 0.
#
# All inequalities are pre-verified in exact rational arithmetic here.

from fractions import Fraction as F
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
mod = {}
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
    "01_interval_c12.py")).read().split('def main')[0], mod)
log_bounds, sqrt_bounds, BANDS, parse, IV = (mod['log_bounds'], mod['sqrt_bounds'],
    mod['BANDS'], mod['parse'], mod['IV'])

N_TAYLOR = 10
FACT = [1]
for i in range(1, N_TAYLOR + 1):
    FACT.append(FACT[-1] * i)
ERR_COEF = F(N_TAYLOR + 1, FACT[N_TAYLOR] * N_TAYLOR)

def taylor_upper(lam):
    S = F(0)
    for m in range(N_TAYLOR):
        S += lam ** m / FACT[m]
    return S + lam ** N_TAYLOR * ERR_COEF

def pick_lambda(x):
    if x == 1:
        return F(0)
    lo, hi = log_bounds(x)
    lam = F(int(lo * 10**9), 10**9)
    while taylor_upper(lam) > x:
        lam -= F(1, 10**9)
    assert 0 <= lam <= 1 and lam <= lo
    return lam

def pick_sqrt(c):
    lo, hi = sqrt_bounds(F(2) / c)
    s = F(int(lo * 10**9), 10**9)
    while s * s * c > 2:
        s -= F(1, 10**9)
    assert s >= 0
    return s

def fmt_dec(x: F) -> str:
    for e in range(13):
        scaled = x * 10 ** e
        if scaled.denominator == 1:
            s = str(scaled.numerator)
            if e == 0:
                return s
            if len(s) <= e:
                s = "0" * (e - len(s) + 1) + s
            return s[:-e] + "." + s[-e:]
    return f"({x.numerator}/{x.denominator})"

def fmt(x: F) -> str:
    try:
        return fmt_dec(x)
    except AssertionError:
        return f"({x.numerator}/{x.denominator})"

# ---- the 8 tail cutoffs (from exp/05 optimization, rationalized) ----------
t_floats = [7.3471e-09, 2.4503e-09, 8.1349e-10, 2.5422e-10,
            7.3239e-11, 1.8310e-11, 3.1257e-12, 3.0e-13]
Ns = [round(1 / t) for t in t_floats]
t0 = parse("2.198e-8")
B12 = parse("15190000")
ts = [t0] + [F(1, N) for N in Ns]
assert all(ts[i] > ts[i+1] for i in range(len(ts)-1))

tail_bands = []
for l in range(1, 9):
    a, b = ts[l], ts[l - 1]
    c = B12 if l == 1 else F(1) / ts[l - 2]
    d = F(1) / ts[l - 1]
    assert c < d, f"layer {l}: empty high window"
    assert d * b == 1, "d must equal 1/b exactly"
    tail_bands.append((f"tail_{l}", a, b, c, d))

# ---- exact values of all 20 bands -----------------------------------------
def G_interval(a, b, c, d, case):
    P, D = b - a, d - c
    invb = F(1) / b
    if case == "mid":
        J = IV.of((b - a) * (invb - c)) + IV.log(IV.of(d * b)) - IV.of(a * (d - invb))
    elif case == "top":
        J = IV.log(IV.of(d / c)) - IV.of(a * (d - c))
    else:  # rect: d == 1/b exactly
        J = IV.of((b - a) * (invb - c))
    return IV.sqrt(IV.of(F(2))) / IV.sqrt(IV.of(P + D)) * (IV.of(P * P) + 2 * J)

total = IV.of(F(0))
all_bands = []
for name, a_s, b_s, c_s, d_s, case in BANDS:
    a, b, c, d = parse(a_s), parse(b_s), parse(c_s), parse(d_s)
    g = G_interval(a, b, c, d, case)
    total = total + g
    all_bands.append((name, a, b, c, d, case, g))
for name, a, b, c, d in tail_bands:
    g = G_interval(a, b, c, d, "rect")
    total = total + g
    all_bands.append((name, a, b, c, d, "rect", g))

print(f"C20 in [{float(total.lo):.12f}, {float(total.hi):.12f}]")
assert total.lo > F("3.499"), "C20 must exceed 3.499"
print(f"margin over 3.499: {float(total.lo - F('3.499')):.3e}")

# ---- witnesses & Lean emission --------------------------------------------
gdefs, proof, gterms = [], [], []
for i, (name, a, b, c, d, case, g) in enumerate(all_bands):
    P, D = b - a, d - c
    a_s, b_s, c_s, d_s = fmt(a), fmt(b), fmt(c), fmt(d)
    s = pick_sqrt(P + D)
    if case == "top":
        x = d / c
        lam = pick_lambda(x)
        xexpr = f"(({d_s} : ℝ) / {c_s})"
        jexpr = f"({fmt(lam)} : ℝ) - {a_s} * ({d_s} - {c_s})"
        Jexpr = f"bandJtop {a_s} {b_s} {c_s} {d_s}"
        jlemma = "bandJtop_lower"
    else:  # mid and rect both use bandJmid
        x = d * b
        lam = pick_lambda(x)
        xexpr = f"(({d_s} : ℝ) * {b_s})"
        jexpr = f"(({b_s} : ℝ) - {a_s}) * (1/{b_s} - {c_s}) + {fmt(lam)} - {a_s} * ({d_s} - 1/{b_s})"
        Jexpr = f"bandJmid {a_s} {b_s} {c_s} {d_s}"
        jlemma = "bandJmid_lower"
    assert taylor_upper(lam) <= x and s * s * (P + D) <= 2
    gdefs.append(f"bandG {a_s} {b_s} {c_s} {d_s} ({Jexpr})")
    if case == "top":
        jv = lam - a * (d - c)
    else:
        jv = (b - a) * (F(1)/b - c) + lam - a * (d - F(1)/b)
    gterms.append((f"({fmt(s)} : ℝ) * ((({b_s} : ℝ) - {a_s}) ^ 2 + 2 * ({jexpr}))",
                   s * (P * P + 2 * jv)))
    proof.append(f"  -- {name}: λ = {fmt(lam)}, s = {fmt(s)}")
    proof.append(f"  have hlog{i} : ({fmt(lam)} : ℝ) ≤ Real.log {xexpr} := by")
    proof.append(f"    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)")
    proof.append(f"    simp only [Finset.sum_range_succ, Finset.sum_range_zero]")
    proof.append(f"    norm_num [Nat.factorial]")
    proof.append(f"  have hJ{i} : ({jexpr} : ℝ) ≤ {Jexpr} := {jlemma} hlog{i}")
    proof.append(f"  have hG{i} : {gterms[i][0]} ≤")
    proof.append(f"      bandG {a_s} {b_s} {c_s} {d_s} ({Jexpr}) :=")
    proof.append(f"    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ{i} (by norm_num)")

cert_total = sum(v for _, v in gterms)
print(f"witness certified total: {float(cert_total):.12f}")
assert cert_total > F("3.499")

proof.append(f"  -- exact rational total: {float(cert_total):.12f} > 3.499")
proof.append(f"  have hnum : (3.499 : ℝ) <")
proof.append("      " + "\n      + ".join(t for t, _ in gterms))
proof.append(f"      := by norm_num")
proof.append(f"  unfold C20")
proof.append(f"  linarith [" + ", ".join(f"hG{i}" for i in range(20)) + ", hnum]")

c20_body = "  " + "\n  + ".join(gdefs)

lean = f'''/-
# The tail-free 20-band coefficient:  C20 > 3.499

The closed-form layered tail of `C12` is replaced here by **8 explicit
cascade bands** (windows `(tₗ, tₗ₋₁] × (1/tₗ₋₂, 1/tₗ₋₁]` with `tₗ = 1/Nₗ`
for integers `Nₗ`, so that `d·b = 1` exactly and the log term vanishes).
The resulting construction uses only the uniform band type — **no separate
tail object remains** — and still clears the target:

  C20 = {float(total.lo):.12f}… > 3.499 .

Truncation deficit vs. the closed form: ≈ 4.7·10⁻⁶, well inside the margin
(found by exp/05_tail_bands.py; this file is generated and pre-verified in
exact rational arithmetic by exp/06_extended_certificate.py).

No axioms beyond mathlib's standard three; no `sorry`.
-/
import Erdos425.Coefficient

namespace Erdos425

/-- The fully explicit 20-band coefficient (12 main + 8 tail-cascade bands,
no closed-form tail). -/
noncomputable def C20 : ℝ :=
{c20_body}

set_option maxHeartbeats 8000000 in
/-- **Certified tail-free coefficient bound**: twenty explicit bands of the
uniform type already exceed 3.499. -/
theorem C20_gt_3499 : (3.499 : ℝ) < C20 := by
{chr(10).join(proof)}

end Erdos425
'''

out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "..", "lean", "Erdos425", "CoefficientExt.lean")
open(out, "w").write(lean)
print("emitted", os.path.abspath(out))
