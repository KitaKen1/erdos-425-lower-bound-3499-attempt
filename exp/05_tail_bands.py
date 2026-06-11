# Can the "layered tail" closed form  2*sqrt(2)*sqrt(t*(2-t*B))  be replaced
# by FINITELY many explicit bands of the same type as the 12 main bands?
#
# Tail cascade ansatz (deep bands, hyperbola binding only at the corner):
#   choose cutoffs  t = t_0 > t_1 > t_2 > ... > t_T > 0  (actual side),
#   high cutoffs    B_0 = B (= B_12),  B_{l+1} = 1/t_l    (maximal allowed),
#   layer l (1-indexed): actual (t_l, t_{l-1}],  high (B_{l-1}, B_l].
#   Products: top*top = t_{l-1} * (1/t_{l-1}) = 1  <= 1.  OK.
#   J = full rectangle  (mid-formula degenerates: d = 1/b).
#
# Then  G_l = sqrt(2)/sqrt(P_l+D_l) * (P_l^2 + 2 P_l D_l)  exactly as the
# main bands, and we ask:  sup_T sup_cutoffs  sum_l G_l  ->  tail formula?
#
# We optimize the cutoffs numerically (reparametrized, coordinate ascent)
# and report how many layers are needed to capture the tail value within
# the available certificate margin (~1.7e-5).

from fractions import Fraction as F
import math

t0 = 2.198e-8
B  = 15190000.0
tail_target = 2 * math.sqrt(2) * math.sqrt(t0 * (2 - t0 * B))

def G_band(a, b, c, d):
    """exact band G with the J integral (float version for optimization)"""
    P, D = b - a, d - c
    invb = 1.0 / b
    if d <= invb + 1e-18:           # low/rectangle case (d <= 1/b)
        J = (b - a) * (d - c)
    elif c < invb:                   # mid case
        J = (b - a) * (invb - c) + math.log(d * b) - a * (d - invb)
    else:                            # top case
        J = math.log(d / c) - a * (d - c)
    return math.sqrt(2) / math.sqrt(P + D) * (P * P + 2 * J)

def tail_sum(ts):
    """ts = [t0 > t1 > ... > tT]; returns sum of layer G's"""
    total = 0.0
    Bprev = B
    for l in range(1, len(ts)):
        a, b = ts[l], ts[l - 1]      # actual (t_l, t_{l-1}]
        c, d = Bprev, 1.0 / ts[l - 1]
        if d <= c:                    # high window empty -> contributes P^2 only; skip
            return -1
        total += G_band(a, b, c, d)
        Bprev = d
    return total

def optimize(T, iters=400):
    # initial: geometric
    r = 0.25
    ts = [t0 * (r ** l) for l in range(T + 1)]
    best = tail_sum(ts)
    for it in range(iters):
        improved = False
        for l in range(1, T + 1):
            lo = ts[l + 1] if l + 1 <= T else 0.0
            hi = ts[l - 1]
            cur = ts[l]
            for f in (0.5, 0.8, 0.9, 0.95, 1.05, 1.1, 1.25, 2.0):
                cand = cur * f
                if not (lo < cand < hi):
                    continue
                old = ts[l]
                ts[l] = cand
                val = tail_sum(ts)
                if val > best:
                    best = val
                    improved = True
                else:
                    ts[l] = old
        if not improved:
            break
    return best, ts

print(f"tail closed form target: {tail_target:.9e}")
print(f"{'T':>3} {'sum':>15} {'fraction':>9} {'deficit':>12}")
results = {}
for T in (1, 2, 3, 5, 8, 12, 16, 24, 32):
    val, ts = optimize(T)
    results[T] = (val, ts)
    print(f"{T:3d} {val:.9e} {val/tail_target:9.5f} {tail_target-val:.3e}")

# margin available in the certificate: C12 - 3.499 - (witness slack ~1e-8)
margin = 3.499017788035398704607695e0 - 3.499
print(f"\navailable margin: {margin:.4e}")
for T in sorted(results):
    val, ts = results[T]
    if tail_target - val < margin * 0.8:   # keep 20% of margin for witnesses
        print(f"T = {T} layers suffice: deficit {tail_target-val:.3e} < 0.8*margin")
        print("cutoffs t_l:", ["%.4e" % x for x in ts])
        break
else:
    print("no T in range suffices; need more layers or better ansatz")
