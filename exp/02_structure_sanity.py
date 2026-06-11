# Brute-force sanity check of the master structural theorem before we spend
# hours proving it in Lean:
#
#   THEOREM (to be Lean-proved):
#   Let B be a set of primes.  Let G_1..G_k be loopless C4-free graphs whose
#   vertex supports S_i are sets of primes, pairwise disjoint, and disjoint
#   from B.  Then  A := B  ∪  { p*q : (p,q) edge of some G_i }
#   is product-Sidon:  for a,b,c,d ∈ A with a*b = c*d,
#   {a,b} = {c,d} as multisets.
#
# We also confirm the NECESSITY of the hypotheses:
#   - dropping SafeBaseline (B disjoint from supports) reproduces the
#     2*15 = 3*10 type collision found at v241 of the 3499 attempt;
#   - dropping C4-freeness produces 4-prime collisions;
#   - dropping support disjointness produces cross-band collisions.

import random
import itertools

PRIMES = [p for p in range(2, 2000) if all(p % d for d in range(2, int(p**0.5) + 1))]


def has_c4(edges):
    """does the graph contain a 4-cycle? (edges: set of frozensets)"""
    adj = {}
    for e in edges:
        u, v = tuple(e)
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    verts = list(adj)
    for u, v in itertools.combinations(verts, 2):
        if len(adj[u] & adj[v]) >= 2:
            return True
    return False


def random_c4_free_graph(vertices, target_edges, rng):
    """greedy random C4-free graph on given vertices"""
    edges = set()
    adj = {v: set() for v in vertices}
    candidates = [frozenset(e) for e in itertools.combinations(vertices, 2)]
    rng.shuffle(candidates)
    for e in candidates:
        if len(edges) >= target_edges:
            break
        u, v = tuple(e)
        # adding uv creates a C4 iff u,v have >=2 common neighbors after add?
        # C4 through edge uv: u-v plus path u-x-y-v ... simpler: add and test locally:
        # new C4 must use edge uv: exists x in adj[u], y in adj[v], x!=v,y!=u, x-y edge
        # or u,v share two common neighbors (C4 u-a-v-b)
        common = adj[u] & adj[v]
        if len(common) >= 2:
            continue
        bad = False
        for x in adj[u]:
            if x == v:
                continue
            for y in adj[v]:
                if y == u or y == x:
                    continue
                if frozenset((x, y)) in edges:
                    bad = True
                    break
            if bad:
                break
        if bad:
            continue
        edges.add(e)
        adj[u].add(v)
        adj[v].add(u)
    assert not has_c4(edges)
    return edges


def product_sidon_violations(A):
    """return list of ((a,b),(c,d)) with a*b=c*d, {a,b}!={c,d}; a<=b, c<=d"""
    prods = {}
    A = sorted(A)
    out = []
    for i, a in enumerate(A):
        for b in A[i:]:
            key = a * b
            if key in prods:
                out.append((prods[key], (a, b)))
            else:
                prods[key] = (a, b)
    return out


def run_trial(rng, n_bands=3, band_size=8, edges_per_band=10, baseline_size=6):
    pool = PRIMES[: 60]
    pool = rng.sample(pool, n_bands * band_size + baseline_size)
    supports = [pool[i * band_size : (i + 1) * band_size] for i in range(n_bands)]
    baseline = pool[n_bands * band_size :]
    bands = [random_c4_free_graph(s, edges_per_band, rng) for s in supports]
    A = set(baseline)
    for g in bands:
        for e in g:
            u, v = tuple(e)
            A.add(u * v)
    return A, baseline, supports, bands


def main():
    rng = random.Random(425)
    # 1) theorem sanity: many random trials, expect ZERO violations
    bad = 0
    for t in range(400):
        A, baseline, supports, bands = run_trial(rng)
        v = product_sidon_violations(A)
        if v:
            bad += 1
            print("VIOLATION (theorem would be FALSE):", v[:3])
    print(f"[1] theorem sanity: {400-bad}/400 trials product-Sidon (expect 400)")

    # 2) necessity of SafeBaseline: put one support prime into baseline
    cnt = 0
    for t in range(200):
        A, baseline, supports, bands = run_trial(rng)
        # add two support primes of band 0 to A (simulating baseline overlap)
        s = supports[0]
        A2 = set(A) | set(s[:4])
        if product_sidon_violations(A2):
            cnt += 1
    print(f"[2] SafeBaseline necessity: {cnt}/200 trials show collisions when support primes join baseline")

    # exact reproduction of the v241-style collision: edges (3,5),(2,5) + baseline 2,3
    A = {2, 3, 15, 10}
    v = product_sidon_violations(A)
    print(f"[2b] v241-style: A={{2,3,10,15}} violations: {v}  (2*15=3*10={2*15})")

    # 3) necessity of C4-free: force a C4
    cnt = 0
    for t in range(200):
        A, baseline, supports, bands = run_trial(rng)
        s = supports[0]
        p, q, r, w = s[:4]
        A3 = set(A) | {p * q, q * r, r * w, w * p}  # C4 p-q-r-w
        if product_sidon_violations(A3):
            cnt += 1
    print(f"[3] C4-free necessity: {cnt}/200 trials show collisions when a C4 is added (expect 200)")

    # 4) necessity of disjoint supports: make band 1 share two primes with band 0
    cnt = 0
    for t in range(300):
        A, baseline, supports, bands = run_trial(rng)
        s0, s1 = supports[0], supports[1]
        # add edges that recreate a cross-band C4: (x,y) in band0, (y,z) "in band1" sharing y
        x, y = s0[0], s0[1]
        z, w = s1[0], s1[1]
        # cross C4: x-y (b0), y-z (cross), z-w (b1), w-x (cross)
        A4 = set(A) | {x * y, y * z, z * w, w * x}
        if product_sidon_violations(A4):
            cnt += 1
    print(f"[4] disjoint-support necessity: {cnt}/300 trials collide with cross-band C4 (expect 300)")


if __name__ == "__main__":
    main()
