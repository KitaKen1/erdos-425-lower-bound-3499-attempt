# Erdős #425 — Lean verification of the band construction (v2 reboot)

Lean 4 (v4.30.0) + mathlib project verifying the mathematical core of the
12-band polarity-cascade construction for the lower bound of Erdős #425.

## Verified theorems (no project axioms, no `sorry`)

All theorems depend only on mathlib's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — audited with `#print axioms`.

| Theorem | File | Statement |
|---|---|---|
| `Erdos425.BandFamily.productSidon_carrier` | `Erdos425/Sidon.lean` | **Structural theorem.** For any family of symmetric, loopless, C₄-free graphs on prime vertices with pairwise-disjoint supports, and any prime baseline disjoint from all supports, the set *baseline ∪ {edge semiprimes}* is product-Sidon. |
| `Erdos425.BandFamily.strict_pairs_distinct` | `Erdos425/Sidon.lean` | The `a < b` convention of #425 follows. |
| `Erdos425.Instance425.instance_productSidon` | `Erdos425/Instance.lean` | A fully explicit instance: two PG(2,3) polarity-graph bands (13 primes, 24 edges each) + 10 baseline primes, all hypotheses kernel-checked by `decide`. |
| `Erdos425.C12_gt_3499` | `Erdos425/Coefficient.lean` | The 12-band coefficient `C12 = tail + Σ G(aᵢ,bᵢ;cᵢ,dᵢ)` (a real-number expression with `Real.log` / `Real.sqrt`, exact v23 band parameters) satisfies `C12 > 3.499`. |
| `Erdos425.erdosF_ge_primeCounting` | `Erdos425/Asymptotic.lean` | **Unconditional**: `F(n) ≥ π(n)` (F defined directly as the #425 extremal function). |
| `Erdos425.erdosF_lower_3499` | `Erdos425/Asymptotic.lean` | **The final statement, conditional on `AnalyticBridge`**: for every `c < 3.499`, eventually `π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)`.  Baseline accounting (`B := {primes ≤ n} \ S`, `|B| ≥ π(n) − |S|`) is *proven*, not assumed. |
| `Erdos425.exists_band_of_graph` | `Erdos425/Embedding.lean` | **KST transfer (averaging lemma)**: any abstract loopless symmetric C₄-free graph on `|A|` vertices embeds onto a prime set `A` so that, restricted to `allowed` pairs, the image is a band with `eOrd·aOrd ≤ 2·|E|·(|A|²−|A|)`.  Proven by double counting over all bijections (2-transitivity of the symmetric group; no probability theory). |
| `Erdos425.analyticBridge_of_pieceBridge` | `Erdos425/Gluing.lean` | **Gluing**: individual bands with pairwise-disjoint support enclosures combine into one assembly; separation and edge-count additivity (via unique factorization) are proven. Hence `PieceBridge → AnalyticBridge`. |
| `Erdos425.erdosF_lower_3499_of_pieces` | `Erdos425/Gluing.lean` | The final statement from per-band pieces only. |
| `Erdos425.piece_of_abstract_graph` | `Erdos425/Gluing.lean` | Piece generator: abstract C₄-free graph + prime window + the hyperbola pair count `allowedPairCount A (p*q ≤ n)` ⟹ a bridge piece. |
| `Erdos425.Polarity.exists_dense_c4free` | `Erdos425/PolarityGraph.lean` | **The polarity graph ER_q, unconditionally**: for every prime `q`, a symmetric loopless **C₄-free** graph on exactly `q²+q+1` vertices with ≥ `q·(q²+q+1)` ordered edges.  C₄-freeness via cross-product polynomial identities; counts via scalar-orbit and rank–nullity arguments. |
| `Erdos425.C20_gt_3499` | `Erdos425/CoefficientExt.lean` | **Tail-free certificate**: the layered tail replaced by 8 explicit cascade bands; the uniform 20-band sum `C20 = 3.4990126…` still exceeds 3.499. |
| `Erdos425.erdosF_lower_3499_of_uniform_pieces` | `Erdos425/Gluing.lean` | Final statement from uniform pieces at level `C20` — **no tail object in the hypotheses**. |
| `Erdos425.Bands.*` | `Erdos425/Bands.lean` | The 20 explicit bands as data: rational windows, density constants `wᵢ, ρᵢ, gᵢ` with `Σgᵢ = C20`, pairwise window separation, the identity `g·2w² = ρ·w·√w`. |
| `Erdos425.band_piece_eventually` / `pieceBridge_of_counts` | `Erdos425/Pieces.lean` | **The ε-arithmetic**: from the three counting hypotheses, every band eventually carries an `ER_q`-based piece with `(gᵢ−ε)·X_n` edge products; the 20 pieces assemble into `PieceBridgeAt C20`. |
| `Erdos425.erdosF_lower_3499_final` | `Erdos425/Pieces.lean` | The conditional theorem from the three counting hypotheses. |
| `Erdos425.windowPrimeCount_of_PNT` / `shortIntervalPrimes_of_PNT` | `Erdos425/PNT.lean` | The window prime counts and short-interval primes **derived from PNT** (`Nat.sqrt`/floor cutoff arithmetic + the `log(β√n)/log n → 1/2` limits). |
| `Erdos425.windowPairCount_of_PNT` | `Erdos425/PNTPairs.lean` | The hyperbola pair counts **derived from PNT**: rectangle + arithmetic slicing of the hyperbola, Riemann lower sums of `1/x` vs. `log` by telescoping, with explicit `(U−L)²/(T·L²)` error absorbed by choice of `T`. |
| `Erdos425.erdosF_lower_3499_PNT` | `Erdos425/PNTPairs.lean` | **THE final theorem**: `PrimeNumberTheorem → ∀ c < 3.499, eventually π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)`. The prime number theorem `π(⌊x⌋)/(x/log x) → 1` is the **single** assumed input. |

`C12 = 3.499017788035398704607695…` (rigorous interval arithmetic,
`../exp/01_interval_c12.py`).

## What is *not* verified

The single remaining hypothesis is the **prime number theorem** itself
(`Erdos425/PNT.lean`):

    PrimeNumberTheorem : Tendsto (fun x => π ⌊x⌋ / (x / log x)) atTop (𝓝 1)

The three counting statements of the previous milestone are now *derived*
from it in Lean (`PNT.lean`, `PNTPairs.lean`).  Everything else —
polarity graphs, padding, KST transfer, window separation, Riemann sums,
ε / √ / floor arithmetic, gluing, baseline accounting, `C20 > 3.499` — is
Lean-proven with no axioms beyond mathlib's standard three.

## Build

```
cd lean
lake exe cache get   # download prebuilt mathlib oleans (recommended)
lake build           # everything
```

Axiom audit: put `import Erdos425` and
`#print axioms Erdos425.erdosF_lower_3499_PNT` in a scratch file and run it
with `lake env lean`.

`Erdos425/Coefficient.lean`, `CoefficientExt.lean` and `Bands.lean` are
auto-generated by `../exp/04_coeff_witness.py`, `../exp/06_extended_certificate.py`
and `../exp/07_bands.py`.
