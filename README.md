# Erdős #425: lower bound F(n) ≥ π(n) + (3.499 − o(1)) n^(3/4)/(log n)^(3/2), verified in Lean 4 assuming only PNT

[Erdős problem #425](https://www.erdosproblems.com/425): let $F(n)$ be the maximum size of a set $A \subseteq \{1,\dots,n\}$ whose pair products $ab$ ($a < b$) are all distinct. Erdős showed $F(n) = \pi(n) + \Theta\bigl(n^{3/4}(\log n)^{-3/2}\bigr)$ and asked for the constant; the bounds discussed in the [forum thread](https://www.erdosproblems.com/forum/thread/425) so far are $2.95$ and $13.1$.

This repository raises the lower bound to $3.499$, with the proof machine-checked in Lean 4. The single hypothesis is the prime number theorem; everything else is proven:

> **Theorem** (`erdosF_lower_3499_PNT`).
> Assume the prime number theorem. Then for every $c < 3.499$ and all sufficiently large $n$,
> ```math
> F(n) \;\ge\; \pi(n) + c\,\frac{n^{3/4}}{(\log n)^{3/2}}.
> ```

You can check this proof in Lean4Web, no installation needed: **[click here](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-425-lower-bound-3499-attempt%2Fmain%2Flean4web%2Ferdos425.lean)** (PNT is a named hypothesis; everything else is verified on the spot, ending with the axiom audit).

- **Assumed:** the prime number theorem, nothing else. It is stated as a `Prop` and taken as a hypothesis of the theorem — the same convention as the thread's formalized bounds (the $2.95$ lower bound also assumes PNT; the $13.1$ upper bound assumes Dusart/Buchstab-type inputs).
- **Checked:** everything else, ~5,400 lines. No `axiom` declarations, no `sorry`; `#print axioms` reports only mathlib's standard `[propext, Classical.choice, Quot.sound]`. (Locally: `lake build`.)
- **Not claimed:** the endpoint $c = 3.499\ldots$ itself, optimality of the construction, anything about the upper bound, or a proof of PNT.

The contribution of this repository is twofold:

1. **A construction proof of the $3.499$ lower bound** — a band polarity-cascade refinement of the layered projective-plane construction from the discussion thread. It escapes the rectangular ansatz, whose optimum $\Lambda \approx 2.951$ is provably sharp (see *Comparison with prior work* and *Contribution 1* below).
2. **A machine-checked verification of that proof** — the entire argument formalized in Lean 4 + mathlib, with the prime number theorem as the single hypothesis. You can check it in Lean4Web: **[click here](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-425-lower-bound-3499-attempt%2Fmain%2Flean4web%2Ferdos425.lean)** (see *Contribution 2* below).

The statement in Lean ([`PNTPairs.lean`](lean/Erdos425/PNTPairs.lean); `erdosF` is the extremal function of #425, defined directly):

```lean
def PrimeNumberTheorem : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1)

theorem erdosF_lower_3499_PNT (hPNT : PrimeNumberTheorem) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ)
```

---

## Comparison with prior work

The best prior lower bound — $c \approx 2.95$ (Woett, in the [discussion thread](https://www.erdosproblems.com/forum/thread/425), building on Erdős's 1938 construction) — is a layered construction: primes near $\sqrt n$ split into size layers, and a projective-plane incidence block inserted per layer pair. This work keeps that architecture and upgrades each piece one notch:

| Piece | Prior work ($2.95$) | This work ($3.499$) |
|---|---|---|
| **Collision avoidance** | $C_4$-free graphs from projective planes — a product collision $(pq)(rs)=(ps)(rq)$ is a $C_4$ | same, unchanged |
| **Graph per layer** | bipartite point–line incidence block | **polarity graph** $ER_q$, non-bipartite, on the *union* of the layer's lower and upper prime windows — so lower–lower semiprimes $pp' \le n$ (the $P^2$ term) are harvested too |
| **Pairs a block may use** | a complete rectangle of layer pairs | **everything under the hyperbola** $pq \le n$, including the curved part (the $J$ integral), via an averaging embedding (Kővári–Sós–Turán-type density transfer) |
| **Layering** | $k$ layers, optimized cutoffs | **12 bands paired in reverse order** + layered tail (the June 6 report, $C_{12} > 3.499$); for the formal proof the tail is expanded into 8 more cascade bands → **uniform 20 bands**, $C_{20} > 3.499$ |

The upgrades are forced, not optional: within the prior ansatz (bipartite blocks on complete rectangles), $\Lambda = 2^{11/4}/3^{3/4} \approx 2.951$ is *provably optimal* — no re-layering or cutoff optimization beats it (Bellman-inequality argument, posted in the thread on 06 Jun 2026). The polarity-graph and hyperbola upgrades strictly enlarge the ansatz; the per-band coefficient becomes $G = \frac{\sqrt2}{\sqrt{P+D}}(P^2 + 2J)$ in place of the rectangular $2d_j\sqrt{2b_j}$, and the optimized band cascade then clears the barrier.

---

## Contribution 1: the construction, in human language

**Baseline + semiprimes.** Keep (almost) all primes up to $n$; add semiprimes $pq \le n$ chosen as the edges of $C_4$-free graphs on prime vertices. A nontrivial product collision among edge semiprimes forces two pairings of the same four prime endpoints — a $C_4$. With pairwise-disjoint band supports, and after removing the (asymptotically negligible) support primes from the baseline, unique factorization makes the union product-Sidon. This *structural theorem* is fully proven in Lean ([`Sidon.lean`](lean/Erdos425/Sidon.lean)), for any number of bands.

**One band.** Scale by $\sqrt n$ and write $X_n = \sqrt n / \log n$. A band pairs a lower prime window $(a\sqrt n, b\sqrt n]$, $0 < a < b \le 1$, with an upper window $(c\sqrt n, d\sqrt n]$, $1 \le c < d$. Set $P = b-a$, $D = d-c$. By PNT each window holds $(2P+o(1))X_n$ resp. $(2D+o(1))X_n$ primes. The allowed pairs are:

- lower–lower: all of them, $(2P^2+o(1))X_n^2$ ordered pairs;
- lower–upper with $pq\le n$: $(4J+o(1))X_n^2$ ordered pairs, where

```math
J(a,b;c,d) = \int_c^d \bigl(\min(b, x^{-1}) - a\bigr)_+\,dx
```

is the area under the hyperbola $xy \le 1$ inside the window rectangle.

A polarity graph on the $N \approx 2(P+D)X_n$ window primes is $C_4$-free with $\tfrac12 N^{3/2}$ edges; transferring its density onto the allowed pairs gives the band coefficient

```math
G(a,b;c,d) = \frac{\sqrt2}{\sqrt{P+D}}\bigl(P^2 + 2J(a,b;c,d)\bigr)
```

in units of $n^{3/4}/(\log n)^{3/2}$.

**Twenty bands.** The certified construction uses 20 disjoint bands paired in reverse order: the 12 main bands of the original table (`records/`), plus 8 explicit cascade bands replacing the earlier "layered tail" term (cutoffs $t_\ell = 1/N_\ell$ with integers $N_\ell$, so $d\cdot b = 1$ holds *exactly* and the logarithmic term of $J$ vanishes — chosen precisely to make the Lean certificate clean). The total

```math
C_{20} = \sum_{i=0}^{19} G_i = 3.4990126\ldots > 3.499
```

is a Lean theorem about real-number expressions in `Real.log` / `Real.sqrt` ([`CoefficientExt.lean`](lean/Erdos425/CoefficientExt.lean)), with witnesses pre-verified in exact rational arithmetic ([`exp/06_extended_certificate.py`](exp/06_extended_certificate.py)). The original 12-band value $C_{12} = 3.4990177\ldots > 3.499$ is also a Lean theorem ([`Coefficient.lean`](lean/Erdos425/Coefficient.lean)).

---

## Contribution 2: what exactly is machine-checked

All of the following are Lean theorems depending only on `[propext, Classical.choice, Quot.sound]` (no project axioms, no `sorry`; ~5,350 lines):

| Step | Theorem (file) |
|---|---|
| Structural theorem: disjoint $C_4$-free bands + safe baseline ⟹ product-Sidon | `productSidon_carrier` ([Sidon.lean](lean/Erdos425/Sidon.lean)) |
| $F(n) \ge \pi(n)$, unconditional; baseline accounting proven | `erdosF_ge_primeCounting` ([Asymptotic.lean](lean/Erdos425/Asymptotic.lean)) |
| Polarity graph $ER_q$: $C_4$-free, $q^2+q+1$ vertices, $\ge q(q^2+q+1)$ ordered edges, unconditional | `Polarity.exists_dense_c4free` ([PolarityGraph.lean](lean/Erdos425/PolarityGraph.lean)) |
| KST density transfer onto hyperbola-restricted pairs (double counting, no probability) | `exists_band_of_graph` ([Embedding.lean](lean/Erdos425/Embedding.lean)) |
| Gluing bands; edge-product disjointness via unique factorization | `analyticBridge_of_pieceBridge` ([Gluing.lean](lean/Erdos425/Gluing.lean)) |
| 20-band data: windows, separation, $\sum g_i = C_{20}$ | [Bands.lean](lean/Erdos425/Bands.lean) (generated by [exp/07](exp/07_bands.py)) |
| $C_{12} > 3.499$ and $C_{20} > 3.499$ as real-number theorems | [Coefficient.lean](lean/Erdos425/Coefficient.lean), [CoefficientExt.lean](lean/Erdos425/CoefficientExt.lean) |
| All ε / eventually / floor–ceiling arithmetic | `band_piece_eventually` ([Pieces.lean](lean/Erdos425/Pieces.lean)) |
| Window prime counts and short-interval primes **derived from PNT** | `windowPrimeCount_of_PNT`, `shortIntervalPrimes_of_PNT` ([PNT.lean](lean/Erdos425/PNT.lean)) |
| Hyperbola pair counts **derived from PNT** (Riemann lower sums of $1/x$ vs $\log$ by telescoping, explicit error absorbed) | `windowPairCount_of_PNT` ([PNTPairs.lean](lean/Erdos425/PNTPairs.lean)) |
| **Final theorem** | `erdosF_lower_3499_PNT` ([PNTPairs.lean](lean/Erdos425/PNTPairs.lean)) |

A fully explicit finite instance (two $PG(2,3)$ polarity bands on actual primes, kernel-checked by `decide`) is in [Instance.lean](lean/Erdos425/Instance.lean).

See [lean/README.md](lean/README.md) for the complete theorem table.

## Verify in the browser (no installation)

[`lean4web/erdos425.lean`](lean4web/erdos425.lean) is the entire project concatenated into **one self-contained file** that can be pasted directly into the Lean web editor at [live.lean-lang.org](https://live.lean-lang.org) (or [opened with one click](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-425-lower-bound-3499-attempt%2Fmain%2Flean4web%2Ferdos425.lean) via the editor's `#url=` parameter). It ends with `#print axioms` for all key theorems, so the audit appears right in the browser. See [lean4web/README.md](lean4web/README.md).

## Build and verify locally

```bash
cd lean
lake build          # Lean 4.30.0, mathlib v4.30.0 (first build downloads mathlib cache)
```

Axiom audit:

```lean
import Erdos425
#print axioms Erdos425.erdosF_lower_3499_PNT
-- 'Erdos425.erdosF_lower_3499_PNT' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The numerical certificates can be reproduced independently of Lean:

```bash
python3 exp/01_interval_c12.py        # exact rational interval arithmetic for C12 (no mpmath needed)
python3 exp/06_extended_certificate.py  # generates the 20-band Lean certificate
```

## Repository layout

| Path | Contents |
|---|---|
| `lean/` | The Lean 4 project (12 files). `Coefficient.lean`, `CoefficientExt.lean`, `Bands.lean` are auto-generated by the scripts in `exp/`. |
| `exp/` | Pure-Python experiments and certificate generators (exact rational arithmetic; `01` re-derives $C_{12}$ to 24 digits, `02` brute-force sanity checks of the structural theorem, `05`–`07` the tail-elimination and 20-band machinery). |
| `records/` | The original (June 2026) 12-band `mpmath` interval certificate and checker, kept for reference. Superseded by the Lean theorems `C12_gt_3499` / `C20_gt_3499`, which do not rely on floating point or `mpmath`. |

## History

- **06 Jun 2026 (v1 of this repository).** An attempt report: prose construction + `mpmath` interval certificate for $C_{12} > 3.499$, posted to the discussion thread. The thread reasonably asked for more than prose.
- **10 Jun 2026 (current version).** Full Lean formalization. In the course of formalizing, an earlier internal proof route (a "code-range table" argument) was found by Lean to be irreparably flawed and was discarded; the present proof of the structural theorem is a from-scratch reproof whose collision analysis goes through unique factorization of prime multisets, and the formal statement is conditional on nothing but PNT. The flaw is mentioned here deliberately: finding it is what the formalization was for.

## Roadmap

- Replacing the `PrimeNumberTheorem` hypothesis by the formalized PNT of the [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project would make the result unconditional; only the statement forms need bridging.
- A fully unconditional (but weaker-constant) variant via Bertrand's postulate should be possible with the same infrastructure; we have not carried it out.

## AI usage disclosure

The Lean formalization, experiments, and this writeup were prepared with assistance from Claude (Fable 5, Anthropic). The original June 6 numerical certificate and draft were prepared with assistance from Codex 5.5 and ChatGPT 5.5 Pro. All Lean proofs are kernel-checked; the axiom audit above is the ground truth.

## References

- Erdős Problems, problem 425 and discussion thread: https://www.erdosproblems.com/forum/thread/425 (Woett's formalized $2.95$ lower bound and layered construction; vilc's projective-plane sketch and formalized $13.1$ upper bound; the $\Lambda$-sharpness post).
- P. Erdős, *On sequences of integers no one of which divides the product of two others and on some related problems*, 1938 (the original $\pi(n) + c\,n^{3/4}(\log n)^{-3/2}$ lower bound).
- T. Kővári, V. Sós, P. Turán, *On a problem of K. Zarankiewicz*, 1954 ($C_4$-free edge bound).
- W. G. Brown / P. Erdős, A. Rényi, V. Sós (1966): polarity graphs of $PG(2,q)$ meeting the KST bound.
