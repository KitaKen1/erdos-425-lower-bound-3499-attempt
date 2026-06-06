# Attempt Report: A 3.499 Lower Coefficient for Erdős Problem #425

Erdős problem #425 asks for the coefficient $c$ of the correction term after the main term $\pi(n)$ in [Reference 1]

```math
F(n)
=
\pi(n)
+
(c+o(1))n^{3/4}(\log n)^{-3/2}.
```

This repository contains an attempt report claiming the following lower-bound improvement:

```math
F(n)
\ge
\pi(n)
+
(3.499-o(1))
\frac{n^{3/4}}{(\log n)^{3/2}}.
```

This is intended to improve the forum-discussed lower coefficient $c$ from $2.95$ to $3.499-o(1)$.

The contribution of this repository is twofold:

1. We propose a mathematical construction: a 12-band polarity-cascade $C_4$-free semiprime construction, together with a small terminal layered tail.
2. We compute this construction with an interval-arithmetic certificate, obtaining $C_{12}>3.499017788\ldots$, hence the advertised lower coefficient can be taken as $c\lt3.499$, equivalently $(3.499-o(1))$.

The draft concerns the lower bound only. It does not address known upper bounds.

## Background: Updating the Lower Coefficient

For context, Woett's post at 17:01 on 17 May 2026 in the discussion thread displayed the bound [Reference 2]

```math
\pi(n)
+
2.95\frac{n^{3/4}}{(\log n)^{3/2}}
\lt
F(n)
\lt
\pi(n)
+
13.1\frac{n^{3/4}}{(\log n)^{3/2}}.
```

The present draft is intended as a proposed improvement of the lower coefficient in that displayed range, from $2.95$ to $3.499-o(1)$. It does not address the displayed upper coefficient $13.1$.

## Contribution 1: Mathematical Framework
This section explains the proposed mathematical framework.

### Overview
Here is the overview of the proposed mathematical framework construction.

Keep the usual baseline set of all primes up to $n$. The extra elements are selected semiprimes $pq$, where $p$ and $q$ are primes and $pq\le n$. These semiprimes cannot be added arbitrarily: they must be chosen so that the product-Sidon condition is still preserved.

The construction enforces this by choosing the semiprimes as edges of a $C_4$-free graph on prime vertices. The lower-side primes $p\le\sqrt n$ are split into 12 size bands. For each lower-side band, we choose a matching upper-side band of primes $q>\sqrt n$ for which many products $pq$ remain below $n$. Inside each pair of bands, a projective-plane polarity graph selects many allowed semiprime edges without creating a $C_4$. The sum of the 12 band contributions, plus a small terminal layered tail, gives the lower-bound coefficient.

Equivalently, the semiprime part is reduced to building a large $C_4$-free graph inside the allowed region $pq\le n$; the absence of $C_4$ is what prevents nontrivial product collisions among the chosen semiprimes.

### One Band

All prime sizes below are scaled by $\sqrt n$. One band uses:

- a lower-side prime interval $(a\sqrt n,b\sqrt n]$, with $0\lt a\lt b\le1$;
- an upper-side prime interval $(c\sqrt n,d\sqrt n]$, with $1\le c\lt d$.

The proposed construction keeps lower-lower edges inside the lower interval, and upper-lower edges only when the product is still at most $n$. It does not use upper-upper edges, since two upper-side primes already have product greater than $n$.

Put

```math
X_n=\frac{\sqrt n}{\log n}.
```

Define the scaled widths

```math
P=b-a,
\qquad
D=d-c
```

By the prime number theorem, the lower and upper intervals contain

```math
(2P+o(1))X_n,
\qquad
(2D+o(1))X_n
```

primes.

### Upper-Lower Candidate Area $J$

Let $J(a,b;c,d)$ denote the scaled area of the upper-lower candidate region: the pairs of scales $(x,y)$ with $c\lt x\le d$, $a\lt y\le b$, and $(x\sqrt n)(y\sqrt n)\le n$. This area determines the leading number of eligible upper-lower prime pairs.

Write an upper-side prime as $r=x\sqrt n$, with $c\lt x\le d$, and a lower-side prime as $q=y\sqrt n$, with $a\lt y\le b$. Then

```math
rq\le n
\quad\Longleftrightarrow\quad
xy\le1
\quad\Longleftrightarrow\quad
y\le x^{-1}.
```

For this fixed upper scale $x$, the lower scale $y$ must satisfy both conditions

```math
a\lt y\le b,
\qquad
y\le x^{-1}.
```

So the allowed lower interval is

```math
a\lt y\le \min(b,x^{-1}).
```

If $\min(b,x^{-1})$ is larger than $a$, this interval has width $\min(b,x^{-1})-a$. If it is at most $a$, there is no allowed lower-side choice. Both cases are written compactly as

```math
(\min(b,x^{-1})-a)_+.
```

Integrating this width over the upper interval gives

```math
J(a,b;c,d)
=
\int_c^d(\min(b,x^{-1})-a)_+\,dx.
```

### The One-Band Coefficient $G$

Now compute the one-band coefficient $G(a,b;c,d)$, meaning the leading contribution of this band to the coefficient of $n^{3/4}/(\log n)^{3/2}$.

The number of lower-lower candidate pairs is

```math
(2P^2+o(1))X_n^2.
```

The number of eligible upper-lower candidate pairs is

```math
(4J(a,b;c,d)+o(1))X_n^2.
```

Thus the total candidate-pair count is

```math
(2P^2+4J(a,b;c,d)+o(1))X_n^2.
```

A projective-plane polarity graph on about $2(P+D)X_n$ vertices is $C_4$-free and has edge density about

```math
\frac{1}{\sqrt{2(P+D)X_n}}.
```

Multiplying the candidate-pair count by this density gives the one-band coefficient

```math
G(a,b;c,d)
=
\frac{\sqrt2}{\sqrt{P+D}}
\left(P^2+2J(a,b;c,d)\right).
```

### Twelve Bands

The full construction uses 12 disjoint bands, paired in reverse order, plus a terminal layered tail. If the lower-side cutoffs are

```math
a_0\lt a_1\lt\cdots\lt a_{12}=1
```

and the upper-side cutoffs are

```math
1=B_0\lt B_1\lt\cdots\lt B_{12},
```

then band $j$ pairs

```math
(a_j\sqrt n,a_{j+1}\sqrt n]
```

with

```math
(B_{11-j}\sqrt n,B_{12-j}\sqrt n].
```

The remaining low-prime prefix and upper-prime tail contribute the terminal layered term. Thus the advertised coefficient for the whole construction is

```math
C_{12}
=
2\sqrt2\sqrt{a_0(2-a_0B_{12})}
+
\sum_{j=0}^{11}G(a_j,a_{j+1};B_{11-j},B_{12-j}).
```

The prime supports of the pieces are disjoint, so the $C_4$-free graph argument and unique factorization keep the union product-Sidon.

## Contribution 2: Numerical Certificate

### Certificate Table

The interval certificate uses the following band contributions. Each listed interval is scaled by $\sqrt n$.

| piece | lower-side interval $(a,b]$ | upper-side interval $(c,d]$ | $J$ | contribution |
|---|---:|---:|---:|---:|
| layered tail | - | - | - | $0.000541$ |
| band 0 | $(2.198\cdot10^{-8},1.183\cdot10^{-7}]$ | $(3076000,15190000]$ | $0.955949$ | $0.000777$ |
| band 1 | $(1.183\cdot10^{-7},5.521\cdot10^{-7}]$ | $(689800,3076000]$ | $0.866478$ | $0.001587$ |
| band 2 | $(5.521\cdot10^{-7},2.395\cdot10^{-6}]$ | $(162600,689800]$ | $0.821536$ | $0.003200$ |
| band 3 | $(2.395\cdot10^{-6},1.002\cdot10^{-5}]$ | $(39290,162600]$ | $0.799108$ | $0.006437$ |
| band 4 | $(1.002\cdot10^{-5},4.120\cdot10^{-5}]$ | $(9609,39290]$ | $0.788359$ | $0.012943$ |
| band 5 | $(4.120\cdot10^{-5},1.679\cdot10^{-4}]$ | $(2365,9609]$ | $0.782777$ | $0.026013$ |
| band 6 | $(1.679\cdot10^{-4},6.811\cdot10^{-4}]$ | $(583.6,2365]$ | $0.780145$ | $0.052280$ |
| band 7 | $(6.811\cdot10^{-4},2.757\cdot10^{-3}]$ | $(144.3,583.6]$ | $0.778561$ | $0.105065$ |
| band 8 | $(2.757\cdot10^{-3},1.115\cdot10^{-2}]$ | $(35.69,144.3]$ | $0.778197$ | $0.211204$ |
| band 9 | $(1.115\cdot10^{-2},4.509\cdot10^{-2}]$ | $(8.838,35.69]$ | $0.777871$ | $0.424630$ |
| band 10 | $(4.509\cdot10^{-2},1.837\cdot10^{-1}]$ | $(2.221,8.838]$ | $0.778251$ | $0.857354$ |
| band 11 | $(1.837\cdot10^{-1},1]$ | $(1,2.221]$ | $0.573660$ | $1.796986$ |

### One Row Check

For the last row, the lower-side interval is

```math
(0.1837\sqrt n,\sqrt n]
```

and the upper-side interval is

```math
(\sqrt n,2.221\sqrt n].
```

Here $P=0.8163$, $D=1.221$, and

```math
J
=
\int_1^{2.221}(x^{-1}-0.1837)\,dx
=
0.573659844912\ldots.
```

The one-band coefficient is

```math
G
=
\frac{\sqrt2}{\sqrt{2.0373}}
\left(0.8163^2+2\cdot0.573659844912\ldots\right)
=
1.796985895197\ldots.
```

### Total

The total coefficient $C_{12}$ is obtained by adding the contribution column: the layered-tail contribution plus the 12 band contributions.

Using the rounded display values in the table, this is approximately

```math
C_{12}
\approx
0.000541
+0.000777
+0.001587
+\cdots
+0.857354
+1.796986.
```

The actual certificate uses interval arithmetic with more digits for every row. Summing those interval lower endpoints gives

```math
C_{12}
>
3.49901778803539870460
>
3.499.
```

The safe advertised statement is therefore $c\lt3.499$, or equivalently $(3.499-o(1))$, not endpoint attainment.

## Code explanation

The numerical checker is

```text
records/425_v23_interval_check.py
```

It recomputes the 12-band certificate using `mpmath` interval arithmetic at 80 decimal digits. The script is a numerical interval certificate, not a Lean proof.

### Inputs

The script hard-codes the 12 bands as rows

```python
(name, a, b, c, d, case)
```

where $(a,b]$ is the lower-side interval and $(c,d]$ is the upper-side interval, both scaled by $\sqrt n$. The final field `case` tells the script which closed-form formula to use for the integral $J(a,b;c,d)$.

### One-Band Computation

For each band, the function `G_band(a,b,c,d,case)` computes

```math
P=b-a,
\qquad
D=d-c,
```

then computes the interval value of

```math
J(a,b;c,d)=\int_c^d(\min(b,x^{-1})-a)_+\,dx.
```

There are two cases:

- `mid`: the point $1/b$ lies inside the upper interval, so the integral is split at $1/b$;
- `top`: the whole upper interval lies above $1/b$, so the formula is just the logarithmic part.

After $J$ is computed, the script evaluates

```math
G(a,b;c,d)
=
\frac{\sqrt2}{\sqrt{P+D}}
\left(P^2+2J(a,b;c,d)\right).
```

### Tail And Total

Before summing the 12 bands, the script adds the terminal layered-tail term

```math
2\sqrt2\sqrt{a_0(2-a_0B_{12})}.
```

It then sums the tail and all 12 interval-valued band contributions. The final interval printed by the script is the certified interval for $C_{12}$.

### Outputs

When run, the script prints the total interval and writes two generated files:

```text
425_v23_interval_certificate_iv.csv
425_v23_interval_certificate_iv.json
```

The committed `records/425_v23_interval_certificate_clean.csv` and `records/425_v23_interval_certificate_clean.json` contain the cleaned certificate data used in the README table.

## How to Check the Certificate

The certificate can be checked by rerunning the interval-arithmetic script.

First install `mpmath` if it is not already available:

```bash
python3 -m pip install mpmath
```

Then run the checker from the `records` directory:

```bash
cd records
python3 425_v23_interval_check.py
```

The script should print a total interval whose lower endpoint is greater than $3.499$. It also writes regenerated files

```text
425_v23_interval_certificate_iv.csv
425_v23_interval_certificate_iv.json
```

Those regenerated files can be compared with the committed cleaned certificate files:

```text
425_v23_interval_certificate_clean.csv
425_v23_interval_certificate_clean.json
```

The essential check is not exact byte-for-byte equality of filenames or formatting, but that the recomputed total interval still certifies

```math
C_{12}>3.499.
```

## Files
- `records/425_v23_interval_certificate_clean.csv`  
  Interval-arithmetic certificate for the 12-band numerical value.

- `records/425_v23_interval_certificate_clean.json`  
  JSON version of the interval certificate.

- `records/425_v23_interval_check.py`  
  Script used to recompute the interval certificate. It requires `mpmath`.

## AI Usage Disclosure

The solution and code were developed with assistance from Codex 5.5 using xhigh reasoning and ChatGPT 5.5 Pro.

## References

[Reference 1] Erdos Problems forum, thread 425: https://www.erdosproblems.com/forum/thread/425

[Reference 2] Woett, 17:01 on 17 May 2026, in the same thread: https://www.erdosproblems.com/forum/thread/425

## Appendix: How The Bands Were Chosen

The checker does not discover the bands. It only verifies a fixed table of cutoffs.

The table was obtained in a separate numerical search over the cutoff functional

```math
C_m
=
2\sqrt2\sqrt{a_0(2-a_0B_m)}
+
\sum_{j=0}^{m-1}G(a_j,a_{j+1};B_{m-1-j},B_{m-j}).
```

The search started from a clean geometric cascade, roughly with common ratio $4$, which already gives a value near $3.4989$. Then the individual cutoffs were allowed to move in a floating-point optimization of $C_m$.

For numerical stability, the exploratory optimizer used the reparameterization

```math
z_j=a_jB_{m-j},
```

with positive logarithmic variables controlling the ratios

```math
z_{j+1}/z_j
\qquad\text{and}\qquad
a_{j+1}/a_j.
```

This keeps the cutoff inequalities in the right order during the search. After the optimizer found a 12-band candidate slightly above $3.499$, the cutoffs were rounded to the table in this repository. The interval checker then certifies the rounded table directly.

Thus the optimizer is only a way to find the candidate bands. The proof claim depends on the fixed rounded table and the interval certificate, not on trusting the optimizer.
