/-
# The final asymptotic statement of Erdős #425, in Lean

This file formalizes the target inequality

  F(n) ≥ π(n) + (3.499 − o(1)) · n^{3/4} (log n)^{−3/2}

in its standard quantifier form: *for every c < 3.499, for all sufficiently
large n,*  `π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)`.

## What is proven here

* `erdosF` — the extremal function F of #425 (maximum size of a subset of
  {1,…,n} whose pair products a·b, a<b, are all distinct), defined directly.
* `erdosF_ge_primeCounting` — the **unconditional** baseline `F(n) ≥ π(n)`
  (the primes alone work), obtained from the structural theorem with an
  empty band family.
* `ConstructionWitness.card_le_erdosF` — any band-family construction with
  separated supports and a safe prime baseline contributes its full size to
  `F(n)`.  This packages the *combinatorial* half of the argument, fully
  proven (`productSidon_carrier`).
* `BandAssembly` / `assembleWitness` — the **baseline accounting is proven,
  not assumed**: given any band family whose supports are enclosed in a
  finite set `S`, taking `B := {primes ≤ n} \ S` is automatically a safe
  baseline with `|B| ≥ π(n) − |S|`.
* `erdosF_lower_of_bridge`, `erdosF_lower_3499` — the final statement,
  conditional on one explicitly named analytic hypothesis (below).

## What is assumed (the analytic bridge)

`AnalyticBridge` states: for every ε > 0 and all large n there is a band
assembly (separated C₄-free graphs on primes, supports enclosed in `S`) with

  |S| ≤ ε·X_n   and   |E| ≥ (C12 − ε)·X_n,   X_n := n^{3/4}/(log n)^{3/2}.

On paper this is exactly: the prime number theorem in the band windows +
the Kővári–Sós–Turán-density C₄-free graphs on the hyperbola-restricted
candidate pairs (polarity graphs of PG(2,q) + an averaging embedding) +
the layered tail.  In later files this hypothesis is *discharged* down to
the prime number theorem alone: `Gluing`/`Pieces` reduce it to three
counting statements, and `PNT`/`PNTPairs` derive those from
`PrimeNumberTheorem` (see `erdosF_lower_3499_PNT`).  No `axiom` is
declared anywhere: every conditional theorem takes its hypothesis as an
ordinary argument, so the conditionality is visible in every statement.
-/
import Erdos425.Sidon
import Erdos425.Coefficient
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos425

open Filter

/-! ## The extremal function of #425 -/

/-- The defining property of #425: all pair products `a·b` with `a < b`
are distinct. -/
def PairProductsDistinct (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a < b → c < d → a * b = c * d → a = c ∧ b = d

/-- `erdosF n` = the maximum size of a subset of `{1,…,n}` with distinct
pair products. -/
noncomputable def erdosF (n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ PairProductsDistinct A ∧ k = A.card}

/-- Any valid witness bounds `erdosF` from below. -/
lemma erdosF_ge {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hP : PairProductsDistinct A) : A.card ≤ erdosF n := by
  apply le_csSup
  · refine ⟨n, fun k hk => ?_⟩
    obtain ⟨A', hA', -, rfl⟩ := hk
    calc A'.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA'
      _ = n := by simp
  · exact ⟨A, hA, hP, rfl⟩

/-! ## Generic counting facts -/

/-- A semiprime is not prime. -/
lemma semiprime_not_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q).Prime := by
  intro h
  rcases (Nat.prime_mul_iff.1 h) with ⟨-, hq1⟩ | ⟨-, hp1⟩
  · exact hq.one_lt.ne' hq1
  · exact hp.one_lt.ne' hp1

/-- The primes in `{1,…,n}` number exactly `π(n)`. -/
lemma card_primes_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  have hset : (Finset.Icc 1 n).filter Nat.Prime
      = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨-, h2⟩, hp⟩; exact ⟨h2, hp⟩
    · rintro ⟨h2, hp⟩; exact ⟨⟨hp.pos, h2⟩, hp⟩
  rw [hset, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ## From a construction to a lower bound for `erdosF` -/

/-- A full construction witness at level `n`: a band family with separated
supports, a safe prime baseline `B`, and a finite set `E` of edge products,
all inside `{1,…,n}`. -/
structure ConstructionWitness (n : ℕ) where
  /-- the band family (C₄-free, loopless, prime endpoints — all packaged
  in `BandFamily`) -/
  family : BandFamily ℕ
  /-- baseline primes -/
  B : Finset ℕ
  /-- semiprimes contributed by the bands -/
  E : Finset ℕ
  hBprime : ∀ p ∈ B, Nat.Prime p
  hsep : family.Separated
  hsafe : family.SafeBaseline ↑B
  hE : ∀ m ∈ E, m ∈ family.edgeProducts
  hBn : ∀ p ∈ B, p ∈ Finset.Icc 1 n
  hEn : ∀ m ∈ E, m ∈ Finset.Icc 1 n

namespace ConstructionWitness

variable {n : ℕ} (W : ConstructionWitness n)

lemma mem_carrier {x : ℕ} (hx : x ∈ W.B ∪ W.E) :
    x ∈ W.family.carrier ↑W.B := by
  rcases Finset.mem_union.1 hx with h | h
  · exact Set.mem_union_left _ (Finset.mem_coe.2 h)
  · exact Set.mem_union_right _ (W.hE x h)

/-- The witness set has distinct pair products (via the structural
theorem `productSidon_carrier`). -/
lemma pairProductsDistinct : PairProductsDistinct (W.B ∪ W.E) := by
  intro a ha b hb c hc d hd hab hcd heq
  exact W.family.strict_pairs_distinct (fun p hp => W.hBprime p hp) W.hsep W.hsafe
    (W.mem_carrier ha) (W.mem_carrier hb) (W.mem_carrier hc) (W.mem_carrier hd)
    hab hcd heq

/-- Baseline and edge products never coincide (primes vs. semiprimes). -/
lemma disjoint_B_E : Disjoint W.B W.E := by
  rw [Finset.disjoint_left]
  intro m hmB hmE
  obtain ⟨i, p, q, hadj, rfl⟩ := W.hE m hmE
  exact semiprime_not_prime (W.family.prime_of_adj i p q hadj)
    (BandFamily.prime_right hadj) (W.hBprime _ hmB)

/-- The construction contributes its full size to `erdosF`. -/
lemma card_le_erdosF : W.B.card + W.E.card ≤ erdosF n := by
  have hsub : W.B ∪ W.E ⊆ Finset.Icc 1 n :=
    Finset.union_subset (fun p hp => W.hBn p hp) (fun m hm => W.hEn m hm)
  have hcard : (W.B ∪ W.E).card = W.B.card + W.E.card :=
    Finset.card_union_of_disjoint W.disjoint_B_E
  calc W.B.card + W.E.card = (W.B ∪ W.E).card := hcard.symm
    _ ≤ erdosF n := erdosF_ge hsub W.pairProductsDistinct

end ConstructionWitness

/-! ## Unconditional baseline: `F(n) ≥ π(n)` -/

/-- The empty band family (no edges in any band). -/
def emptyFamily : BandFamily ℕ where
  Adj _ _ _ := False
  symm _ _ _ h := h
  loopless _ _ h := h
  prime_of_adj _ _ _ h := h.elim
  c4free _ _ _ _ _ _ _ _ _ _ _ h _ _ _ := h

/-- The primes alone witness `F(n) ≥ π(n)` — an unconditional sanity
theorem exercising the whole pipeline. -/
theorem erdosF_ge_primeCounting (n : ℕ) : Nat.primeCounting n ≤ erdosF n := by
  classical
  let W : ConstructionWitness n :=
    { family := emptyFamily
      B := (Finset.Icc 1 n).filter Nat.Prime
      E := ∅
      hBprime := fun p hp => (Finset.mem_filter.1 hp).2
      hsep := fun i j p hi _ => by obtain ⟨q, h⟩ := hi; exact h.elim
      hsafe := fun i p _ hsup => by obtain ⟨q, h⟩ := hsup; exact h
      hE := fun m hm => absurd hm (Finset.notMem_empty m)
      hBn := fun p hp => (Finset.mem_filter.1 hp).1
      hEn := fun m hm => absurd hm (Finset.notMem_empty m) }
  have := W.card_le_erdosF
  simpa [W, card_primes_Icc n] using this

/-! ## Baseline accounting (proven, not assumed) -/

/-- A band assembly: a band family with separated supports, support
enclosure `S`, and edge products `E` inside `{1,…,n}`.  The baseline is
*not* part of the data — it is constructed below. -/
structure BandAssembly (n : ℕ) where
  family : BandFamily ℕ
  hsep : family.Separated
  /-- support enclosure: every vertex of every band lies in `S` -/
  S : Finset ℕ
  hS : ∀ p i, family.InSupport i p → p ∈ S
  E : Finset ℕ
  hE : ∀ m ∈ E, m ∈ family.edgeProducts
  hEn : ∀ m ∈ E, m ∈ Finset.Icc 1 n

/-- Build a full witness from an assembly by taking
`B := {primes ≤ n} \ S`: safety is automatic. -/
def BandAssembly.toWitness {n : ℕ} (A : BandAssembly n) : ConstructionWitness n where
  family := A.family
  B := ((Finset.Icc 1 n).filter Nat.Prime) \ A.S
  E := A.E
  hBprime := fun p hp =>
    (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
  hsep := A.hsep
  hsafe := by
    intro i p hp hsup
    exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).2 (A.hS p i hsup)
  hE := A.hE
  hBn := fun p hp => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1
  hEn := A.hEn

/-- **Baseline accounting**: removing the support enclosure costs at most
`|S|` primes. -/
lemma BandAssembly.primeCounting_le_card_B {n : ℕ} (A : BandAssembly n) :
    Nat.primeCounting n ≤ A.toWitness.B.card + A.S.card := by
  have h := Finset.card_le_card_sdiff_add_card
    (s := (Finset.Icc 1 n).filter Nat.Prime) (t := A.S)
  rw [card_primes_Icc n] at h
  exact h

/-! ## The analytic bridge and the final statements -/

/-- The normalizing scale `X_n = n^{3/4} / (log n)^{3/2}`. -/
noncomputable def scale (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2)

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

lemma scale_nonneg (n : ℕ) : 0 ≤ scale n := by
  unfold scale
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Real.rpow_nonneg (log_nat_nonneg n) _)

/-- **The analytic bridge at level `C`** (the precisely delimited remaining
gap): for every ε > 0 and all large `n` there is a band assembly whose
support enclosure is `ε`-small and whose edge count realizes the
coefficient `C` up to `ε`.  On paper: PNT in the band windows +
KST-density C₄-free graphs on the hyperbola-restricted candidate pairs. -/
def AnalyticBridgeAt (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ A : BandAssembly n,
      (A.S.card : ℝ) ≤ ε * scale n ∧
      (C - ε) * scale n ≤ (A.E.card : ℝ)

/-- The bridge at the 12-band-plus-tail coefficient `C12`. -/
def AnalyticBridge : Prop := AnalyticBridgeAt C12

/-- Conditional lower bound at every level `c < C`. -/
theorem erdosF_lower_of_bridge {C : ℝ} (H : AnalyticBridgeAt C) {c : ℝ}
    (hc : c < C) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) + c * scale n ≤ (erdosF n : ℝ) := by
  set ε := (C - c) / 2 with hε
  have hεpos : 0 < ε := by simp only [hε]; linarith
  filter_upwards [H ε hεpos] with n hn
  obtain ⟨A, hS, hE⟩ := hn
  set W := A.toWitness
  have hπ : (Nat.primeCounting n : ℝ) ≤ (W.B.card : ℝ) + A.S.card := by
    exact_mod_cast A.primeCounting_le_card_B
  have hF : (W.B.card : ℝ) + (W.E.card : ℝ) ≤ (erdosF n : ℝ) := by
    exact_mod_cast W.card_le_erdosF
  have hEW : (C - ε) * scale n ≤ (W.E.card : ℝ) := hE
  have hkey : (Nat.primeCounting n : ℝ) + c * scale n
      = ((Nat.primeCounting n : ℝ) - ε * scale n) + (C - ε) * scale n := by
    simp only [hε]; ring
  linarith

/-- **The final statement**: assuming the analytic bridge, for every
`c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2}  ≤  F(n)` .

This is `F(n) ≥ π(n) + (3.499 − o(1)) n^{3/4} (log n)^{−3/2}` in its
standard quantifier form. -/
theorem erdosF_lower_3499 (H : AnalyticBridge) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_of_bridge H (hc.trans C12_gt_3499)

end Erdos425
