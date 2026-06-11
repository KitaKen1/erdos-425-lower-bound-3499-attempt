/-
# The embedding (averaging) lemma — the KST transfer step

This file removes the strongest part of the analytic bridge.  Previously we
had to *assume* that a C₄-free graph with many edges exists **on the band
primes, using only hyperbola-allowed pairs**.  Here we prove in Lean:

**Lemma.**  Let `R` be any loopless, symmetric, C₄-free graph on a finite
vertex type `V`, let `A` be a set of primes with `|A| = |V|`, and let
`allowed` be any symmetric constraint on pairs of naturals.  Then there is
an injective embedding of `V` into `A` such that the image graph,
restricted to allowed pairs, is a band (in the sense of `BandFamily`) whose
edge-product set `E` satisfies

  `orderedEdgeCount R * allowedPairCount A allowed
      ≤ 2 * |E| * (|A|·(|A|−1))` .

In other words: an **abstract** dense C₄-free graph (e.g. a polarity graph
of PG(2,q)) plus a **count** of allowed pairs automatically yields the
band graphs that the construction needs — the hyperbola constraint costs
exactly the allowed-pair density, as the paper argument claims.

Proof: averaging over all bijections `V ≃ A`.  For a uniformly random
bijection the image of a fixed pair is uniform over pairs of `A`
(proved by composing with permutations of `A`, no probability theory
needed — everything is finite double counting).  Some bijection therefore
achieves at least the average number of allowed edges; its image graph is
C₄-free because C₄-freeness pulls back along injections.

No axioms, no `sorry`.
-/
import Erdos425.Sidon
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos425

open Finset

/-! ## Counting definitions -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of *ordered* edges of a decidable relation on a fintype. -/
def orderedEdgeCount (R : V → V → Prop) [DecidableRel R] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).card

/-- Number of *ordered* allowed pairs of distinct elements of `A`. -/
def allowedPairCount (A : Finset ℕ) (allowed : ℕ → ℕ → Prop)
    [DecidableRel allowed] : ℕ :=
  (A.offDiag.filter fun pq => allowed pq.1 pq.2).card

/-- Products of two primes determine the pair up to order. -/
lemma prime_pair_mul_inj {p q p' q' : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime) (h : p * q = p' * q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hmem : ∀ x ∈ ({p, q} : Multiset ℕ), Nat.Prime x := by
    intro x hx
    rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.1 hx with hx | hx
    · rw [hx]; exact hp
    · rw [Multiset.mem_singleton.1 hx]; exact hq
  have hmem' : ∀ x ∈ ({p', q'} : Multiset ℕ), Nat.Prime x := by
    intro x hx
    rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.1 hx with hx | hx
    · rw [hx]; exact hp'
    · rw [Multiset.mem_singleton.1 hx]; exact hq'
  have := prime_multiset_prod_inj {p, q} {p', q'} hmem hmem'
    (by rwa [Multiset.prod_pair, Multiset.prod_pair])
  exact pair_eq_pair this

/-! ## Two-point transitivity of the symmetric group -/

/-- For any two ordered pairs of distinct points there is a permutation
carrying one to the other. -/
lemma exists_equiv_pair {α : Type*} [DecidableEq α] {x y x' y' : α}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∃ τ : α ≃ α, τ x = x' ∧ τ y = y' := by
  classical
  set e₁ := Equiv.swap x x' with he₁
  have h1 : e₁ x = x' := Equiv.swap_apply_left x x'
  set y₁ := e₁ y with hy₁
  have hy₁x' : y₁ ≠ x' := by
    intro h
    apply hxy
    have hyx : e₁ y = e₁ x := by rw [← hy₁, h, h1]
    exact (e₁.injective hyx).symm
  refine ⟨e₁.trans (Equiv.swap y₁ y'), ?_, ?_⟩
  · have hx'ne : x' ≠ y₁ := fun h => hy₁x' h.symm
    simp only [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hx'ne hx'y'
  · simp only [Equiv.trans_apply, ← hy₁]
    exact Equiv.swap_apply_left y₁ y'

section Embedding

variable {A : Finset ℕ}

local notation "α" => {x // x ∈ A}

/-! ## Fiber counting over bijections -/

/-- Fibers of `σ ↦ (σ i, σ j)` over distinct pairs all have the same size. -/
lemma fiber_card_constant (i j : V) {x y x' y' : α} (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = (x, y)).card =
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = (x', y')).card := by
  obtain ⟨τ, hτx, hτy⟩ := exists_equiv_pair hxy hx'y'
  refine Finset.card_bij' (fun σ _ => σ.trans τ) (fun ρ _ => ρ.trans τ.symm)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
    exact ⟨by rw [Equiv.trans_apply, hσ.1, hτx], by rw [Equiv.trans_apply, hσ.2, hτy]⟩
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hρ ⊢
    constructor
    · rw [Equiv.trans_apply, hρ.1, ← hτx, τ.symm_apply_apply]
    · rw [Equiv.trans_apply, hρ.2, ← hτy, τ.symm_apply_apply]
  · intro σ _
    ext v
    simp
  · intro ρ _
    ext v
    simp

/-- The set of allowed subtype pairs. -/
def allowedSubPairs (allowed : ℕ → ℕ → Prop) [DecidableRel allowed] :
    Finset (α × α) :=
  ((Finset.univ : Finset α).offDiag.filter
    fun p => allowed (p.1.1 : ℕ) (p.2.1 : ℕ))

/-- `allowedSubPairs` has the same size as `allowedPairCount`. -/
lemma allowedSubPairs_card (allowed : ℕ → ℕ → Prop) [DecidableRel allowed] :
    (allowedSubPairs (A := A) allowed).card = allowedPairCount A allowed := by
  apply Finset.card_bij (fun p _ => ((p.1.1 : ℕ), (p.2.1 : ℕ)))
  · rintro ⟨x, y⟩ hp
    simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and] at hp
    simp only [allowedPairCount, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨x.2, y.2, fun h => hp.1 (Subtype.ext h)⟩, hp.2⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rintro ⟨p, q⟩ hpq
    simp only [allowedPairCount, Finset.mem_filter, Finset.mem_offDiag] at hpq
    refine ⟨(⟨p, hpq.1.1⟩, ⟨q, hpq.1.2.1⟩), ?_, rfl⟩
    simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨fun h => hpq.1.2.2 (congrArg Subtype.val h), hpq.2⟩

variable (allowed : ℕ → ℕ → Prop) [DecidableRel allowed]

/-- **Per-pair averaging identity**: for any fixed `i ≠ j`,

  `#{σ | allowed (σ i) (σ j)} · (M² − M) = (#allowed pairs) · #(V ≃ A)` . -/
lemma count_allowed_mul (i j : V) (hij : i ≠ j) :
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card *
      ((Finset.univ : Finset α).offDiag).card =
    (allowedSubPairs (A := A) allowed).card *
      (Finset.univ : Finset (V ≃ α)).card := by
  classical
  rcases Finset.eq_empty_or_nonempty
    ((Finset.univ : Finset α).offDiag) with hOD | hOD
  · -- fewer than two elements: both sides vanish
    have hsub : allowedSubPairs (A := A) allowed = ∅ := by
      unfold allowedSubPairs
      rw [hOD, Finset.filter_empty]
    rw [hsub, hOD, Finset.card_empty, Nat.mul_zero, Nat.zero_mul]
  · obtain ⟨p₀, hp₀⟩ := hOD
    set fib : α × α → ℕ := fun p =>
      ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = p).card with hfib
    -- constancy of fibers
    have hconst : ∀ p ∈ ((Finset.univ : Finset α).offDiag), fib p = fib p₀ := by
      rintro ⟨px, py⟩ hp
      have hp' : px ≠ py := (Finset.mem_offDiag.1 hp).2.2
      have hp₀' : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.1 hp₀).2.2
      exact fiber_card_constant i j hp' hp₀'
    -- total count, fiberwise
    have htotal : (Finset.univ : Finset (V ≃ α)).card =
        ((Finset.univ : Finset α).offDiag).card * fib p₀ := by
      have h1 : (Finset.univ : Finset (V ≃ α)).card =
          ∑ p ∈ ((Finset.univ : Finset α).offDiag), fib p := by
        apply Finset.card_eq_sum_card_fiberwise
          (f := fun σ : V ≃ α => ((σ i : α), (σ j : α)))
        intro σ _
        exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h => hij (σ.injective h)⟩
      rw [h1]
      exact Finset.sum_const_nat hconst
    -- allowed count, fiberwise
    have hallowed : ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card =
        (allowedSubPairs (A := A) allowed).card * fib p₀ := by
      have h1 : ((Finset.univ : Finset (V ≃ α)).filter
          fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card =
          ∑ p ∈ allowedSubPairs (A := A) allowed,
            (((Finset.univ : Finset (V ≃ α)).filter
              fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).filter
                fun σ => ((σ i : α), (σ j : α)) = p).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro σ hσ
        have hσ' : allowed ((σ i : ℕ)) ((σ j : ℕ)) := (Finset.mem_filter.1 hσ).2
        unfold allowedSubPairs
        exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
          ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hij (σ.injective h)⟩, hσ'⟩
      have h2 : ∀ p ∈ allowedSubPairs (A := A) allowed,
          (((Finset.univ : Finset (V ≃ α)).filter
            fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).filter
              fun σ => ((σ i : α), (σ j : α)) = p).card = fib p := by
        intro p hp
        simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
          Finset.mem_univ, true_and] at hp
        rw [hfib]
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro σ _
        constructor
        · rintro ⟨-, h⟩
          exact h
        · intro h
          refine ⟨?_, h⟩
          have h1 : (σ i : α) = p.1 := congrArg Prod.fst h
          have h2 : (σ j : α) = p.2 := congrArg Prod.snd h
          rw [show ((σ i : ℕ)) = ((p.1 : α) : ℕ) from congrArg Subtype.val h1,
            show ((σ j : ℕ)) = ((p.2 : α) : ℕ) from congrArg Subtype.val h2]
          exact hp.2
      rw [h1, Finset.sum_congr rfl h2]
      have h3 : ∀ p ∈ allowedSubPairs (A := A) allowed, fib p = fib p₀ := by
        intro p hp
        apply hconst
        simp only [allowedSubPairs, Finset.mem_filter] at hp
        exact hp.1
      exact Finset.sum_const_nat h3
    rw [hallowed, htotal]
    ring

/-! ## The averaging bound -/

variable (R : V → V → Prop) [DecidableRel R]

/-- The number of `R`-edges that an embedding `σ` sends to allowed pairs. -/
def goodCount (σ : V ≃ α) : ℕ :=
  (((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
    fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card

/-- **Averaging**: some embedding catches at least the average number of
allowed edges. -/
lemma exists_good_embedding (hcard : Fintype.card V = A.card)
    (hloop : ∀ i, ¬ R i i) :
    ∃ σ : V ≃ α, orderedEdgeCount R * allowedPairCount A allowed ≤
      goodCount allowed R σ * ((Finset.univ : Finset α).offDiag).card := by
  classical
  have hNE : Nonempty (V ≃ α) :=
    ⟨Fintype.equivOfCardEq (by rwa [Fintype.card_coe])⟩
  set edges : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter (fun ij => R ij.1 ij.2) with hedges
  -- the global double count
  have hglobal :
      (∑ σ : V ≃ α, goodCount allowed R σ) *
        ((Finset.univ : Finset α).offDiag).card =
      orderedEdgeCount R * allowedPairCount A allowed *
        (Finset.univ : Finset (V ≃ α)).card := by
    have hswap : (∑ σ : V ≃ α, goodCount allowed R σ) =
        ∑ ij ∈ edges,
          ((Finset.univ : Finset (V ≃ α)).filter
            fun σ => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card := by
      have h1 : ∀ σ : V ≃ α, goodCount allowed R σ =
          ∑ ij ∈ edges,
            if allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ)) then 1 else 0 := by
        intro σ
        rw [goodCount, Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ij _ => (Finset.card_filter _ _).symm
    calc (∑ σ : V ≃ α, goodCount allowed R σ) *
          ((Finset.univ : Finset α).offDiag).card
        = ∑ ij ∈ edges,
            ((Finset.univ : Finset (V ≃ α)).filter
              fun σ => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card *
            ((Finset.univ : Finset α).offDiag).card := by
          rw [hswap, Finset.sum_mul]
      _ = ∑ _ij ∈ edges,
            (allowedSubPairs (A := A) allowed).card *
              (Finset.univ : Finset (V ≃ α)).card := by
          apply Finset.sum_congr rfl
          intro ij hij
          rw [hedges] at hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          exact count_allowed_mul allowed ij.1 ij.2 (fun h => hloop ij.1 (h ▸ hij))
      _ = edges.card * ((allowedSubPairs (A := A) allowed).card *
            (Finset.univ : Finset (V ≃ α)).card) :=
          Finset.sum_const_nat fun _ _ => rfl
      _ = orderedEdgeCount R * allowedPairCount A allowed *
            (Finset.univ : Finset (V ≃ α)).card := by
          rw [allowedSubPairs_card]
          unfold orderedEdgeCount
          rw [hedges]
          ring
  -- pigeonhole: some σ reaches the average
  by_contra hcon
  push Not at hcon
  have hbound : ∀ σ : V ≃ α,
      goodCount allowed R σ * ((Finset.univ : Finset α).offDiag).card + 1 ≤
        orderedEdgeCount R * allowedPairCount A allowed := by
    intro σ
    exact hcon σ
  have hEA : 0 < orderedEdgeCount R * allowedPairCount A allowed := by
    rcases Nat.eq_zero_or_pos (orderedEdgeCount R * allowedPairCount A allowed)
      with h0 | h
    · have := hbound hNE.some
      omega
    · exact h
  have hsum : (∑ σ : V ≃ α, goodCount allowed R σ) *
      ((Finset.univ : Finset α).offDiag).card ≤
      (orderedEdgeCount R * allowedPairCount A allowed - 1) *
        (Finset.univ : Finset (V ≃ α)).card := by
    rw [Finset.sum_mul]
    calc ∑ σ : V ≃ α, goodCount allowed R σ *
          ((Finset.univ : Finset α).offDiag).card
        ≤ ∑ _σ : V ≃ α, (orderedEdgeCount R * allowedPairCount A allowed - 1) := by
          apply Finset.sum_le_sum
          intro σ _
          have := hbound σ
          omega
      _ = (orderedEdgeCount R * allowedPairCount A allowed - 1) *
            (Finset.univ : Finset (V ≃ α)).card := by
          rw [Finset.sum_const_nat fun _ _ => rfl, Nat.mul_comm]
  rw [hglobal] at hsum
  have hcardpos : 0 < (Finset.univ : Finset (V ≃ α)).card :=
    Finset.card_pos.2 ⟨hNE.some, Finset.mem_univ _⟩
  have hle := Nat.le_of_mul_le_mul_right hsum hcardpos
  omega

/-! ## Packaging the image graph as a band -/

/-- The image band of an embedding: edges of `R` mapped through `σ`,
restricted to allowed pairs. -/
def embedBand (σ : V ≃ α) (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (hallow : ∀ p q, allowed p q → allowed q p)
    (hA : ∀ p ∈ A, Nat.Prime p) : BandFamily Unit where
  Adj _ p q := allowed p q ∧ ∃ i j : V, R i j ∧ (σ i : ℕ) = p ∧ (σ j : ℕ) = q
  symm := by
    rintro _ p q ⟨hal, i, j, hR, hi, hj⟩
    exact ⟨hallow p q hal, j, i, hsymmR i j hR, hj, hi⟩
  loopless := by
    rintro _ p ⟨-, i, j, hR, hi, hj⟩
    have : σ i = σ j := Subtype.ext (hi.trans hj.symm)
    exact hloop i ((σ.injective this) ▸ hR)
  prime_of_adj := by
    rintro _ p q ⟨-, i, j, -, hi, -⟩
    exact hi ▸ hA _ (σ i).2
  c4free := by
    rintro _ w x y z hwx hwy hwz hxy hxz hyz
      ⟨-, i₁, j₁, hR1, hi₁, hj₁⟩ ⟨-, i₂, j₂, hR2, hi₂, hj₂⟩
      ⟨-, i₃, j₃, hR3, hi₃, hj₃⟩ ⟨-, i₄, j₄, hR4, hi₄, hj₄⟩
    -- match shared endpoints through injectivity of σ
    have e21 : i₂ = j₁ := σ.injective (Subtype.ext (hi₂.trans hj₁.symm))
    have e32 : i₃ = j₂ := σ.injective (Subtype.ext (hi₃.trans hj₂.symm))
    have e43 : i₄ = j₃ := σ.injective (Subtype.ext (hi₄.trans hj₃.symm))
    have e14 : i₁ = j₄ := σ.injective (Subtype.ext (hi₁.trans hj₄.symm))
    -- distinctness of the four source vertices
    have d1 : i₁ ≠ j₁ := fun h => hwx (by rw [← hi₁, ← hj₁, h])
    have d2 : i₁ ≠ j₂ := fun h => hwy (by rw [← hi₁, ← hj₂, h])
    have d3 : i₁ ≠ j₃ := fun h => hwz (by rw [← hi₁, ← hj₃, h])
    have d4 : j₁ ≠ j₂ := fun h => hxy (by rw [← hj₁, ← hj₂, h])
    have d5 : j₁ ≠ j₃ := fun h => hxz (by rw [← hj₁, ← hj₃, h])
    have d6 : j₂ ≠ j₃ := fun h => hyz (by rw [← hj₂, ← hj₃, h])
    apply hc4 i₁ j₁ j₂ j₃ d1 d2 d3 d4 d5 d6
    · exact hR1
    · rw [← e21]; exact hR2
    · rw [← e32]; exact hR3
    · rw [e43, ← e14] at hR4; exact hR4

/-! ## The main theorem -/

/-- **Embedding lemma (KST transfer).**  Any abstract loopless symmetric
C₄-free graph `R` on `|A|` vertices can be embedded onto a set `A` of
primes so that, keeping only `allowed` pairs, one obtains a band whose
edge-product set `E` satisfies

  `orderedEdgeCount R · allowedPairCount A allowed ≤ 2·|E|·(|A|²−|A|)` .

Together with a dense C₄-free graph (`orderedEdgeCount ≈ N^{3/2}`) and an
allowed-pair count, this yields the per-band edge numbers of the 12-band
construction with no further graph hypotheses. -/
theorem exists_band_of_graph
    (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (hA : ∀ p ∈ A, Nat.Prime p)
    (hcard : Fintype.card V = A.card)
    (hallow : ∀ p q, allowed p q → allowed q p) :
    ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A) ∧
      (∀ p q, b.Adj () p q → allowed p q) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts) ∧
      orderedEdgeCount R * allowedPairCount A allowed ≤
        2 * E.card * (A.card * A.card - A.card) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_good_embedding allowed R hcard hloop
  refine ⟨embedBand allowed R σ hsymmR hloop hc4 hallow hA,
    (((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
      fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).image
        fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ), ?_, ?_, ?_, ?_⟩
  · -- support is inside A
    rintro p ⟨q, -, i, j, -, hi, -⟩
    exact hi ▸ (σ i).2
  · -- edges are allowed
    rintro p q ⟨hal, -⟩
    exact hal
  · -- E consists of edge products
    intro m hm
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨(), _, _, ⟨hij.2, ij.1, ij.2, hij.1, rfl, rfl⟩, rfl⟩
  · -- the count
    -- each product has at most 2 ordered preimages
    have himg : goodCount allowed R σ ≤ 2 *
        ((((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
          fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).image
            fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ)).card := by
      apply Finset.card_le_mul_card_image
      intro m hm
      obtain ⟨ij₀, hij₀, hm₀⟩ := Finset.mem_image.1 hm
      have hsub : ((((Finset.univ : Finset (V × V)).filter
          fun ij => R ij.1 ij.2).filter
            fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).filter
              fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ) = m) ⊆
          {ij₀, (ij₀.2, ij₀.1)} := by
        intro ij hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij hij₀
        have hprod : (σ ij.1 : ℕ) * (σ ij.2 : ℕ) =
            (σ ij₀.1 : ℕ) * (σ ij₀.2 : ℕ) := by rw [hij.2, hm₀]
        have hprime : ∀ v : V, Nat.Prime ((σ v : ℕ)) := fun v => hA _ (σ v).2
        rcases prime_pair_mul_inj (hprime ij.1) (hprime ij.2)
          (hprime ij₀.1) (hprime ij₀.2) hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : ij.1 = ij₀.1 := σ.injective (Subtype.ext h1)
          have e2 : ij.2 = ij₀.2 := σ.injective (Subtype.ext h2)
          simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
        · have e1 : ij.1 = ij₀.2 := σ.injective (Subtype.ext h1)
          have e2 : ij.2 = ij₀.1 := σ.injective (Subtype.ext h2)
          simp [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, e1, e2]
      calc ((((Finset.univ : Finset (V × V)).filter
            fun ij => R ij.1 ij.2).filter
              fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).filter
                fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ) = m).card
          ≤ ({ij₀, (ij₀.2, ij₀.1)} : Finset (V × V)).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    -- offDiag size over the subtype
    have hOD : ((Finset.univ : Finset α).offDiag).card =
        A.card * A.card - A.card := by
      have : ((Finset.univ : Finset α)).offDiag.card =
          (Finset.univ : Finset α).card * (Finset.univ : Finset α).card -
            (Finset.univ : Finset α).card := Finset.offDiag_card _
      simpa [Finset.card_univ, Fintype.card_coe] using this
    calc orderedEdgeCount R * allowedPairCount A allowed
        ≤ goodCount allowed R σ *
            ((Finset.univ : Finset α).offDiag).card := hσ
      _ ≤ (2 * _) * ((Finset.univ : Finset α).offDiag).card :=
          Nat.mul_le_mul_right _ himg
      _ = 2 * _ * (A.card * A.card - A.card) := by rw [hOD]

end Embedding

end Erdos425
