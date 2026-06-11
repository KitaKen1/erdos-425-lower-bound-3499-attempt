/-
# Gluing single bands into a separated family

This file decomposes the analytic bridge one level further: instead of
assuming the existence of one global band assembly, it suffices to provide
**individual bands** (each a `BandFamily Unit` — one graph, no inter-band
structure) whose support enclosures are pairwise disjoint.  Everything
inter-band is *proven* here:

* `glueFamilies` — the combined `BandFamily ℕ`;
* separation of the glued family from disjointness of the enclosures;
* pairwise disjointness of the edge-product sets (via unique
  factorization: a semiprime cannot belong to two bands with disjoint
  supports), hence additivity of the edge counts;
* `analyticBridge_of_pieceBridge` — the reduction `PieceBridge →
  AnalyticBridge`, so the final theorem `erdosF_lower_3499` now follows
  from per-band data.

No axioms, no `sorry`.
-/
import Erdos425.Asymptotic
import Erdos425.Embedding
import Erdos425.CoefficientExt

namespace Erdos425

open Filter

variable {k : ℕ} {bs : Fin k → BandFamily Unit}

/-- Glue `k` single bands into one `ℕ`-indexed band family (indices `≥ k`
are empty). -/
def glueFamilies (k : ℕ) (bs : Fin k → BandFamily Unit) : BandFamily ℕ where
  Adj m p q := ∃ h : m < k, (bs ⟨m, h⟩).Adj () p q
  symm := by
    rintro m p q ⟨h, hadj⟩
    exact ⟨h, (bs ⟨m, h⟩).symm () p q hadj⟩
  loopless := by
    rintro m p ⟨h, hadj⟩
    exact (bs ⟨m, h⟩).loopless () p hadj
  prime_of_adj := by
    rintro m p q ⟨h, hadj⟩
    exact (bs ⟨m, h⟩).prime_of_adj () p q hadj
  c4free := by
    rintro m w x y z h1 h2 h3 h4 h5 h6 ⟨hk, a1⟩ ⟨hk2, a2⟩ ⟨hk3, a3⟩ ⟨hk4, a4⟩
    exact (bs ⟨m, hk⟩).c4free () w x y z h1 h2 h3 h4 h5 h6 a1 a2 a3 a4

lemma glue_inSupport {m : ℕ} {p : ℕ} :
    (glueFamilies k bs).InSupport m p ↔ ∃ h : m < k, (bs ⟨m, h⟩).InSupport () p := by
  constructor
  · rintro ⟨q, h, hadj⟩
    exact ⟨h, q, hadj⟩
  · rintro ⟨h, q, hadj⟩
    exact ⟨q, h, hadj⟩

/-- Separation of the glued family from disjoint support enclosures. -/
lemma glue_separated (S : Fin k → Finset ℕ)
    (hS : ∀ i p, (bs i).InSupport () p → p ∈ S i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    (glueFamilies k bs).Separated := by
  intro m m' p hm hm'
  obtain ⟨hk, hsup⟩ := glue_inSupport.1 hm
  obtain ⟨hk', hsup'⟩ := glue_inSupport.1 hm'
  by_contra hne
  have hfin : (⟨m, hk⟩ : Fin k) ≠ ⟨m', hk'⟩ := by
    intro h
    exact hne (congrArg Fin.val h)
  exact Finset.disjoint_left.1 (hdisj _ _ hfin)
    (hS ⟨m, hk⟩ p hsup) (hS ⟨m', hk'⟩ p hsup')

/-- Edge products of a piece are edge products of the glued family. -/
lemma glue_edgeProducts_mem {i : Fin k} {m : ℕ}
    (h : m ∈ (bs i).edgeProducts) :
    m ∈ (glueFamilies k bs).edgeProducts := by
  obtain ⟨u, p, q, hadj, rfl⟩ := h
  exact ⟨i.val, p, q, ⟨i.isLt, hadj⟩, rfl⟩

/-- A semiprime cannot be an edge product of two bands with disjoint
support enclosures (unique factorization). -/
lemma glue_E_pairwise_disjoint (S E : Fin k → Finset ℕ)
    (hS : ∀ i p, (bs i).InSupport () p → p ∈ S i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hE : ∀ i, ∀ m ∈ E i, m ∈ (bs i).edgeProducts) :
    ∀ i j : Fin k, i ≠ j → Disjoint (E i) (E j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro m hmi hmj
  obtain ⟨u, p, q, hadj, heq⟩ := hE i m hmi
  obtain ⟨u', p', q', hadj', heq'⟩ := hE j m hmj
  have hprod : p * q = p' * q' := by rw [← heq, ← heq']
  have hp : p.Prime := (bs i).prime_of_adj () p q hadj
  have hq : q.Prime := BandFamily.prime_right hadj
  have hp' : p'.Prime := (bs j).prime_of_adj () p' q' hadj'
  have hq' : q'.Prime := BandFamily.prime_right hadj'
  have hpSi : p ∈ S i := hS i p (BandFamily.inSupport_left hadj)
  have hqSi : q ∈ S i := hS i q (BandFamily.inSupport_right hadj)
  have hp'Sj : p' ∈ S j := hS j p' (BandFamily.inSupport_left hadj')
  rcases prime_pair_mul_inj hp hq hp' hq' hprod with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Finset.disjoint_left.1 (hdisj i j hij) (h1 ▸ hpSi) hp'Sj
  · exact Finset.disjoint_left.1 (hdisj i j hij) (h1 ▸ hpSi)
      (hS j q' (BandFamily.inSupport_right hadj'))

/-! ## The per-piece bridge -/

/-- **The piece bridge**: for every ε > 0 and all large `n` there are
finitely many *individual* bands — each just one symmetric loopless
C₄-free prime-labelled graph — with pairwise disjoint support enclosures,
edge products in `{1,…,n}`, total enclosure size ≤ ε·X_n, and total edge
count ≥ (C12 − ε)·X_n.  All inter-band structure is derived, not assumed. -/
def PieceBridgeAt (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (k : ℕ) (bs : Fin k → BandFamily Unit) (S E : Fin k → Finset ℕ),
      (∀ i p, (bs i).InSupport () p → p ∈ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, ∀ m ∈ E i, m ∈ (bs i).edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      ((∑ i, ((S i).card : ℝ)) ≤ ε * scale n) ∧
      ((C - ε) * scale n ≤ (∑ i, ((E i).card : ℝ)))

/-- The piece bridge at the 12-band-plus-tail coefficient. -/
def PieceBridge : Prop := PieceBridgeAt C12

/-- **Gluing reduction**: the piece bridge implies the analytic bridge,
at every coefficient level. -/
theorem analyticBridge_of_pieceBridge {C : ℝ} (H : PieceBridgeAt C) :
    AnalyticBridgeAt C := by
  intro ε hε
  filter_upwards [H ε hε] with n hn
  obtain ⟨k, bs, S, E, hS, hdisj, hE, hScard, hEcard⟩ := hn
  classical
  refine ⟨{ family := glueFamilies k bs
            hsep := glue_separated S hS hdisj
            S := Finset.univ.biUnion S
            hS := ?_
            E := Finset.univ.biUnion E
            hE := ?_
            hEn := ?_ }, ?_, ?_⟩
  · -- support enclosure
    intro p m hsup
    obtain ⟨h, hsup'⟩ := glue_inSupport.1 hsup
    exact Finset.mem_biUnion.2 ⟨⟨m, h⟩, Finset.mem_univ _, hS _ p hsup'⟩
  · -- edge products
    intro m hm
    obtain ⟨i, -, hmi⟩ := Finset.mem_biUnion.1 hm
    exact glue_edgeProducts_mem ((hE i m hmi).1)
  · -- range
    intro m hm
    obtain ⟨i, -, hmi⟩ := Finset.mem_biUnion.1 hm
    exact (hE i m hmi).2
  · -- enclosure size
    calc ((Finset.univ.biUnion S).card : ℝ)
        ≤ ((∑ i, (S i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i, ((S i).card : ℝ) := by push_cast; rfl
      _ ≤ ε * scale n := hScard
  · -- edge count
    have hcard : (Finset.univ.biUnion E).card = ∑ i, (E i).card :=
      Finset.card_biUnion (fun i _ j _ hij =>
        glue_E_pairwise_disjoint S E hS hdisj (fun i m hm => (hE i m hm).1) i j hij)
    calc (C - ε) * scale n
        ≤ ∑ i, ((E i).card : ℝ) := hEcard
      _ = (((Finset.univ.biUnion E).card : ℕ) : ℝ) := by rw [hcard]; push_cast; rfl

/-- **The final statement from per-band pieces**: assuming only the piece
bridge, for every `c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_of_pieces (H : PieceBridge) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499 (analyticBridge_of_pieceBridge H) hc

/-- **Tail-free final statement**: with the layered tail replaced by the
8 explicit cascade bands (so all pieces are of the uniform band type), the
piece bridge at level `C20` already gives every `c < 3.499`. -/
theorem erdosF_lower_3499_of_uniform_pieces (H : PieceBridgeAt C20)
    {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_of_bridge (analyticBridge_of_pieceBridge H)
    (hc.trans C20_gt_3499)

/-! ## From an abstract C₄-free graph to a piece -/

/-- **Piece generator**: an *abstract* loopless symmetric C₄-free graph `R`
on `|A|` vertices, where `A` is any set of primes, yields a piece for the
bridge — support inside `A`, all edge products ≤ `n`, and edge count
governed by `orderedEdgeCount R` and the number of hyperbola-allowed pairs
of `A`.  This is the formal interface between the KST transfer
(`exists_band_of_graph`) and `PieceBridge`: the only data still to be
supplied per band are an abstract dense C₄-free graph and the two counts
(both classical analytic facts: ER polarity graphs and PNT-type sums). -/
theorem piece_of_abstract_graph (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hcard : Fintype.card V = A.card) :
    ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      orderedEdgeCount R * allowedPairCount A (fun p q => p * q ≤ n) ≤
        2 * E.card * (A.card * A.card - A.card) := by
  classical
  obtain ⟨b, E, hsup, hadj_allowed, hEprod, hcount⟩ :=
    exists_band_of_graph (A := A) (fun p q => p * q ≤ n) R hsymmR hloop hc4 hA hcard
      (fun p q h => by simpa [Nat.mul_comm q p] using h)
  refine ⟨b, E, hsup, ?_, hcount⟩
  intro m hm
  refine ⟨hEprod m hm, ?_⟩
  obtain ⟨u, p, q, hadj, rfl⟩ := hEprod m hm
  have hle : p * q ≤ n := hadj_allowed p q hadj
  have hp : p.Prime := b.prime_of_adj u p q hadj
  have hq : q.Prime := BandFamily.prime_right hadj
  exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hp.pos.ne' hq.pos.ne'), hle⟩

end Erdos425
