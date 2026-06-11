/-
# The polarity graph ER_q: a dense C₄-free graph, fully formalized

For a prime `q`, the **Erdős–Rényi polarity graph** ER_q has as vertices the
points of the projective plane PG(2,q) and joins `u ~ v` iff `u·v = 0`.
This file constructs it concretely — points are *normalized* vectors of
`(ZMod q)³` (first nonzero coordinate = 1) — and proves, with no axioms:

* `ER_q` is symmetric and loopless;
* `ER_q` is **C₄-free** — two distinct points have at most one common
  neighbour.  The proof avoids projective-geometry API entirely: it runs
  on the **cross product** and the Lagrange identity
  `w × (u × v) = (w·v)u − (w·u)v`, which are polynomial identities closed
  by `ring`;
* `ER_q` has exactly `q² + q + 1` vertices (orbit counting under scalars);
* every vertex has at least `q` neighbours (each polar line carries
  `q + 1` points — kernel counting via rank–nullity), so the ordered edge
  count is at least `q·(q² + q + 1) ≈ N^{3/2}`.

This discharges the "dense C₄-free graph" input of the analytic bridge:
combined with `exists_band_of_graph` (the KST transfer), the construction
needs no graph-theoretic hypotheses at all — only prime counting.

No axioms beyond mathlib's standard three; no `sorry`.
-/
import Erdos425.Embedding
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness

namespace Erdos425

namespace Polarity

variable (q : ℕ) [Fact q.Prime]

/-- Vectors of `(ZMod q)³`. -/
abbrev F3 := Fin 3 → ZMod q

variable {q}

/-- The standard bilinear form. -/
def dot (u v : F3 q) : ZMod q := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The cross product. -/
def cross (u v : F3 q) : F3 q :=
  fun i => match i with
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

@[simp] lemma cross_apply_0 (u v : F3 q) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross_apply_1 (u v : F3 q) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross_apply_2 (u v : F3 q) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma dot_comm (u v : F3 q) : dot u v = dot v u := by
  unfold dot; ring

/-- First-nonzero-coordinate-is-one normalization. -/
def normalized (v : F3 q) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

instance : DecidablePred (normalized (q := q)) := fun v => by
  unfold normalized; infer_instance

lemma one_ne_zero' : (1 : ZMod q) ≠ 0 := by
  have hq : q.Prime := Fact.out
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  exact one_ne_zero

lemma normalized_ne_zero {v : F3 q} (h : normalized v) : v ≠ 0 := by
  intro h0
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩ <;>
    · rw [h0] at h
      exact one_ne_zero' (q := q) (by simpa using h.symm)

/-- Parallel normalized vectors are equal. -/
lemma normalized_parallel_eq {u v : F3 q} (hu : normalized u) (hv : normalized v)
    {c : ZMod q} (h : v = c • u) : v = u := by
  have happ : ∀ i, v i = c * u i := fun i => by rw [h]; rfl
  rcases hu with hu1 | ⟨hu0, hu1⟩ | ⟨hu0, hu1, hu2⟩
  · -- u 0 = 1, so v 0 = c
    have hv0 : v 0 = c := by rw [happ 0, hu1, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨h0, -⟩ | ⟨h0, -, -⟩
      · rw [h1] at hv0; exact hv0.symm
      · rw [h0] at hv0
        exfalso
        -- v 0 = 0 = c makes v = 0, contradicting normalized
        have : v = 0 := by
          ext i
          rw [happ i, ← hv0, zero_mul]; rfl
        exact normalized_ne_zero hv this
      · rw [h0] at hv0
        exfalso
        have : v = 0 := by
          ext i
          rw [happ i, ← hv0, zero_mul]; rfl
        exact normalized_ne_zero hv this
    rw [h, hc, one_smul]
  · -- u 0 = 0, u 1 = 1
    have hv0 : v 0 = 0 := by rw [happ 0, hu0, mul_zero]
    have hv1 : v 1 = c := by rw [happ 1, hu1, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨-, h1⟩ | ⟨-, h1, -⟩
      · rw [h1] at hv0; exact absurd hv0 one_ne_zero'
      · rw [h1] at hv1; exact hv1.symm
      · rw [h1] at hv1
        exfalso
        have : v = 0 := by
          ext i
          rw [happ i, ← hv1, zero_mul]; rfl
        exact normalized_ne_zero hv this
    rw [h, hc, one_smul]
  · -- u 0 = 0, u 1 = 0, u 2 = 1
    have hv0 : v 0 = 0 := by rw [happ 0, hu0, mul_zero]
    have hv1 : v 1 = 0 := by rw [happ 1, hu1, mul_zero]
    have hv2 : v 2 = c := by rw [happ 2, hu2, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨-, h1⟩ | ⟨-, -, h1⟩
      · rw [h1] at hv0; exact absurd hv0 one_ne_zero'
      · rw [h1] at hv1; exact absurd hv1 one_ne_zero'
      · rw [h1] at hv2; exact hv2.symm
    rw [h, hc, one_smul]

/-- Componentwise extensionality with literal indices. -/
lemma ext3 {u v : F3 q} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## Cross-product machinery -/

/-- If `cross a b = 0` and `a ≠ 0` then `b` is a multiple of `a`. -/
lemma proportional_of_cross_eq_zero {a b : F3 q} (ha : a ≠ 0)
    (h : cross a b = 0) : ∃ c : ZMod q, b = c • a := by
  have m0 : a 1 * b 2 = a 2 * b 1 := by
    have h0 := congrFun h 0
    simp only [cross_apply_0, Pi.zero_apply] at h0
    exact sub_eq_zero.1 h0
  have m1 : a 2 * b 0 = a 0 * b 2 := by
    have h1 := congrFun h 1
    simp only [cross_apply_1, Pi.zero_apply] at h1
    exact sub_eq_zero.1 h1
  have m2 : a 0 * b 1 = a 1 * b 0 := by
    have h2 := congrFun h 2
    simp only [cross_apply_2, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2
  have hex : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ha
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  rcases hex with h0 | h1 | h2
  · refine ⟨b 0 / a 0, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 0 / a 0 * a 0
      field_simp
    · show b 1 = b 0 / a 0 * a 1
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 2 = b 0 / a 0 * a 2
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
  · refine ⟨b 1 / a 1, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 1 / a 1 * a 0
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 1 = b 1 / a 1 * a 1
      field_simp
    · show b 2 = b 1 / a 1 * a 2
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
  · refine ⟨b 2 / a 2, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 2 / a 2 * a 0
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 1 = b 2 / a 2 * a 1
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 2 = b 2 / a 2 * a 2
      field_simp

lemma cross_anticomm (a b : F3 q) : cross a b = -cross b a := by
  refine ext3 ?_ ?_ ?_ <;>
    · show _ = (-cross b a) _
      rw [Pi.neg_apply]
      simp only [cross_apply_0, cross_apply_1, cross_apply_2]
      ring

/-- Lagrange: a vector orthogonal to both `u` and `v` has vanishing cross
product with `u × v`. -/
lemma cross_cross_eq_zero {w u v : F3 q} (hu : dot w u = 0) (hv : dot w v = 0) :
    cross w (cross u v) = 0 := by
  have k0 : cross w (cross u v) 0 = u 0 * dot w v - v 0 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  have k1 : cross w (cross u v) 1 = u 1 * dot w v - v 1 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  have k2 : cross w (cross u v) 2 = u 2 * dot w v - v 2 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  refine ext3 ?_ ?_ ?_
  · rw [k0, hu, hv]; simp
  · rw [k1, hu, hv]; simp
  · rw [k2, hu, hv]; simp

/-- Two distinct normalized points span a line: their cross product is
nonzero. -/
lemma cross_ne_zero {u v : F3 q} (hu : normalized u) (hv : normalized v)
    (hne : u ≠ v) : cross u v ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := proportional_of_cross_eq_zero (normalized_ne_zero hu) h
  exact hne (normalized_parallel_eq hu hv hc).symm

/-- **Unique common neighbour**: two distinct normalized points have at most
one normalized common perpendicular. -/
lemma common_perp_unique {u v w w' : F3 q}
    (hu : normalized u) (hv : normalized v) (huv : u ≠ v)
    (hw : normalized w) (hw' : normalized w')
    (h1 : dot w u = 0) (h2 : dot w v = 0)
    (h3 : dot w' u = 0) (h4 : dot w' v = 0) : w = w' := by
  set z := cross u v with hz
  have hz0 : z ≠ 0 := cross_ne_zero hu hv huv
  have hwz : cross z w = 0 := by
    have := cross_cross_eq_zero h1 h2
    rw [cross_anticomm] at this
    exact neg_eq_zero.1 (by rw [← this])
  have hw'z : cross z w' = 0 := by
    have := cross_cross_eq_zero h3 h4
    rw [cross_anticomm] at this
    exact neg_eq_zero.1 (by rw [← this])
  obtain ⟨c, hc⟩ := proportional_of_cross_eq_zero hz0 hwz
  obtain ⟨c', hc'⟩ := proportional_of_cross_eq_zero hz0 hw'z
  have hcne : c ≠ 0 := by
    intro h0
    apply normalized_ne_zero hw
    rw [hc, h0, zero_smul]
  have : w' = (c' / c) • w := by
    rw [hc, hc', smul_smul]
    congr 1
    field_simp
  exact (normalized_parallel_eq hw hw' this).symm

/-! ## The vertex type and the graph -/

variable (q)

/-- Points of PG(2,q): normalized vectors. -/
def Pt := {v : F3 q // normalized v}

instance : Fintype (Pt q) := by unfold Pt; infer_instance
instance : DecidableEq (Pt q) := by unfold Pt; infer_instance

/-- The polarity graph: orthogonality, minus loops. -/
def ER (u w : Pt q) : Prop := dot u.1 w.1 = 0 ∧ u ≠ w

instance : DecidableRel (ER q) := fun u w => by unfold ER; infer_instance

lemma ER_symm {u w : Pt q} (h : ER q u w) : ER q w u :=
  ⟨by rw [dot_comm]; exact h.1, h.2.symm⟩

lemma ER_loopless (u : Pt q) : ¬ ER q u u := fun h => h.2 rfl

/-- **C₄-freeness of the polarity graph.** -/
lemma ER_c4free : ∀ w x y z : Pt q, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z →
    y ≠ z → ER q w x → ER q x y → ER q y z → ER q z w → False := by
  intro w x y z hwx hwy hwz hxy hxz hyz h1 h2 h3 h4
  -- x and z are distinct common neighbours of w and y
  have hxw : dot x.1 w.1 = 0 := by rw [dot_comm]; exact h1.1
  have hxy' : dot x.1 y.1 = 0 := h2.1
  have hzw : dot z.1 w.1 = 0 := h4.1
  have hzy : dot z.1 y.1 = 0 := by rw [dot_comm]; exact h3.1
  have : x = z :=
    Subtype.ext (common_perp_unique w.2 y.2 (fun h => hwy (Subtype.ext h))
      x.2 z.2 hxw hxy' hzw hzy)
  exact hxz this


/-! ## Counting: scalar-orbit machinery -/

variable {q}

lemma exists_coord_ne_zero {v : F3 q} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hv (ext3 (hcon 0) (hcon 1) (hcon 2))

/-- Leading (first nonzero) coordinate. -/
def leading (v : F3 q) : ZMod q :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2

lemma leading_ne_zero {v : F3 q} (hv : v ≠ 0) : leading v ≠ 0 := by
  unfold leading
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    push Not at h0 h1
    exact hv (ext3 h0 h1 h2)

/-- Scale to leading coordinate 1. -/
def normalize (v : F3 q) : F3 q := (leading v)⁻¹ • v

lemma normalize_apply (v : F3 q) (i : Fin 3) :
    normalize v i = (leading v)⁻¹ * v i := rfl

lemma normalized_normalize {v : F3 q} (hv : v ≠ 0) : normalized (normalize v) := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := fun h2 => hv (ext3 h0 h1 h2)
      have hl : leading v = v 2 := by
        unfold leading
        rw [if_neg (by simpa using h0), if_neg (by simpa using h1)]
      refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩) <;> rw [normalize_apply, hl]
      · rw [h0, mul_zero]
      · rw [h1, mul_zero]
      · field_simp
  
    · have hl : leading v = v 1 := by
        unfold leading
        rw [if_neg (by simpa using h0), if_pos h1]
      refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> rw [normalize_apply, hl]
      · rw [h0, mul_zero]
      · field_simp
  · have hl : leading v = v 0 := by
      unfold leading
      rw [if_pos h0]
    refine Or.inl ?_
    rw [normalize_apply, hl]
    field_simp

lemma leading_of_normalized {v : F3 q} (h : normalized v) : leading v = 1 := by
  unfold leading
  rcases h with h1 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · rw [if_pos]
    · exact h1
    · rw [h1]; exact one_ne_zero' (q := q)
  · rw [if_neg (by simpa using h0), if_pos]
    · exact h1
    · rw [h1]; exact one_ne_zero' (q := q)
  · rw [if_neg (by simpa using h0), if_neg (by simpa using h1)]
    exact h2

lemma normalize_of_normalized {v : F3 q} (h : normalized v) : normalize v = v := by
  unfold normalize
  rw [leading_of_normalized h, inv_one, one_smul]

lemma leading_smul {v : F3 q} (hv : v ≠ 0) {c : ZMod q} (hc : c ≠ 0) :
    leading (c • v) = c * leading v := by
  have e0 : (c • v) 0 = c * v 0 := rfl
  have e1 : (c • v) 1 = c * v 1 := rfl
  have e2 : (c • v) 2 = c * v 2 := rfl
  unfold leading
  rw [e0, e1, e2]
  by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0 <;>
    simp [h0, h1, hc, mul_ne_zero_iff]

lemma normalize_smul {v : F3 q} (hv : v ≠ 0) {c : ZMod q} (hc : c ≠ 0) :
    normalize (c • v) = normalize v := by
  unfold normalize
  rw [leading_smul hv hc, smul_smul]
  congr 1
  field_simp [leading_ne_zero hv]

lemma eq_leading_smul_normalize {v : F3 q} (hv : v ≠ 0) :
    v = leading v • normalize v := by
  unfold normalize
  rw [smul_smul]
  rw [mul_inv_cancel₀ (leading_ne_zero hv), one_smul]

/-- **Orbit counting**: a scalar-closed finite set containing `0` has
`(q−1)·(number of normalized members) + 1` elements. -/
lemma card_scalar_closed (S : Finset (F3 q)) (h0 : (0 : F3 q) ∈ S)
    (hcl : ∀ (c : ZMod q), c ≠ 0 → ∀ v ∈ S, c • v ∈ S) :
    S.card = (q - 1) * (S.filter normalized).card + 1 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have herase : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0
  have hfib : (S.erase 0).card =
      ∑ w ∈ S.filter normalized, ((S.erase 0).filter fun v => normalize v = w).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.1 hv).1
    have hvS : v ∈ S := (Finset.mem_erase.1 hv).2
    refine Finset.mem_filter.2 ⟨?_, normalized_normalize hv0⟩
    rw [show normalize v = (leading v)⁻¹ • v from rfl]
    exact hcl _ (inv_ne_zero (leading_ne_zero hv0)) v hvS
  have hconst : ∀ w ∈ S.filter normalized,
      ((S.erase 0).filter fun v => normalize v = w).card = q - 1 := by
    intro w hw
    obtain ⟨hwS, hwn⟩ := Finset.mem_filter.1 hw
    have hw0 : w ≠ 0 := normalized_ne_zero hwn
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hw0
    have hset : ((S.erase 0).filter fun v => normalize v = w) =
        ((Finset.univ : Finset (ZMod q)).filter (· ≠ 0)).image (· • w) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv0, hvS⟩, hnv⟩
        refine ⟨leading v, leading_ne_zero hv0, ?_⟩
        rw [← hnv]
        exact (eq_leading_smul_normalize hv0).symm
      · rintro ⟨c, hc, rfl⟩
        refine ⟨⟨?_, hcl c hc w hwS⟩, ?_⟩
        · intro hzero
          rcases smul_eq_zero.1 hzero with h | h
          · exact hc h
          · exact hw0 h
        · rw [normalize_smul hw0 hc, normalize_of_normalized hwn]
    rw [hset, Finset.card_image_of_injOn, ]
    · have : ((Finset.univ : Finset (ZMod q)).filter (· ≠ 0)) =
          Finset.univ.erase 0 := by
        ext c
        simp [Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        ZMod.card]
    · intro c hc c' hc' hcc
      have : c * w i₀ = c' * w i₀ := by
        have := congrFun hcc i₀
        exact this
      exact mul_right_cancel₀ hi₀ this
  rw [Finset.sum_congr rfl hconst, Finset.sum_const_nat (fun _ h => rfl),
    Nat.mul_comm] at hfib
  omega

variable (q)

/-- The projective plane has `q² + q + 1` points. -/
lemma card_Pt : Fintype.card (Pt q) = q ^ 2 + q + 1 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have horb := card_scalar_closed (Finset.univ : Finset (F3 q))
    (Finset.mem_univ _) (fun c hc v _ => Finset.mem_univ _)
  have huniv : (Finset.univ : Finset (F3 q)).card = q ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    simp
  have hsub : Fintype.card (Pt q) =
      ((Finset.univ : Finset (F3 q)).filter normalized).card := by
    unfold Pt
    exact Fintype.card_subtype _
  set X := ((Finset.univ : Finset (F3 q)).filter normalized).card with hX
  have heq : q ^ 3 = (q - 1) * X + 1 := by rw [← huniv, horb]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsimp : (r + 1) - 1 = r := by omega
  rw [hsimp] at heq
  have hexp : (r + 1) ^ 3 = r * (r ^ 2 + 3 * r + 3) + 1 := by ring
  have hcancel : r * X = r * (r ^ 2 + 3 * r + 3) := by
    have h1 : r * X + 1 = r * (r ^ 2 + 3 * r + 3) + 1 := by
      rw [← heq, hexp]
    omega
  have hr1 : 1 ≤ r := by omega
  have hXval : X = r ^ 2 + 3 * r + 3 :=
    Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  rw [hsub, hXval]
  ring

variable {q}

/-! ## Counting: the polar line -/

/-- The polarity functional as a linear map. -/
def dotMap (u : F3 q) : F3 q →ₗ[ZMod q] ZMod q where
  toFun x := dot u x
  map_add' x y := by
    unfold dot
    have e : ∀ i : Fin 3, (x + y) i = x i + y i := fun _ => rfl
    rw [e 0, e 1, e 2]
    ring
  map_smul' c x := by
    unfold dot
    have e : ∀ i : Fin 3, (c • x) i = c * x i := fun _ => rfl
    rw [e 0, e 1, e 2]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

@[simp] lemma dotMap_apply (u x : F3 q) : dotMap u x = dot u x := rfl

lemma dotMap_surjective {u : F3 q} (hu : u ≠ 0) :
    Function.Surjective (dotMap u) := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hu
  intro y
  fin_cases i
  · have hi' : u 0 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => y / u 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0, ?_⟩
    show u 0 * (y / u 0) + u 1 * 0 + u 2 * 0 = y
    field_simp
    ring
  · have hi' : u 1 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => y / u 1 | ⟨2, _⟩ => 0, ?_⟩
    show u 0 * 0 + u 1 * (y / u 1) + u 2 * 0 = y
    field_simp
    ring
  · have hi' : u 2 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => y / u 2, ?_⟩
    show u 0 * 0 + u 1 * 0 + u 2 * (y / u 2) = y
    field_simp
    ring

/-- The kernel of the polarity functional has `q²` elements. -/
lemma card_perp {u : F3 q} (hu : u ≠ 0) :
    ((Finset.univ : Finset (F3 q)).filter fun x => dot u x = 0).card = q ^ 2 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have e : {x : F3 q // dot u x = 0} ≃ LinearMap.ker (dotMap u) :=
    Equiv.subtypeEquivRight fun x => by simp [LinearMap.mem_ker]
  haveI : Fintype (LinearMap.ker (dotMap u)) := Fintype.ofEquiv _ e
  have hcard : ((Finset.univ : Finset (F3 q)).filter fun x => dot u x = 0).card =
      Fintype.card (LinearMap.ker (dotMap u)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [hcard]
  have hfin : Module.finrank (ZMod q) (F3 q) = 3 := by
    simp [Module.finrank_pi]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotMap u)
  rw [LinearMap.range_eq_top.2 (dotMap_surjective hu), finrank_top,
    Module.finrank_self, hfin] at hrn
  have hker : Module.finrank (ZMod q) (LinearMap.ker (dotMap u)) = 2 := by omega
  rw [Module.card_eq_pow_finrank (K := ZMod q), hker, ZMod.card]

/-- The polar line of a nonzero vector carries `q + 1` normalized points. -/
lemma card_perp_normalized {u : F3 q} (hu : u ≠ 0) :
    ((Finset.univ : Finset (F3 q)).filter
      fun x => normalized x ∧ dot u x = 0).card = q + 1 := by
  classical
  set S := (Finset.univ : Finset (F3 q)).filter (fun x => dot u x = 0) with hS
  have h0S : (0 : F3 q) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold dot
    simp
  have hcl : ∀ (c : ZMod q), c ≠ 0 → ∀ v ∈ S, c • v ∈ S := by
    intro c hc v hv
    have hdv : dot u v = 0 := (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : dot u (c • v) = c * dot u v := by
      unfold dot
      have e0 : (c • v) 0 = c * v 0 := rfl
      have e1 : (c • v) 1 = c * v 1 := rfl
      have e2 : (c • v) 2 = c * v 2 := rfl
      rw [e0, e1, e2]; ring
    rw [this, hdv, mul_zero]
  have horb := card_scalar_closed S h0S hcl
  have hcard := card_perp hu
  rw [← hS] at hcard
  have hfilter : S.filter normalized =
      (Finset.univ : Finset (F3 q)).filter
        (fun x => normalized x ∧ dot u x = 0) := by
    rw [hS, Finset.filter_filter]
    apply Finset.filter_congr
    intro x _
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hfilter] at horb
  set Z := ((Finset.univ : Finset (F3 q)).filter
    (fun x => normalized x ∧ dot u x = 0)).card
  have heq : q ^ 2 = (q - 1) * Z + 1 := by rw [← hcard, horb]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsimp : (r + 1) - 1 = r := by omega
  rw [hsimp] at heq
  have hexp : (r + 1) ^ 2 = r * (r + 2) + 1 := by ring
  have hcancel : r * Z = r * (r + 2) := by
    have h1 : r * Z + 1 = r * (r + 2) + 1 := by rw [← heq, hexp]
    omega
  have hZ : Z = r + 2 := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  omega

/-! ## Degree and edge count -/

lemma degree_ge (u : Pt q) :
    q ≤ ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w).card := by
  classical
  have hu0 : u.1 ≠ 0 := normalized_ne_zero u.2
  have hline : ((Finset.univ : Finset (Pt q)).filter
      fun w => dot u.1 w.1 = 0).card = q + 1 := by
    rw [← card_perp_normalized hu0]
    apply Finset.card_bij (fun w _ => w.1)
    · intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2, ?_⟩
      exact (Finset.mem_filter.1 hw).2
    · intro w _ w' _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨-, hn, hd⟩ := Finset.mem_filter.1 hx
      exact ⟨⟨x, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩
  have hset : ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w) =
      ((Finset.univ : Finset (Pt q)).filter fun w => dot u.1 w.1 = 0).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ER]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 h.symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 h.symm⟩
  rw [hset]
  have := Finset.pred_card_le_card_erase
    (s := (Finset.univ : Finset (Pt q)).filter fun w => dot u.1 w.1 = 0) (a := u)
  omega

variable (q)

/-- The ordered edge count of ER_q is at least `q·(q²+q+1) ≈ N^{3/2}`. -/
lemma edge_count : q * (q ^ 2 + q + 1) ≤ orderedEdgeCount (ER q) := by
  classical
  unfold orderedEdgeCount
  have hfib : ((Finset.univ : Finset (Pt q × Pt q)).filter
      fun ij => ER q ij.1 ij.2).card =
      ∑ u : Pt q, (((Finset.univ : Finset (Pt q × Pt q)).filter
        fun ij => ER q ij.1 ij.2).filter fun ij => ij.1 = u).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro ij _
    exact Finset.mem_univ _
  have hkey : ∀ u : Pt q,
      (((Finset.univ : Finset (Pt q × Pt q)).filter
        fun ij => ER q ij.1 ij.2).filter fun ij => ij.1 = u).card =
      ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w).card := by
    intro u
    apply Finset.card_bij (fun ij _ => ij.2)
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rw [← hij.2]
      exact hij.1
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
      simp only [Finset.mem_filter] at hab hab'
      have : a = a' := hab.2.trans hab'.2.symm
      simp only [Prod.mk.injEq]
      exact ⟨this, h⟩
    · intro w hw
      exact ⟨(u, w), Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩, rfl⟩,
        rfl⟩
  rw [hfib, Finset.sum_congr rfl (fun u _ => hkey u)]
  calc q * (q ^ 2 + q + 1) = (q ^ 2 + q + 1) * q := by ring
    _ = ∑ _u : Pt q, q := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, card_Pt]
    _ ≤ ∑ u : Pt q, ((Finset.univ : Finset (Pt q)).filter
          fun w => ER q u w).card :=
        Finset.sum_le_sum fun u _ => degree_ge u

/-! ## Packaging -/

/-- **The dense C₄-free graph, unconditionally**: for every prime `q` there
is a symmetric loopless C₄-free graph on `q² + q + 1` vertices with at
least `q·(q²+q+1)` ordered edges — the polarity graph of PG(2,q). -/
theorem exists_dense_c4free :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : V → V → Prop)
      (_ : DecidableRel R),
      (∀ i j, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False) ∧
      Fintype.card V = q ^ 2 + q + 1 ∧
      q * (q ^ 2 + q + 1) ≤ orderedEdgeCount R :=
  ⟨Pt q, inferInstance, inferInstance, ER q, inferInstance,
    fun _ _ h => ER_symm q h, ER_loopless q, ER_c4free q, card_Pt q, edge_count q⟩

end Polarity

end Erdos425

