/-
# From counting hypotheses to the final 3.499 lower bound

This file completes the conditional chain.  The **only** analytic inputs
are three explicitly named counting hypotheses (consequences of the prime
number theorem; deliberately *not* proven here):

* `WindowPrimeCount` — each of the 20 explicit band windows contains
  `(wᵢ ± δ)·Y n` primes, where `Y n = √n / log n`;
* `WindowPairCount` — the ordered hyperbola-allowed pairs (`p·q ≤ n`) of
  each band number at least `(ρᵢ − δ)·(Y n)²`;
* `ShortIntervalPrimes` — intervals `[(1−δ)x, x]` contain a prime for all
  large `x`.

Everything else is Lean-proven (no axioms, no `sorry`): the polarity
graphs `ER_q` are padded to the exact window size, embedded by the
averaging lemma (`piece_of_abstract_graph`), all ε / √ / rounding
arithmetic is carried out below, the pieces are glued, and the chain ends
at

  `erdosF_lower_3499_final :
     WindowPrimeCount → WindowPairCount → ShortIntervalPrimes →
     ∀ c < 3.499, ∀ᶠ n, π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)` .
-/
import Erdos425.Bands
import Erdos425.Gluing
import Erdos425.PolarityGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos425

open Filter Bands

set_option maxHeartbeats 4000000

/-! ## The normalized scale `Y n = √n / log n` -/

/-- `Y n = √n / log n`, so that `scale n = Y n · √(Y n)`. -/
noncomputable def Y (n : ℕ) : ℝ := Real.sqrt n / Real.log n

lemma Y_nonneg (n : ℕ) : 0 ≤ Y n :=
  div_nonneg (Real.sqrt_nonneg _) (log_nat_nonneg n)

lemma scale_eq {n : ℕ} (hn : 2 ≤ n) : scale n = Y n * Real.sqrt (Y n) := by
  have hn0 : (0 : ℝ) < n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold scale Y
  rw [Real.sqrt_div (Real.sqrt_nonneg _) (Real.log n), div_mul_div_comm]
  congr 1
  · -- √n · √√n = n^{3/4}
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  · -- log n · √(log n) = (log n)^{3/2}
    simp only [Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one (Real.log n)]
    rw [← Real.rpow_add hL]
    norm_num

lemma tendsto_Y_atTop : Tendsto Y atTop atTop := by
  have hbound := (isLittleO_log_rpow_atTop
    (show (0:ℝ) < 1/4 by norm_num)).def one_pos
  have hY : ∀ᶠ x : ℝ in atTop, x ^ ((1:ℝ)/4) ≤ Real.sqrt x / Real.log x := by
    filter_upwards [hbound, eventually_ge_atTop (3:ℝ)] with x hx hx3
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have hx0 : (0:ℝ) ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    rw [le_div_iff₀ hL]
    calc x ^ ((1:ℝ)/4) * Real.log x
        ≤ x ^ ((1:ℝ)/4) * x ^ ((1:ℝ)/4) :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0 _)
      _ = x ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_add (by linarith : (0:ℝ) < x)]
          norm_num
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have h1 : Tendsto (fun x : ℝ => x ^ ((1:ℝ)/4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => Real.sqrt x / Real.log x) atTop atTop :=
    tendsto_atTop_mono' atTop hY h1
  exact h2.comp tendsto_natCast_atTop_atTop

/-! ## The analytic hypotheses (the only assumed inputs) -/

/-- **Window prime counting** (PNT in the band windows): for every
tolerance δ and all large `n`, band `i`'s window set contains between
`(wᵢ−δ)·Y n` and `(wᵢ+δ)·Y n` primes. -/
def WindowPrimeCount : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : Fin 20,
    (bandW i - δ) * Y n ≤ ((bandSet i n).card : ℝ) ∧
    ((bandSet i n).card : ℝ) ≤ (bandW i + δ) * Y n

/-- **Window pair counting** (PNT + partial summation along the
hyperbola): the ordered pairs of distinct primes of band `i` with product
≤ `n` number at least `(ρᵢ−δ)·(Y n)²`. -/
def WindowPairCount : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : Fin 20,
    (bandRho i - δ) * (Y n) ^ 2 ≤
      (allowedPairCount (bandSet i n) (fun p q => p * q ≤ n) : ℝ)

/-- **Primes in short intervals** (a PNT consequence): for every δ there
is a prime in `[(1−δ)x, x]` for all large real `x`. -/
def ShortIntervalPrimes : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x

/-! ## Choice of the tolerance δ (continuity at δ = 0) -/

private lemma exists_good_delta {w ρ g ε : ℝ} (hw : 0 < w)
    (hid : g * (2 * w ^ 2) = ρ * (w * Real.sqrt w)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < w ∧
      (g - ε) * (2 * (w + δ) ^ 2) ≤
        (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) := by
  set f : ℝ → ℝ := fun δ =>
    (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) -
      (g - ε) * (2 * (w + δ) ^ 2) with hf
  have hcont : ContinuousAt f 0 := by
    have hc : Continuous f := by
      apply Continuous.sub
      · exact (((continuous_const.sub continuous_id).pow 3).mul
          (continuous_const.sub continuous_id)).mul
          ((continuous_const.sub continuous_id).mul
            (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
      · exact continuous_const.mul
          (continuous_const.mul ((continuous_const.add continuous_id).pow 2))
    exact hc.continuousAt
  have hf0 : 0 < f 0 := by
    have he : f 0 = ρ * (w * Real.sqrt w) - (g - ε) * (2 * w ^ 2) := by
      simp [hf]
    rw [he, ← hid]
    have h2 : g * (2 * w ^ 2) - (g - ε) * (2 * w ^ 2) = 2 * ε * w ^ 2 := by ring
    rw [h2]
    positivity
  have hpos : ∀ᶠ δ in nhds (0:ℝ), 0 < f δ :=
    hcont.eventually (eventually_gt_nhds hf0)
  have hsmall : ∀ᶠ δ in nhds (0:ℝ), δ < min 1 w :=
    eventually_lt_nhds (by positivity)
  have hall : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < f δ ∧ δ < min 1 w :=
    (hpos.and hsmall).filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), δ ∈ Set.Ioi (0:ℝ) :=
    eventually_mem_nhdsWithin
  obtain ⟨δ, ⟨hfδ, hδm⟩, hδ0⟩ := (hall.and hmem).exists
  refine ⟨δ, hδ0, lt_of_lt_of_le hδm (min_le_left _ _),
    lt_of_lt_of_le hδm (min_le_right _ _), ?_⟩
  have hfd : 0 < (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) -
      (g - ε) * (2 * (w + δ) ^ 2) := hfδ
  linarith

/-! ## Padding the polarity graph with isolated vertices -/

section Padding

variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]

/-- Pad a graph with `k` isolated vertices. -/
def padded (R : V₀ → V₀ → Prop) (k : ℕ) : V₀ ⊕ Fin k → V₀ ⊕ Fin k → Prop :=
  fun x y => match x, y with
  | Sum.inl a, Sum.inl b => R a b
  | _, _ => False

instance (R : V₀ → V₀ → Prop) [DecidableRel R] (k : ℕ) :
    DecidableRel (padded R k) := fun x y =>
  match x, y with
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (R a b))
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

lemma padded_count (R : V₀ → V₀ → Prop) [DecidableRel R] (k : ℕ) :
    orderedEdgeCount R ≤ orderedEdgeCount (padded R k) := by
  unfold orderedEdgeCount
  apply Finset.card_le_card_of_injOn (fun ij => (Sum.inl ij.1, Sum.inl ij.2))
  · intro ij hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      at hij ⊢
    exact hij
  · intro ij _ ij' _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2

end Padding

/-- A dense C₄-free graph on **exactly** `M` vertices: the polarity graph
`ER_q` padded with isolated vertices. -/
lemma exists_padded_graph (q M : ℕ) [Fact q.Prime] (h : q ^ 2 + q + 1 ≤ M) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : V → V → Prop)
      (_ : DecidableRel R),
      (∀ i j, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False) ∧
      Fintype.card V = M ∧
      q * (q ^ 2 + q + 1) ≤ orderedEdgeCount R := by
  classical
  refine ⟨Polarity.Pt q ⊕ Fin (M - (q ^ 2 + q + 1)), inferInstance, inferInstance,
    padded (Polarity.ER q) _, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) hr
    · exact Polarity.ER_symm q hr
    · exact hr.elim
    · exact hr.elim
    · exact hr.elim
  · rintro (a | a) hr
    · exact Polarity.ER_loopless q a hr
    · exact hr
  · rintro (w | w) (x | x) (y | y) (z | z) hwx hwy hwz hxy hxz hyz h1 h2 h3 h4 <;>
      first
      | exact h1.elim
      | exact h2.elim
      | exact h3.elim
      | exact h4.elim
      | exact Polarity.ER_c4free q _ _ _ _
          (fun h => hwx (congrArg Sum.inl h)) (fun h => hwy (congrArg Sum.inl h))
          (fun h => hwz (congrArg Sum.inl h)) (fun h => hxy (congrArg Sum.inl h))
          (fun h => hxz (congrArg Sum.inl h)) (fun h => hyz (congrArg Sum.inl h))
          h1 h2 h3 h4
  · rw [Fintype.card_sum, Polarity.card_Pt, Fintype.card_fin]
    omega
  · exact le_trans (Polarity.edge_count q) (padded_count _ _)

/-- A band with no edges (used when the target is non-positive). -/
def emptyBand : BandFamily Unit where
  Adj _ _ _ := False
  symm _ _ _ h := h
  loopless _ _ h := h
  prime_of_adj _ _ _ h := h.elim
  c4free _ _ _ _ _ _ _ _ _ _ _ h _ _ _ := h

/-! ## The per-band piece -/

/-- **Per-band construction**: from the three counting inputs, every band
eventually carries a piece whose edge-product count reaches
`(g − ε)·scale n`.  All ε / √ / rounding arithmetic happens here. -/
lemma band_piece_eventually
    (A : ℕ → Finset ℕ) (hAprime : ∀ n p, p ∈ A n → p.Prime)
    (w ρ g : ℝ) (hw : 0 < w)
    (hid : g * (2 * w ^ 2) = ρ * (w * Real.sqrt w))
    (Hq : ShortIntervalPrimes)
    (HM : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (w - δ) * Y n ≤ ((A n).card : ℝ) ∧ ((A n).card : ℝ) ≤ (w + δ) * Y n)
    (Ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (ρ - δ) * (Y n) ^ 2 ≤ (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A n) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      (g - ε) * scale n ≤ (E.card : ℝ) := by
  classical
  rcases le_or_gt g ε with hge | hge
  · -- trivial: the target is non-positive
    refine Eventually.of_forall fun n => ⟨emptyBand, ∅, ?_, ?_, ?_⟩
    · rintro p ⟨q, h⟩
      exact h.elim
    · intro m hm
      exact absurd hm (Finset.notMem_empty m)
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (scale_nonneg n)
  -- main case: g − ε > 0
  obtain ⟨δ, hδ0, hδ1, hδw, hδcond⟩ :=
    exists_good_delta hw hid (show 0 < ε/2 by linarith)
  obtain ⟨x₀, hx₀⟩ := Hq δ hδ0
  set x₁ : ℝ := max x₀ 0 with hx₁def
  have hwδ : 0 < w - δ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  -- ρ − δ is forced positive by the δ-condition
  have hρδ : 0 < ρ - δ := by
    by_contra hcon
    push Not at hcon
    have hL : 0 < (g - ε / 2) * (2 * (w + δ) ^ 2) := by
      have hg2 : 0 < g - ε / 2 := by linarith
      positivity
    nlinarith [hδcond,
      mul_nonneg (pow_nonneg h1δ.le 3)
        (mul_nonneg hwδ.le (Real.sqrt_nonneg (w - δ))), hcon]
  have hρ : 0 < ρ := by linarith
  -- eventual numeric conditions
  have c9 : ∀ᶠ n : ℕ in atTop, (9:ℝ) ≤ (w - δ) * Y n := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop (9 / (w - δ))] with n h
    rw [div_le_iff₀ hwδ] at h
    linarith
  have cx : ∀ᶠ n : ℕ in atTop, (x₁ + 1) ^ 2 ≤ (w - δ) * Y n := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop ((x₁ + 1) ^ 2 / (w - δ))]
      with n h
    rw [div_le_iff₀ hwδ] at h
    linarith
  have c3 : ∀ᶠ n : ℕ in atTop, 3 * ρ ≤ ε / 2 * w * Real.sqrt (Y n) := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop ((3 * ρ / (ε / 2 * w)) ^ 2)]
      with n h
    have hq0 : (0:ℝ) ≤ 3 * ρ / (ε / 2 * w) := by positivity
    have hs : 3 * ρ / (ε / 2 * w) ≤ Real.sqrt (Y n) :=
      (Real.le_sqrt hq0 (Y_nonneg n)).2 h
    have hpos : (0:ℝ) < ε / 2 * w := by positivity
    calc 3 * ρ = 3 * ρ / (ε / 2 * w) * (ε / 2 * w) := by field_simp
      _ ≤ Real.sqrt (Y n) * (ε / 2 * w) :=
          mul_le_mul_of_nonneg_right hs hpos.le
      _ = ε / 2 * w * Real.sqrt (Y n) := by ring
  have c1 : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ Y n :=
    tendsto_Y_atTop.eventually_ge_atTop 1
  filter_upwards [HM δ hδ0, Ha δ hδ0, c9, cx, c3, c1, eventually_ge_atTop 2]
    with n hM ha h9 hxc h3ρ hY1 hn2
  obtain ⟨hMlo, hMhi⟩ := hM
  set M : ℕ := (A n).card with hMdef
  have hMr9 : (9:ℝ) ≤ (M:ℝ) := le_trans h9 hMlo
  have hMr0 : (0:ℝ) ≤ (M:ℝ) := by linarith
  have hss : Real.sqrt M * Real.sqrt M = (M:ℝ) := Real.mul_self_sqrt hMr0
  have hs3 : (3:ℝ) ≤ Real.sqrt M := by
    have h1 : Real.sqrt 9 ≤ Real.sqrt M := Real.sqrt_le_sqrt hMr9
    rwa [show (9:ℝ) = 3^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)] at h1
  -- the prime q from the gap hypothesis at x := √M − 1
  have hx1s : x₀ ≤ Real.sqrt M - 1 := by
    have h2 : Real.sqrt ((x₁ + 1)^2) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (le_trans hxc hMlo)
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ x₁ + 1)] at h2
    have : x₀ ≤ x₁ := le_max_left _ _
    linarith
  obtain ⟨q, hqprime, hq1, hq2⟩ := hx₀ (Real.sqrt M - 1) hx1s
  haveI : Fact q.Prime := ⟨hqprime⟩
  -- q² + q + 1 ≤ M
  have hqM : q ^ 2 + q + 1 ≤ M := by
    have h1 : ((q:ℝ) + 1) ^ 2 ≤ (M:ℝ) := by nlinarith [hq2, hss, hs3]
    have h2 : ((q^2 + 2*q + 1 : ℕ) : ℝ) ≤ (M:ℝ) := by push_cast; nlinarith [h1]
    have h3 : q^2 + 2*q + 1 ≤ M := by exact_mod_cast h2
    omega
  -- the padded graph and the embedded piece
  obtain ⟨V, hV1, hV2, R, hV3, hsymm, hloop, hc4, hcard, hcount⟩ :=
    exists_padded_graph q M hqM
  obtain ⟨b, E, hsup, hEm, hpiece⟩ :=
    piece_of_abstract_graph n R hsymm hloop hc4 (A n)
      (fun p hp => hAprime n p hp) (by rw [hcard])
  refine ⟨b, E, hsup, hEm, ?_⟩
  -- ===== the numeric chain =====
  have hY0 : (0:ℝ) ≤ Y n := Y_nonneg n
  have hYsq : Real.sqrt (Y n) * Real.sqrt (Y n) = Y n := Real.mul_self_sqrt hY0
  have hYpos : (0:ℝ) < Y n := by linarith
  have hEc0 : (0:ℝ) ≤ (E.card : ℝ) := by positivity
  have haC0 : (0:ℝ) ≤ (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := by
    positivity
  -- the piece inequality, cast to ℝ
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_left M (by omega)
  have hF6 : (orderedEdgeCount R : ℝ) *
      (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) ≤
      2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) := by
    have h2 : ((orderedEdgeCount R * allowedPairCount (A n)
        (fun p q => p * q ≤ n) : ℕ) : ℝ) ≤
        ((2 * E.card * (M * M - M) : ℕ) : ℝ) := Nat.cast_le.2 hpiece
    push_cast [Nat.cast_sub hMM] at h2
    linarith [h2]
  -- q³ ≤ ordered edge count
  have hF7 : (q:ℝ)^3 ≤ (orderedEdgeCount R : ℝ) := by
    have h1 : q^3 ≤ q * (q^2 + q + 1) := by nlinarith [Nat.zero_le q]
    exact_mod_cast le_trans h1 hcount
  -- D-chain
  have hq0 : (0:ℝ) ≤ (1 - δ) * (Real.sqrt M - 1) := by
    have hs1 : (0:ℝ) ≤ Real.sqrt M - 1 := by linarith
    positivity
  have hD2 : ((1 - δ) * (Real.sqrt M - 1))^3 ≤ (q:ℝ)^3 :=
    pow_le_pow_left₀ hq0 hq1 3
  have hD3 : (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) ≤ (Real.sqrt M - 1)^3 := by
    nlinarith [hs3, hss]
  have hMs3 : (0:ℝ) ≤ (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) := by
    nlinarith [hs3, hMr0]
  have hD5 : (1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) ≤ (q:ℝ)^3 := by
    calc (1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))
        ≤ (1 - δ)^3 * (Real.sqrt M - 1)^3 :=
          mul_le_mul_of_nonneg_left hD3 (by positivity)
      _ = ((1 - δ) * (Real.sqrt M - 1))^3 := by ring
      _ ≤ (q:ℝ)^3 := hD2
  have hD7 : ((1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) *
      ((ρ - δ) * (Y n)^2) ≤
      (orderedEdgeCount R : ℝ) *
        (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := by
    apply mul_le_mul (le_trans hD5 hF7) ha (by positivity) (by positivity)
  have hD8 : 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) ≤
      (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by
    have h1 : (M:ℝ) * (M:ℝ) ≤ ((w + δ) * Y n)^2 := by
      have := mul_self_le_mul_self hMr0 hMhi
      nlinarith [this]
    calc 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ))
        ≤ 2 * (E.card : ℝ) * ((w + δ) * Y n)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by ring
  have hD9 : ((1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * (Y n)^2 ≤
      (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by
    calc ((1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * (Y n)^2
        = ((1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * ((ρ - δ) * (Y n)^2) := by
          ring
      _ ≤ (orderedEdgeCount R : ℝ) *
            (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := hD7
      _ ≤ 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) := hF6
      _ ≤ (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := hD8
  have hD10 : (1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) ≤
      2 * (E.card : ℝ) * (w + δ)^2 :=
    le_of_mul_le_mul_right hD9 (by positivity)
  -- lower bound M·√M, upper bound 3M
  have hD11 : (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) ≤
      (M:ℝ) * Real.sqrt M := by
    have hts : Real.sqrt ((w - δ) * Y n) ≤ Real.sqrt M := Real.sqrt_le_sqrt hMlo
    have h1 : ((w - δ) * Y n) * Real.sqrt ((w - δ) * Y n) ≤ (M:ℝ) * Real.sqrt M :=
      mul_le_mul hMlo hts (Real.sqrt_nonneg _) hMr0
    have h2 : Real.sqrt ((w - δ) * Y n) = Real.sqrt (w - δ) * Real.sqrt (Y n) :=
      Real.sqrt_mul hwδ.le _
    calc (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n))
        = ((w - δ) * Y n) * (Real.sqrt (w - δ) * Real.sqrt (Y n)) := by ring
      _ = ((w - δ) * Y n) * Real.sqrt ((w - δ) * Y n) := by rw [h2]
      _ ≤ (M:ℝ) * Real.sqrt M := h1
  have hD13 : (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) -
      3 * ((w + δ) * Y n) ≤ (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) := by
    have h1 : 3 * (M:ℝ) ≤ 3 * ((w + δ) * Y n) := by linarith
    linarith [hD11]
  have hD14 : (1 - δ)^3 * (ρ - δ) *
      ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
      ≤ 2 * (E.card : ℝ) * (w + δ)^2 := by
    calc (1 - δ)^3 * (ρ - δ) *
          ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
        ≤ (1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) :=
          mul_le_mul_of_nonneg_left hD13 (by positivity)
      _ ≤ 2 * (E.card : ℝ) * (w + δ)^2 := hD10
  -- distribute and absorb the lower-order term
  have hD16 : (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) ≤
      (1 - δ)^3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) *
        (Y n * Real.sqrt (Y n)) :=
    mul_le_mul_of_nonneg_right hδcond (by positivity)
  have hD17 : (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) ≤
      ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
    have e1 : (1 - δ)^3 * (ρ - δ) ≤ ρ := by
      have hcube : (1 - δ)^3 ≤ 1 := by
        calc (1 - δ)^3 ≤ 1^3 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ = 1 := one_pow 3
      nlinarith [hcube, hρδ, hδ0]
    have e2 : (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) ≤
        3 * ρ * ((w + δ) * Y n) := by
      have := mul_le_mul_of_nonneg_right e1
        (show (0:ℝ) ≤ 3 * ((w + δ) * Y n) by positivity)
      nlinarith [this]
    have e5 : 3 * ρ * ((w + δ) * Y n) ≤
        (ε/2 * w * Real.sqrt (Y n)) * ((w + δ) * Y n) :=
      mul_le_mul_of_nonneg_right h3ρ (by positivity)
    have e6 : (ε/2 * w * Real.sqrt (Y n)) * ((w + δ) * Y n) ≤
        ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
      have hwd : w ≤ w + δ := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwd (show (0:ℝ) ≤ ε/2 by linarith))
          (Real.sqrt_nonneg (Y n)))
        (show (0:ℝ) ≤ (w + δ) * Y n by positivity)
      nlinarith [this]
    linarith
  have hD18 : 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
      2 * (E.card : ℝ) * (w + δ)^2 := by
    have expand : (1 - δ)^3 * (ρ - δ) *
        ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
        = (1 - δ)^3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) *
            (Y n * Real.sqrt (Y n))
          - (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) := by ring
    have key := hD14
    rw [expand] at key
    have combine : (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) -
        ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
        2 * (E.card : ℝ) * (w + δ)^2 := by linarith [hD16, hD17]
    have alg : 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
        (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) -
          ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
      have hnn : (0:ℝ) ≤ (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by positivity
      nlinarith [hnn, hε]
    linarith
  -- conclude
  have hfin : (g - ε) * (Y n * Real.sqrt (Y n)) ≤ (E.card : ℝ) := by
    have hpos2 : (0:ℝ) < 2 * (w + δ)^2 := by positivity
    have h1 : (2 * (w + δ)^2) * ((g - ε) * (Y n * Real.sqrt (Y n))) ≤
        (2 * (w + δ)^2) * (E.card : ℝ) := by
      calc (2 * (w + δ)^2) * ((g - ε) * (Y n * Real.sqrt (Y n)))
          = 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by ring
        _ ≤ 2 * (E.card : ℝ) * (w + δ)^2 := hD18
        _ = (2 * (w + δ)^2) * (E.card : ℝ) := by ring
    exact le_of_mul_le_mul_left h1 hpos2
  rw [scale_eq hn2]
  exact hfin

/-! ## Assembling the 20 pieces -/

/-- **The piece bridge from counting hypotheses**: the three analytic
inputs produce `PieceBridgeAt C20`. -/
theorem pieceBridge_of_counts (Hw : WindowPrimeCount) (Hp : WindowPairCount)
    (Hq : ShortIntervalPrimes) : PieceBridgeAt C20 := by
  intro ε hε
  classical
  -- per-band eventual pieces at target (g_i − ε/20)·scale n
  have hband : ∀ i : Fin 20, ∀ᶠ n : ℕ in atTop,
      ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ bandSet i n) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      (bandGval i - ε/20) * scale n ≤ (E.card : ℝ) := by
    intro i
    exact band_piece_eventually (fun n => bandSet i n)
      (fun n p h => bandSet_prime h)
      (bandW i) (bandRho i) (bandGval i) (bandW_pos i)
      (bandG_identity i) Hq
      (fun δ hδ => (Hw δ hδ).mono fun n h => h i)
      (fun δ hδ => (Hp δ hδ).mono fun n h => h i)
      (by positivity)
  -- support size bound: Σ |S_i| ≤ ε·scale n eventually
  have hsupp : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin 20, ((bandSet i n).card : ℝ)) ≤ ε * scale n := by
    set W : ℝ := ∑ i : Fin 20, bandW i with hW
    have hthr : ∀ᶠ n : ℕ in atTop, ((W + 20) / ε) ^ 2 ≤ Y n :=
      tendsto_Y_atTop.eventually_ge_atTop _
    filter_upwards [Hw 1 one_pos, hthr, eventually_ge_atTop 2,
      tendsto_Y_atTop.eventually_ge_atTop 0] with n h1 hthr hn2 hY0'
    have hY0 : (0:ℝ) ≤ Y n := Y_nonneg n
    have hsum : (∑ i : Fin 20, ((bandSet i n).card : ℝ)) ≤ (W + 20) * Y n := by
      calc (∑ i : Fin 20, ((bandSet i n).card : ℝ))
          ≤ ∑ i : Fin 20, (bandW i + 1) * Y n :=
            Finset.sum_le_sum fun i _ => (h1 i).2
        _ = (W + 20) * Y n := by
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_add_distrib, hW]
            simp
    have hWY : (W + 20) ≤ ε * Real.sqrt (Y n) := by
      have hq0 : (0:ℝ) ≤ (W + 20) / ε := by
        have hWpos : (0:ℝ) < W + 20 := by
          have : (0:ℝ) < W := by
            rw [hW]
            exact Finset.sum_pos (fun i _ => bandW_pos i) Finset.univ_nonempty
          linarith
        positivity
      have hs := (Real.le_sqrt hq0 (Y_nonneg n)).2 hthr
      calc W + 20 = (W + 20) / ε * ε := by field_simp
        _ ≤ Real.sqrt (Y n) * ε := mul_le_mul_of_nonneg_right hs hε.le
        _ = ε * Real.sqrt (Y n) := by ring
    calc (∑ i : Fin 20, ((bandSet i n).card : ℝ))
        ≤ (W + 20) * Y n := hsum
      _ ≤ (ε * Real.sqrt (Y n)) * Y n :=
          mul_le_mul_of_nonneg_right hWY hY0
      _ = ε * (Y n * Real.sqrt (Y n)) := by ring
      _ = ε * scale n := by rw [scale_eq hn2]
  filter_upwards [Filter.eventually_all.2 hband, hsupp] with n hn hs
  choose b E hsup hEm hcount using hn
  refine ⟨20, b, fun i => bandSet i n, E, hsup,
    fun i j hij => bandSet_disjoint hij n, fun i m hm => hEm i m hm, hs, ?_⟩
  have h1 : (C20 - ε) * scale n = ∑ i : Fin 20, (bandGval i - ε/20) * scale n := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_bandGval, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  exact Finset.sum_le_sum fun i _ => hcount i

/-! ## The final conditional theorem -/

/-- **Final theorem (conditional on the three counting hypotheses).**
For every `c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_final (Hw : WindowPrimeCount) (Hp : WindowPairCount)
    (Hq : ShortIntervalPrimes) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499_of_uniform_pieces (pieceBridge_of_counts Hw Hp Hq) hc

end Erdos425
