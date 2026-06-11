/-
# The pair counts from the Prime Number Theorem

This file derives `WindowPairCount` — the hyperbola-restricted ordered pair
counts of the 20 bands — from `PrimeNumberTheorem` alone, completing the
chain started in `PNT.lean`.

Strategy (per band `(a,b,c,d)`, with `m := 1/b`, so that `m·b = 1` and
`c ≤ m ≤ d` for every band):

* **actual×actual** pairs: all allowed (`b² ≤ 1`); ordered count
  `M_a(M_a−1) → 4P²·Y²`;
* **rectangle part** `(c, m]`: every actual prime pairs with every high
  prime `r ≤ m√n` (`p·r ≤ b·m·n = n`); ordered count `2·M_a·H_rect`;
* **hyperbola part** `(m, d]`: partitioned into `T` arithmetic slices
  `(u_k, u_{k+1}]`; on each slice the actual partner runs up to
  `(1/u_{k+1})√n`.  The Riemann lower sum approaches the log-integral via
  the per-slice bound `log u₊ − log u ≤ (u₊−u)/u` and telescoping, with an
  explicit `(U−L)²/(T·L²)` error that is absorbed by choosing `T` large.

No axioms, no `sorry`.
-/
import Erdos425.PNT
import Mathlib.Algebra.BigOperators.Field

namespace Erdos425

open Filter Bands Topology

set_option maxHeartbeats 8000000

/-! ## Generic window-count asymptotics -/

/-- The window count `|winSet α β n| / Y n → 2(β−α)`. -/
lemma tendsto_winSet_card (hPNT : PrimeNumberTheorem) {α β : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    Tendsto (fun n : ℕ => ((winSet α β n).card : ℝ) / Y n) atTop
      (𝓝 (2 * (β : ℝ) - 2 * (α : ℝ))) := by
  have hA := tendsto_pi_cutoff_div_Y hPNT hα
  have hB := tendsto_pi_cutoff_div_Y hPNT hβ
  have hsum := hB.sub hA
  refine Tendsto.congr' ?_ hsum
  filter_upwards [winSet_card hα hβ hαβ] with n e1
  have m1 : Nat.primeCounting (cutoff α n) ≤ Nat.primeCounting (cutoff β n) :=
    Nat.monotone_primeCounting (cutoff_mono hα hβ hαβ n)
  rw [e1]
  push_cast [Nat.cast_sub m1]
  ring

/-- Window membership gives the squared bounds. -/
lemma winSet_mem_bounds {α β : ℚ} {n p : ℕ} (h : p ∈ winSet α β n) :
    α ^ 2 * n < ((p:ℚ)) ^ 2 ∧ ((p:ℚ)) ^ 2 ≤ β ^ 2 * n :=
  (Finset.mem_filter.1 h).2.2

lemma winSet_prime {α β : ℚ} {n p : ℕ} (h : p ∈ winSet α β n) : p.Prime :=
  (Finset.mem_filter.1 h).2.1

lemma winSet_subset {α α' β' β : ℚ} (h1 : α ≤ α') (h2 : β' ≤ β)
    (hα : 0 ≤ α) (hβ' : 0 ≤ β') {n : ℕ} : winSet α' β' n ⊆ winSet α β n := by
  intro p hp
  obtain ⟨hmem, hprime, hlo, hhi⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨hmem, hprime, ?_, ?_⟩
  · have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
    have h3 : α ^ 2 ≤ α' ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hn]
  · have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
    have h3 : β' ^ 2 ≤ β ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hn]

/-- Two windows with separated endpoints are disjoint. -/
lemma winSet_disjoint {α β α' β' : ℚ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hsep : β ≤ α' ∨ β' ≤ α) (n : ℕ) :
    Disjoint (winSet α β n) (winSet α' β' n) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact not_inWin_both hβ hβ' hsep (Finset.mem_filter.1 hp).2.2
    (Finset.mem_filter.1 hp').2.2

/-- Members of separated windows are distinct. -/
lemma winSet_ne {α β α' β' : ℚ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hsep : β ≤ α' ∨ β' ≤ α) {n p r : ℕ}
    (hp : p ∈ winSet α β n) (hr : r ∈ winSet α' β' n) : p ≠ r := by
  intro h
  subst h
  exact (Finset.disjoint_left.1 (winSet_disjoint hβ hβ' hsep n)) hp hr

/-- The hyperbola constraint for window pairs: if `β·θ ≤ 1` then the
products stay below `n`. -/
lemma winSet_pair_allowed {α β γ θ : ℚ} (hβ : 0 < β) (hθ : 0 < θ)
    (hprod : β * θ ≤ 1) {n p r : ℕ}
    (hp : p ∈ winSet α β n) (hr : r ∈ winSet γ θ n) : p * r ≤ n := by
  obtain ⟨-, h2⟩ := winSet_mem_bounds hp
  obtain ⟨-, h4⟩ := winSet_mem_bounds hr
  have h5 : (((p * r) : ℕ) : ℚ) ^ 2 ≤ ((n : ℕ) : ℚ) ^ 2 := by
    push_cast
    calc ((p:ℚ) * r) ^ 2 = (p:ℚ)^2 * (r:ℚ)^2 := by ring
      _ ≤ (β^2 * n) * (θ^2 * n) := by
          apply mul_le_mul h2 h4 (by positivity) (by positivity)
      _ = (β * θ)^2 * (n:ℚ)^2 := by ring
      _ ≤ 1 * (n:ℚ)^2 := by
          apply mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [hprod, mul_pos hβ hθ]
      _ = (n:ℚ)^2 := by ring
  have h6 : (p * r)^2 ≤ n^2 := by exact_mod_cast h5
  by_contra hcon
  push Not at hcon
  have := Nat.pow_lt_pow_left hcon (n := 2) (by norm_num)
  omega

/-! ## Arithmetic partitions and the Riemann log bound -/

/-- Arithmetic partition points of `[L, U]`. -/
def pt (L U : ℚ) (T : ℕ) (k : ℕ) : ℚ := L + (U - L) * k / T

lemma pt_zero (L U : ℚ) (T : ℕ) : pt L U T 0 = L := by
  unfold pt
  simp

lemma pt_last (L U : ℚ) {T : ℕ} (hT : 0 < T) : pt L U T T = U := by
  unfold pt
  have hT' : (T:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  field_simp
  ring

lemma pt_step (L U : ℚ) {T : ℕ} (hT : 0 < T) (k : ℕ) :
    pt L U T (k+1) - pt L U T k = (U - L) / T := by
  unfold pt
  have hT' : (T:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  push_cast
  field_simp
  ring

lemma pt_mono (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) {j k : ℕ}
    (hjk : j ≤ k) : pt L U T j ≤ pt L U T k := by
  unfold pt
  have hT' : (0:ℚ) < (T:ℚ) := by exact_mod_cast hT
  have hjk' : (j:ℚ) ≤ (k:ℚ) := by exact_mod_cast hjk
  have h0 : (0:ℚ) ≤ U - L := by linarith
  have h1 : (U - L) * j ≤ (U - L) * k := mul_le_mul_of_nonneg_left hjk' h0
  have h2 : (U - L) * j / T ≤ (U - L) * k / T := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

lemma pt_lb (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) (k : ℕ) :
    L ≤ pt L U T k := by
  have := pt_mono L U hLU hT (Nat.zero_le k)
  rwa [pt_zero] at this

lemma pt_ub (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) {k : ℕ} (hk : k ≤ T) :
    pt L U T k ≤ U := by
  have := pt_mono L U hLU hT hk
  rwa [pt_last L U hT] at this

/-- **Riemann lower bound for the log integral**: the right-endpoint lower
sum of `1/x` on `[L, U]` reaches `log U − log L` up to an explicit
`(U−L)²/(T·L²)` error. -/
lemma riemann_log_lower {L U : ℚ} (hL : 0 < L) (hLU : L ≤ U) {T : ℕ}
    (hT : 0 < T) :
    Real.log (U:ℝ) - Real.log (L:ℝ) - ((U:ℝ) - L)^2 / (T * (L:ℝ)^2) ≤
      ∑ k ∈ Finset.range T,
        (((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)) /
          ((pt L U T (k+1) : ℚ) : ℝ) := by
  have hLR : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  -- telescoping
  have htel : ∑ k ∈ Finset.range T,
      (Real.log ((pt L U T (k+1) : ℚ) : ℝ) - Real.log ((pt L U T k : ℚ) : ℝ))
      = Real.log (U:ℝ) - Real.log (L:ℝ) := by
    rw [Finset.sum_range_sub (f := fun k => Real.log ((pt L U T k : ℚ) : ℝ))]
    have e1 : ((pt L U T T : ℚ) : ℝ) = (U:ℝ) := by
      exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) (pt_last L U hT)
    have e0 : ((pt L U T 0 : ℚ) : ℝ) = (L:ℝ) := by
      exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) (pt_zero L U T)
    rw [e1, e0]
  -- per-slice bound
  have key : ∀ k ∈ Finset.range T,
      (Real.log ((pt L U T (k+1) : ℚ) : ℝ) - Real.log ((pt L U T k : ℚ) : ℝ))
        - ((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2)
      ≤ (((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)) /
          ((pt L U T (k+1) : ℚ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hLu : (L:ℝ) ≤ ((pt L U T k : ℚ) : ℝ) := by
      exact_mod_cast pt_lb L U hLU hT k
    have hLv : (L:ℝ) ≤ ((pt L U T (k+1) : ℚ) : ℝ) := by
      exact_mod_cast pt_lb L U hLU hT (k+1)
    have huv : ((pt L U T k : ℚ) : ℝ) ≤ ((pt L U T (k+1) : ℚ) : ℝ) := by
      exact_mod_cast pt_mono L U hLU hT (Nat.le_succ k)
    set u : ℝ := ((pt L U T k : ℚ) : ℝ) with hu
    set v : ℝ := ((pt L U T (k+1) : ℚ) : ℝ) with hv
    have hupos : 0 < u := lt_of_lt_of_le hLR hLu
    have hvpos : 0 < v := lt_of_lt_of_le hLR hLv
    have hstep : v - u = ((U:ℝ) - L) / T := by
      have := pt_step L U hT k
      have hcast : ((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)
          = (((U - L) / T : ℚ) : ℝ) := by exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) this
      rw [← hu, ← hv] at hcast
      rw [hcast]
      push_cast
      ring
    -- log v − log u ≤ (v−u)/u
    have hlog : Real.log v - Real.log u ≤ (v - u) / u := by
      rw [← Real.log_div hvpos.ne' hupos.ne']
      have h1 : Real.log (v/u) ≤ v/u - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : v/u - 1 = (v - u)/u := by field_simp
      linarith
    -- (v−u)/u − (v−u)/v ≤ (U−L)²/(T²L²)
    have herr : (v - u)/u - (v - u)/v ≤ ((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2) := by
      have h1 : (v - u)/u - (v - u)/v = (v - u)^2 / (u * v) := by
        field_simp
      rw [h1, hstep]
      have h2 : (L:ℝ)^2 ≤ u * v := by nlinarith [hLu, hLv, hLR]
      have h3 : (((U:ℝ) - L)/T)^2 = ((U:ℝ) - L)^2/(T:ℝ)^2 := by
        rw [div_pow]
      rw [h3, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- combine
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, htel, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have herr_total : (T:ℝ) * (((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2))
      = ((U:ℝ) - L)^2 / ((T:ℝ) * (L:ℝ)^2) := by
    field_simp
  rw [herr_total] at hsum
  exact hsum

/-! ## The combinatorial pair-count lower bound (one band) -/

/-- Pieces with second components in disjoint sets are disjoint. -/
lemma pairs_disjoint_snd {X X' : Finset (ℕ × ℕ)} {t t' : Finset ℕ}
    (hX : ∀ pq ∈ X, pq.2 ∈ t) (hX' : ∀ pq ∈ X', pq.2 ∈ t')
    (h : Disjoint t t') : Disjoint X X' := by
  rw [Finset.disjoint_left]
  intro pq hp hp'
  exact Finset.disjoint_left.1 h (hX pq hp) (hX' pq hp')

/-- Pieces with first components in disjoint sets are disjoint. -/
lemma pairs_disjoint_fst {X X' : Finset (ℕ × ℕ)} {t t' : Finset ℕ}
    (hX : ∀ pq ∈ X, pq.1 ∈ t) (hX' : ∀ pq ∈ X', pq.1 ∈ t')
    (h : Disjoint t t') : Disjoint X X' := by
  rw [Finset.disjoint_left]
  intro pq hp hp'
  exact Finset.disjoint_left.1 h (hX pq hp) (hX' pq hp')

section OneBand

variable {a b c d : ℚ}

/-- Bundle of rational facts for one band (with `m := 1/b`). -/
structure BandHyp (a b c d : ℚ) : Prop where
  ha : 0 < a
  hab : a < b
  hbc : b ≤ c
  hcm : c ≤ 1/b
  hmd : 1/b ≤ d
  had : a * d ≤ 1

namespace BandHyp

lemma hb (H : BandHyp a b c d) : 0 < b := lt_trans H.ha H.hab

lemma hc (H : BandHyp a b c d) : 0 < c := lt_of_lt_of_le H.hb H.hbc

lemma hm (H : BandHyp a b c d) : 0 < 1/b := by
  have := H.hb
  positivity

lemma hd (H : BandHyp a b c d) : 0 < d := lt_of_lt_of_le H.hm H.hmd

end BandHyp

end OneBand

/-- **Combinatorial lower bound** for the ordered allowed pairs of one band:
actual×actual pairs, the full rectangle, and the hyperbola slices are
pairwise disjoint families of allowed pairs. -/
lemma pair_count_lower (H : BandHyp a b c d) {T : ℕ} (hT : 0 < T) (n : ℕ) :
    (winSet a b n).card * (winSet a b n).card - (winSet a b n).card
      + 2 * ((winSet a b n).card * (winSet c (1/b) n).card)
      + 2 * ∑ k ∈ Finset.range T,
          (winSet a (1/(pt (1/b) d T (k+1))) n).card *
            (winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card
      ≤ allowedPairCount (winSet a b n ∪ winSet c d n) (fun p q => p * q ≤ n) := by
  classical
  have ha := H.ha
  have hb := H.hb
  have hc := H.hc
  have hm := H.hm
  have hd := H.hd
  have hbm : b ≤ 1/b := le_trans H.hbc H.hcm
  have hbb : b * b ≤ 1 := by
    have h1 : b * b ≤ b * (1/b) := mul_le_mul_of_nonneg_left hbm hb.le
    rwa [mul_one_div_cancel hb.ne'] at h1
  -- slice endpoint facts
  have hpt_lo : ∀ k : ℕ, 1/b ≤ pt (1/b) d T k := fun k => pt_lb _ _ H.hmd hT k
  have hpt_pos : ∀ k : ℕ, 0 < pt (1/b) d T k :=
    fun k => lt_of_lt_of_le hm (hpt_lo k)
  have hpt_hi : ∀ k : ℕ, k ≤ T → pt (1/b) d T k ≤ d :=
    fun k hk => pt_ub _ _ H.hmd hT hk
  have hek_pos : ∀ k : ℕ, 0 < 1/(pt (1/b) d T (k+1)) := fun k => by
    have := hpt_pos (k+1)
    positivity
  have hek_le_b : ∀ k : ℕ, 1/(pt (1/b) d T (k+1)) ≤ b := by
    intro k
    have h1 : 1/(pt (1/b) d T (k+1)) ≤ 1/(1/b) :=
      one_div_le_one_div_of_le hm (hpt_lo (k+1))
    rwa [one_div_one_div] at h1
  have ha_le_ek : ∀ k : ℕ, k + 1 ≤ T → a ≤ 1/(pt (1/b) d T (k+1)) := by
    intro k hk
    have h1 : a ≤ 1/d := by
      rw [le_div_iff₀ hd]
      exact H.had
    have h2 : 1/d ≤ 1/(pt (1/b) d T (k+1)) :=
      one_div_le_one_div_of_le (hpt_pos (k+1)) (hpt_hi (k+1) hk)
    linarith
  have hprod_ek : ∀ k : ℕ, (1/(pt (1/b) d T (k+1))) * pt (1/b) d T (k+1) ≤ 1 := by
    intro k
    rw [one_div_mul_cancel (hpt_pos (k+1)).ne']
  -- the pieces
  set A := winSet a b n with hA
  set R := winSet c (1/b) n with hR
  set Ak : ℕ → Finset ℕ := fun k => winSet a (1/(pt (1/b) d T (k+1))) n with hAk
  set Hk : ℕ → Finset ℕ :=
    fun k => winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n with hHk
  set U := A ∪ winSet c d n with hU
  set S := Finset.filter (fun pq : ℕ × ℕ => pq.1 * pq.2 ≤ n) U.offDiag with hSdef
  -- window inclusions
  have hRsub : R ⊆ winSet c d n := winSet_subset le_rfl H.hmd hc.le hm.le
  have hAksub : ∀ k, Ak k ⊆ A :=
    fun k => winSet_subset le_rfl (hek_le_b k) ha.le (hek_pos k).le
  have hHksub : ∀ k, k + 1 ≤ T → Hk k ⊆ winSet c d n := fun k hk =>
    winSet_subset (le_trans H.hcm (hpt_lo k)) (hpt_hi (k+1) hk) hc.le
      (hpt_pos (k+1)).le
  have hHkbig : ∀ k, k + 1 ≤ T → Hk k ⊆ winSet (1/b) d n := fun k hk =>
    winSet_subset (hpt_lo k) (hpt_hi (k+1) hk) hm.le (hpt_pos (k+1)).le
  -- piece memberships in S
  have hX1S : A.offDiag ⊆ S := by
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr, hne⟩ := Finset.mem_offDiag.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_left _ hp, Finset.mem_union_left _ hr, hne⟩, ?_⟩
    exact winSet_pair_allowed hb hb hbb hp hr
  have hX2S : A ×ˢ R ⊆ S := by
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_left _ hp,
      Finset.mem_union_right _ (hRsub hr), ?_⟩, ?_⟩
    · exact winSet_ne hb.le hm.le (Or.inl H.hbc) hp hr
    · refine winSet_pair_allowed hb hm ?_ hp hr
      rw [mul_one_div_cancel hb.ne']
  have hX3S : R ×ˢ A ⊆ S := by
    rintro ⟨r, p⟩ hpr
    obtain ⟨hr, hp⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_right _ (hRsub hr),
      Finset.mem_union_left _ hp, ?_⟩, ?_⟩
    · exact (winSet_ne hb.le hm.le (Or.inl H.hbc) hp hr).symm
    · refine winSet_pair_allowed hm hb ?_ hr hp
      rw [one_div_mul_cancel hb.ne']
  have hX4S : ∀ k, k + 1 ≤ T → Ak k ×ˢ Hk k ⊆ S := by
    intro k hk
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    have hsep : 1/(pt (1/b) d T (k+1)) ≤ pt (1/b) d T k :=
      le_trans (hek_le_b k) (le_trans hbm (hpt_lo k))
    refine ⟨⟨Finset.mem_union_left _ (hAksub k hp),
      Finset.mem_union_right _ (hHksub k hk hr), ?_⟩, ?_⟩
    · exact winSet_ne (hek_pos k).le (hpt_pos (k+1)).le (Or.inl hsep) hp hr
    · exact winSet_pair_allowed (hek_pos k) (hpt_pos (k+1))
        (le_of_eq (one_div_mul_cancel (hpt_pos (k+1)).ne')) hp hr
  have hX5S : ∀ k, k + 1 ≤ T → Hk k ×ˢ Ak k ⊆ S := by
    intro k hk
    rintro ⟨r, p⟩ hpr
    obtain ⟨hr, hp⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    have hsep : 1/(pt (1/b) d T (k+1)) ≤ pt (1/b) d T k :=
      le_trans (hek_le_b k) (le_trans hbm (hpt_lo k))
    refine ⟨⟨Finset.mem_union_right _ (hHksub k hk hr),
      Finset.mem_union_left _ (hAksub k hp), ?_⟩, ?_⟩
    · exact (winSet_ne (hek_pos k).le (hpt_pos (k+1)).le (Or.inl hsep) hp hr).symm
    · refine winSet_pair_allowed (hpt_pos (k+1)) (hek_pos k) ?_ hr hp
      rw [mul_one_div, div_self (hpt_pos (k+1)).ne']
  -- component extractors
  set X4 := (Finset.range T).biUnion (fun k => Ak k ×ˢ Hk k) with hX4def
  set X5 := (Finset.range T).biUnion (fun k => Hk k ×ˢ Ak k) with hX5def
  have hX4_fst : ∀ pq ∈ X4, pq.1 ∈ A := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    exact hAksub k (Finset.mem_product.1 hmem).1
  have hX4_snd : ∀ pq ∈ X4, pq.2 ∈ winSet (1/b) d n := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    rw [Finset.mem_range] at hk
    exact hHkbig k (by omega) (Finset.mem_product.1 hmem).2
  have hX5_fst : ∀ pq ∈ X5, pq.1 ∈ winSet (1/b) d n := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    rw [Finset.mem_range] at hk
    exact hHkbig k (by omega) (Finset.mem_product.1 hmem).1
  have hX5_snd : ∀ pq ∈ X5, pq.2 ∈ A := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    exact hAksub k (Finset.mem_product.1 hmem).2
  -- window-level disjointness
  have dAR : Disjoint A R := winSet_disjoint hb.le hm.le (Or.inl H.hbc) n
  have dAB : Disjoint A (winSet (1/b) d n) :=
    winSet_disjoint hb.le hd.le (Or.inl hbm) n
  have dRB : Disjoint R (winSet (1/b) d n) :=
    winSet_disjoint hm.le hd.le (Or.inl le_rfl) n
  -- group-level disjointness
  have hX1fst : ∀ pq ∈ A.offDiag, pq.1 ∈ A :=
    fun pq h => (Finset.mem_offDiag.1 h).1
  have hX1snd : ∀ pq ∈ A.offDiag, pq.2 ∈ A :=
    fun pq h => (Finset.mem_offDiag.1 h).2.1
  have hX2fst : ∀ pq ∈ A ×ˢ R, pq.1 ∈ A :=
    fun pq h => (Finset.mem_product.1 h).1
  have hX2snd : ∀ pq ∈ A ×ˢ R, pq.2 ∈ R :=
    fun pq h => (Finset.mem_product.1 h).2
  have hX3fst : ∀ pq ∈ R ×ˢ A, pq.1 ∈ R :=
    fun pq h => (Finset.mem_product.1 h).1
  have hX3snd : ∀ pq ∈ R ×ˢ A, pq.2 ∈ A :=
    fun pq h => (Finset.mem_product.1 h).2
  have D12 : Disjoint A.offDiag (A ×ˢ R) := pairs_disjoint_snd hX1snd hX2snd dAR
  have D13 : Disjoint A.offDiag (R ×ˢ A) := pairs_disjoint_fst hX1fst hX3fst dAR
  have D14 : Disjoint A.offDiag X4 := pairs_disjoint_snd hX1snd hX4_snd dAB
  have D15 : Disjoint A.offDiag X5 := pairs_disjoint_fst hX1fst hX5_fst dAB
  have D23 : Disjoint (A ×ˢ R) (R ×ˢ A) := pairs_disjoint_fst hX2fst hX3fst dAR
  have D24 : Disjoint (A ×ˢ R) X4 := pairs_disjoint_snd hX2snd hX4_snd dRB
  have D25 : Disjoint (A ×ˢ R) X5 := pairs_disjoint_fst hX2fst hX5_fst dAB
  have D34 : Disjoint (R ×ˢ A) X4 := pairs_disjoint_fst hX3fst hX4_fst dAR.symm
  have D35 : Disjoint (R ×ˢ A) X5 := pairs_disjoint_fst hX3fst hX5_fst dRB
  have D45 : Disjoint X4 X5 := pairs_disjoint_fst hX4_fst hX5_fst dAB
  -- union, subset, cards
  have hsub : A.offDiag ∪ (A ×ˢ R) ∪ (R ×ˢ A) ∪ X4 ∪ X5 ⊆ S := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset hX1S hX2S) hX3S) ?_) ?_
    · rw [hX4def]
      apply Finset.biUnion_subset.2
      intro k hk
      rw [Finset.mem_range] at hk
      exact hX4S k (by omega)
    · rw [hX5def]
      apply Finset.biUnion_subset.2
      intro k hk
      rw [Finset.mem_range] at hk
      exact hX5S k (by omega)
  have hcardU : (A.offDiag ∪ (A ×ˢ R) ∪ (R ×ˢ A) ∪ X4 ∪ X5).card
      = A.offDiag.card + (A ×ˢ R).card + (R ×ˢ A).card + X4.card + X5.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact D12
    · rw [Finset.disjoint_union_left]
      exact ⟨D13, D23⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨D14, D24⟩, D34⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left,
        Finset.disjoint_union_left]
      exact ⟨⟨⟨D15, D25⟩, D35⟩, D45⟩
  -- slice pairwise disjointness for the biUnions
  have hslice_disj : ∀ j ∈ Finset.range T, ∀ k ∈ Finset.range T, j ≠ k →
      Disjoint (Hk j) (Hk k) := by
    intro j hj k hk hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact winSet_disjoint (hpt_pos (j+1)).le (hpt_pos (k+1)).le
        (Or.inl (pt_mono _ _ H.hmd hT (by omega))) n
    · exact winSet_disjoint (hpt_pos (j+1)).le (hpt_pos (k+1)).le
        (Or.inr (pt_mono _ _ H.hmd hT (by omega))) n
  have hX4card : X4.card = ∑ k ∈ Finset.range T, (Ak k).card * (Hk k).card := by
    rw [hX4def, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ => Finset.card_product _ _
    · intro j hj k hk hjk
      exact pairs_disjoint_snd
        (fun pq h => (Finset.mem_product.1 h).2)
        (fun pq h => (Finset.mem_product.1 h).2)
        (hslice_disj j hj k hk hjk)
  have hX5card : X5.card = ∑ k ∈ Finset.range T, (Ak k).card * (Hk k).card := by
    rw [hX5def, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_product, Nat.mul_comm]
    · intro j hj k hk hjk
      exact pairs_disjoint_fst
        (fun pq h => (Finset.mem_product.1 h).1)
        (fun pq h => (Finset.mem_product.1 h).1)
        (hslice_disj j hj k hk hjk)
  -- conclude
  have hfinal := le_trans (le_of_eq hcardU.symm) (Finset.card_le_card hsub)
  rw [Finset.offDiag_card, Finset.card_product, Finset.card_product,
    hX4card, hX5card] at hfinal
  have hgoal : allowedPairCount (winSet a b n ∪ winSet c d n)
      (fun p q => p * q ≤ n) = S.card := rfl
  rw [hgoal]
  rw [Nat.mul_comm R.card A.card] at hfinal
  simp only [hAk, hHk] at hfinal
  omega

/-! ## The analytic lower bound and the assembly -/

/-- The pair-density constant of a band, with rational parameters cast to ℝ. -/
noncomputable def rhoC (a b c d : ℚ) : ℝ :=
  4 * ((b:ℝ) - (a:ℝ))^2 +
    8 * (((b:ℝ) - a) * (1/(b:ℝ) - c) +
      (Real.log (d:ℝ) - Real.log (1/(b:ℝ))) - (a:ℝ) * ((d:ℝ) - 1/(b:ℝ)))

/-- **Per-band pair count from PNT**: the ordered allowed pairs of the
band's window union reach `(rhoC − δ)·Y²` eventually. -/
lemma band_pair_count (hPNT : PrimeNumberTheorem) (H : BandHyp a b c d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (rhoC a b c d - δ) * (Y n)^2 ≤
      (allowedPairCount (winSet a b n ∪ winSet c d n)
        (fun p q => p * q ≤ n) : ℝ) := by
  classical
  have ha := H.ha
  have hb := H.hb
  have hc := H.hc
  have hm := H.hm
  have hd := H.hd
  -- slice endpoint facts (as in the counting lemma)
  have haR : (0:ℝ) < ((a:ℚ):ℝ) := by exact_mod_cast ha
  have hmR : ((1/b : ℚ) : ℝ) = 1/((b:ℚ):ℝ) := by push_cast; ring
  have hmRpos : (0:ℝ) < ((1/b : ℚ) : ℝ) := by exact_mod_cast hm
  have hdRpos : (0:ℝ) < ((d : ℚ) : ℝ) := by exact_mod_cast hd
  -- choose T to absorb the Riemann error
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt
    (16 * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / (δ * ((1/b : ℚ):ℝ)^2))
  set T : ℕ := T₀ + 1 with hTdef
  have hT : 0 < T := Nat.succ_pos _
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  have hTbig : 16 * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / (δ * ((1/b : ℚ):ℝ)^2)
      < (T:ℝ) := by
    have h2 : (T₀ : ℝ) < (T:ℝ) := by exact_mod_cast Nat.lt_succ_self T₀
    linarith
  have herrT : 8 * ((((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / ((T:ℝ) * ((1/b : ℚ):ℝ)^2))
      ≤ δ / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hTbig
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity)
      (by norm_num : (0:ℝ) < 2)]
    nlinarith [hTbig]
  -- per-slice facts
  have hpt_lo : ∀ k : ℕ, 1/b ≤ pt (1/b) d T k := fun k => pt_lb _ _ H.hmd hT k
  have hpt_pos : ∀ k : ℕ, 0 < pt (1/b) d T k :=
    fun k => lt_of_lt_of_le hm (hpt_lo k)
  have hpt_hi : ∀ k : ℕ, k ≤ T → pt (1/b) d T k ≤ d :=
    fun k hk => pt_ub _ _ H.hmd hT hk
  have hek_pos : ∀ k : ℕ, 0 < 1/(pt (1/b) d T (k+1)) := fun k => by
    have := hpt_pos (k+1)
    positivity
  have ha_le_ek : ∀ k : ℕ, k + 1 ≤ T → a ≤ 1/(pt (1/b) d T (k+1)) := by
    intro k hk
    have h1 : a ≤ 1/d := by
      rw [le_div_iff₀ hd]
      exact H.had
    have h2 : 1/d ≤ 1/(pt (1/b) d T (k+1)) :=
      one_div_le_one_div_of_le (hpt_pos (k+1)) (hpt_hi (k+1) hk)
    linarith
  -- limits of the pieces
  have hM := tendsto_winSet_card hPNT ha hb H.hab.le
  have hRt := tendsto_winSet_card hPNT hc hm H.hcm
  have hAkt : ∀ k ∈ Finset.range T,
      Tendsto (fun n : ℕ =>
        ((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ) / Y n) atTop
      (𝓝 (2 * ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ) - 2 * ((a:ℚ):ℝ))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact tendsto_winSet_card hPNT ha (hek_pos k) (ha_le_ek k (by omega))
  have hHkt : ∀ k ∈ Finset.range T,
      Tendsto (fun n : ℕ =>
        ((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ) / Y n) atTop
      (𝓝 (2 * ((pt (1/b) d T (k+1) : ℚ):ℝ) - 2 * ((pt (1/b) d T k : ℚ):ℝ))) :=
    fun k _ => tendsto_winSet_card hPNT (hpt_pos k) (hpt_pos (k+1))
      (pt_mono _ _ H.hmd hT (Nat.le_succ k))
  -- the combinatorial lower bound, divided by Y²
  set LB : ℕ → ℕ := fun n =>
    (winSet a b n).card * (winSet a b n).card - (winSet a b n).card
      + 2 * ((winSet a b n).card * (winSet c (1/b) n).card)
      + 2 * ∑ k ∈ Finset.range T,
          (winSet a (1/(pt (1/b) d T (k+1))) n).card *
            (winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card with hLBdef
  set PM : ℝ := 2 * ((b:ℚ):ℝ) - 2 * ((a:ℚ):ℝ) with hPM
  set PR : ℝ := 2 * ((1/b : ℚ):ℝ) - 2 * ((c:ℚ):ℝ) with hPR
  set PA : ℕ → ℝ := fun k => 2 * ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ) - 2 * ((a:ℚ):ℝ)
    with hPA
  set PH : ℕ → ℝ := fun k =>
    2 * ((pt (1/b) d T (k+1) : ℚ):ℝ) - 2 * ((pt (1/b) d T k : ℚ):ℝ) with hPH
  have hLBt : Tendsto (fun n : ℕ => (LB n : ℝ) / (Y n)^2) atTop
      (𝓝 (PM * PM - PM * 0 + 2 * (PM * PR) +
        2 * ∑ k ∈ Finset.range T, PA k * PH k)) := by
    have t1 : Tendsto (fun n : ℕ =>
        ((winSet a b n).card : ℝ)/Y n * (((winSet a b n).card : ℝ)/Y n)
          - ((winSet a b n).card : ℝ)/Y n * (Y n)⁻¹) atTop
        (𝓝 (PM * PM - PM * 0)) :=
      (hM.mul hM).sub (hM.mul tendsto_Y_atTop.inv_tendsto_atTop)
    have t2 : Tendsto (fun n : ℕ =>
        2 * (((winSet a b n).card : ℝ)/Y n * (((winSet c (1/b) n).card : ℝ)/Y n)))
        atTop (𝓝 (2 * (PM * PR))) := (hM.mul hRt).const_mul 2
    have t3 : Tendsto (fun n : ℕ =>
        2 * ∑ k ∈ Finset.range T,
          (((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ)/Y n) *
            (((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)/Y n))
        atTop (𝓝 (2 * ∑ k ∈ Finset.range T, PA k * PH k)) := by
      apply Tendsto.const_mul
      exact tendsto_finset_sum _ (fun k hk => (hAkt k hk).mul (hHkt k hk))
    have tall := (t1.add t2).add t3
    refine Tendsto.congr' ?_ tall
    filter_upwards [tendsto_Y_atTop.eventually_gt_atTop 0] with n hY
    have hMM : (winSet a b n).card ≤ (winSet a b n).card * (winSet a b n).card := by
      rcases Nat.eq_zero_or_pos (winSet a b n).card with h | h
      · rw [h]
      · exact Nat.le_mul_of_pos_left _ h
    have hsumeq : ∑ k ∈ Finset.range T,
        (((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ)/Y n) *
          (((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)/Y n)
        = (∑ k ∈ Finset.range T,
            ((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ) *
              ((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)) /
          (Y n)^2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [hsumeq, hLBdef]
    push_cast [Nat.cast_sub hMM]
    field_simp
  -- the limit dominates rhoC − δ/2
  have hlim_ge : rhoC a b c d - δ/2 ≤
      PM * PM - PM * 0 + 2 * (PM * PR) + 2 * ∑ k ∈ Finset.range T, PA k * PH k := by
    -- expand the slice sum
    have hterm : ∀ k ∈ Finset.range T, PA k * PH k =
        4 * ((((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) /
          ((pt (1/b) d T (k+1) : ℚ):ℝ))
        - 4 * ((a:ℚ):ℝ) *
          (((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) := by
      intro k hk
      have hposk : (0:ℝ) < ((pt (1/b) d T (k+1) : ℚ):ℝ) := by
        exact_mod_cast hpt_pos (k+1)
      have hcastinv : ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ)
          = 1/((pt (1/b) d T (k+1) : ℚ):ℝ) := by push_cast; ring
      simp only [hPA, hPH]
      rw [hcastinv]
      field_simp
      ring
    have hsum1 : ∑ k ∈ Finset.range T, PA k * PH k =
        4 * (∑ k ∈ Finset.range T,
          ((((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) /
            ((pt (1/b) d T (k+1) : ℚ):ℝ)))
        - 4 * ((a:ℚ):ℝ) * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ)) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      congr 1
      have htel : ∑ k ∈ Finset.range T,
          ((((pt (1/b) d T (k+1) : ℚ):ℝ)) - (((pt (1/b) d T k : ℚ):ℝ)))
          = ((d:ℚ):ℝ) - ((1/b : ℚ):ℝ) := by
        rw [Finset.sum_range_sub (f := fun k => ((pt (1/b) d T k : ℚ):ℝ))]
        have e1 : ((pt (1/b) d T T : ℚ) : ℝ) = ((d:ℚ):ℝ) := by
          exact_mod_cast congrArg (fun x : ℚ => (x:ℝ)) (pt_last (1/b) d hT)
        have e0 : ((pt (1/b) d T 0 : ℚ) : ℝ) = ((1/b : ℚ):ℝ) := by
          exact_mod_cast congrArg (fun x : ℚ => (x:ℝ)) (pt_zero (1/b) d T)
        rw [e1, e0]
      rw [← htel, Finset.mul_sum]
    have hriemann := riemann_log_lower hm H.hmd hT
    -- assemble
    rw [hsum1]
    unfold rhoC
    have hca : ((a:ℚ):ℝ) = (a:ℝ) := rfl
    have hPMexp : PM = 2 * ((b:ℚ):ℝ) - 2 * ((a:ℚ):ℝ) := hPM
    have hmRR : (1/((b:ℚ):ℝ)) = ((1/b : ℚ):ℝ) := hmR.symm
    rw [hmRR]
    nlinarith [hriemann, herrT, sq_nonneg PM]
  -- conclude
  have hcount := fun n => pair_count_lower H hT n
  filter_upwards [hLBt.eventually (eventually_gt_nhds
      (show (PM * PM - PM * 0 + 2 * (PM * PR) +
        2 * ∑ k ∈ Finset.range T, PA k * PH k) - δ/2
        < PM * PM - PM * 0 + 2 * (PM * PR) +
          2 * ∑ k ∈ Finset.range T, PA k * PH k by linarith)),
    tendsto_Y_atTop.eventually_gt_atTop 0] with n hn hY
  have h1 : (LB n : ℝ) ≤ (allowedPairCount (winSet a b n ∪ winSet c d n)
      (fun p q => p * q ≤ n) : ℝ) := by exact_mod_cast hcount n
  have h2 : (rhoC a b c d - δ) * (Y n)^2 ≤ (LB n : ℝ) := by
    have h3 : rhoC a b c d - δ ≤ (LB n : ℝ) / (Y n)^2 := by linarith [hlim_ge, hn]
    calc (rhoC a b c d - δ) * (Y n)^2 ≤ (LB n : ℝ) / (Y n)^2 * (Y n)^2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (LB n : ℝ) := by field_simp
  linarith

/-! ## The 20 bands satisfy the hypotheses -/

lemma bandHyp_holds : ∀ i : Fin 20,
    BandHyp (bandQ i).1 (bandQ i).2.1 (bandQ i).2.2.1 (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
    exact ⟨by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ],
      by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ]⟩

lemma bandJmid_genJ (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    bandJmid a b c d
      = (b - a) * (1/b - c) + (Real.log d - Real.log (1/b)) - a * (d - 1/b) := by
  unfold bandJmid
  rw [Real.log_mul hd.ne' hb.ne', one_div, Real.log_inv]
  ring

lemma bandJtop_genJ (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hbc : 1/b = c) :
    bandJtop a b c d
      = (b - a) * (1/b - c) + (Real.log d - Real.log (1/b)) - a * (d - 1/b) := by
  unfold bandJtop
  rw [hbc, Real.log_div hd.ne' hc.ne']
  ring

/-- The certified band density constants agree with the cast form used in
the PNT derivation. -/
lemma bandRho_eq : ∀ i : Fin 20,
    bandRho i = rhoC (bandQ i).1 (bandQ i).2.1 (bandQ i).2.2.1 (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
      (unfold bandRho rhoC
       norm_num [bandQ]) <;>
    first
    | (rw [bandJmid_genJ _ _ _ _ (by norm_num) (by norm_num)]
       norm_num)
    | (rw [bandJtop_genJ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
       norm_num)
    | norm_num

/-- `WindowPairCount` follows from the prime number theorem. -/
theorem windowPairCount_of_PNT (hPNT : PrimeNumberTheorem) :
    WindowPairCount := by
  intro δ hδ
  rw [Filter.eventually_all]
  intro i
  have h := band_pair_count hPNT (bandHyp_holds i) hδ
  filter_upwards [h] with n hn
  rw [bandSet_eq_union i n, bandRho_eq i]
  exact hn

/-! ## The final theorem from the Prime Number Theorem alone -/

/-- **Final theorem (PNT only)**: assuming the prime number theorem as the
single external input, for every `c < 3.499` and all sufficiently large
`n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_PNT (hPNT : PrimeNumberTheorem) {c : ℝ}
    (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499_final (windowPrimeCount_of_PNT hPNT)
    (windowPairCount_of_PNT hPNT) (shortIntervalPrimes_of_PNT hPNT) hc

end Erdos425
