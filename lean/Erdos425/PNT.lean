/-
# Deriving the counting hypotheses from the Prime Number Theorem

`Pieces.lean` took three counting statements as hypotheses.  Here we reduce
them to a **single** external input, the prime number theorem itself:

  `PrimeNumberTheorem : π(⌊x⌋) / (x / log x) → 1` .

Assuming only this, this file proves the short-interval prime statement and
the two-sided window prime counts for the 20 bands; `PNTPairs.lean` derives
the pair counts.  No axioms, no `sorry`; `PrimeNumberTheorem` is an
ordinary hypothesis.
-/
import Erdos425.Pieces

namespace Erdos425

open Filter Bands Topology

set_option maxHeartbeats 4000000

/-- **The Prime Number Theorem** (the single assumed analytic input):
`π(⌊x⌋) ∼ x / log x` as `x → ∞`. -/
def PrimeNumberTheorem : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
    atTop (𝓝 1)

/-! ## Rational cutoffs and `Nat.sqrt` arithmetic -/

/-- The largest integer `p` with `p² ≤ q²·n`, for a positive rational `q`. -/
def cutoff (q : ℚ) (n : ℕ) : ℕ := Nat.sqrt (q.num.toNat ^ 2 * n) / q.den

lemma num_toNat_eq {q : ℚ} (hq : 0 < q) : (q.num.toNat : ℚ) = q * q.den := by
  have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq).le
  have h2 : ((q.num.toNat : ℕ) : ℚ) = ((q.num : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h1
  rw [h2]
  have h0 := Rat.num_div_den q
  have hden : ((q.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
  exact (div_eq_iff hden).1 h0

lemma cutoff_spec {q : ℚ} (hq : 0 < q) (n p : ℕ) :
    p ≤ cutoff q n ↔ ((p : ℚ)) ^ 2 ≤ q ^ 2 * n := by
  have hden : 0 < q.den := q.den_pos
  have hdenQ : (0:ℚ) < (q.den : ℚ) := by exact_mod_cast hden
  have hnum := num_toNat_eq hq
  unfold cutoff
  rw [Nat.le_div_iff_mul_le hden, Nat.le_sqrt']
  constructor
  · intro h
    have hQ : (((p * q.den) ^ 2 : ℕ) : ℚ) ≤
        ((q.num.toNat ^ 2 * n : ℕ) : ℚ) := Nat.cast_le.2 h
    push_cast at hQ
    rw [hnum] at hQ
    nlinarith [hQ, mul_pos hdenQ hdenQ]
  · intro h
    have hQ : (((p * q.den) ^ 2 : ℕ) : ℚ) ≤
        ((q.num.toNat ^ 2 * n : ℕ) : ℚ) := by
      push_cast
      rw [hnum]
      nlinarith [h, mul_pos hdenQ hdenQ]
    exact_mod_cast hQ

/-- Real bounds for the cutoff: `q·√n − 2 ≤ cutoff q n ≤ q·√n`. -/
lemma cutoff_real_bounds {q : ℚ} (hq : 0 < q) (n : ℕ) :
    (q : ℝ) * Real.sqrt n - 2 ≤ (cutoff q n : ℝ) ∧
    (cutoff q n : ℝ) ≤ (q : ℝ) * Real.sqrt n := by
  have hden : 0 < q.den := q.den_pos
  have hdenR : (0:ℝ) < (q.den : ℝ) := by exact_mod_cast hden
  have hden1 : (1:ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hden
  have hnumR : ((q.num.toNat : ℝ)) = (q : ℝ) * q.den := by
    have := num_toNat_eq hq
    exact_mod_cast this
  set u : ℕ := q.num.toNat with hu
  set s : ℕ := Nat.sqrt (u ^ 2 * n) with hs
  set c : ℕ := cutoff q n with hc
  have hcv : c * q.den ≤ s := by
    rw [hc, hs]
    exact Nat.div_mul_le_self _ _
  have hceq : c = s / q.den := by rw [hc, hs, hu]; rfl
  have hsv : s < (c + 1) * q.den := by
    rw [hceq]
    have h1 := Nat.div_add_mod s q.den
    have h2 := Nat.mod_lt s hden
    calc s = q.den * (s / q.den) + s % q.den := h1.symm
      _ < q.den * (s / q.den) + q.den := by omega
      _ = (s / q.den + 1) * q.den := by ring
  have hsqrt_eq : Real.sqrt ((u ^ 2 * n : ℕ) : ℝ) = (u : ℝ) * Real.sqrt n := by
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsl : (s : ℝ) ≤ (u : ℝ) * Real.sqrt n := by
    have := Real.nat_sqrt_le_real_sqrt (a := u ^ 2 * n)
    rwa [hsqrt_eq] at this
  have hsu : (u : ℝ) * Real.sqrt n < (s : ℝ) + 1 := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := u ^ 2 * n)
    rw [hsqrt_eq] at this
    exact_mod_cast this
  have hqv : (q : ℝ) * Real.sqrt n * q.den = (u : ℝ) * Real.sqrt n := by
    rw [hnumR]; ring
  constructor
  · -- q√n − 2 ≤ c
    have key : (q : ℝ) * Real.sqrt n * q.den < ((c : ℝ) + 1) * q.den := by
      rw [hqv]
      calc (u:ℝ) * Real.sqrt n < (s : ℝ) + 1 := hsu
        _ ≤ ((c : ℝ) + 1) * q.den := by
            have h3 : (s : ℝ) + 1 ≤ (((c + 1) * q.den : ℕ) : ℝ) := by
              exact_mod_cast hsv
            push_cast at h3
            linarith
    have h2 : (q : ℝ) * Real.sqrt n < (c : ℝ) + 1 :=
      lt_of_mul_lt_mul_right key hdenR.le
    linarith
  · have key : (c : ℝ) * q.den ≤ (q : ℝ) * Real.sqrt n * q.den := by
      rw [hqv]
      calc (c : ℝ) * q.den ≤ (s : ℝ) := by exact_mod_cast hcv
        _ ≤ (u : ℝ) * Real.sqrt n := hsl
    exact le_of_mul_le_mul_right key hdenR

/-! ## The main asymptotic: `π(cutoff q n) / Y n → 2q` -/

lemma tendsto_sqrt_nat_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    refine Tendsto.congr' ?_ (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  exact h1.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_cutoff_atTop {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ((cutoff q n : ℕ) : ℝ)) atTop atTop := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlow : Tendsto (fun n : ℕ => (q : ℝ) * Real.sqrt n - 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact tendsto_sqrt_nat_atTop.const_mul_atTop hqR
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [] with n
  exact (cutoff_real_bounds hq n).1

lemma tendsto_cutoff_div_sqrt {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (cutoff q n : ℝ) / Real.sqrt n) atTop (𝓝 (q : ℝ)) := by
  have hlow : Tendsto (fun n : ℕ => (q : ℝ) - 2 / Real.sqrt n) atTop
      (𝓝 ((q : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_sqrt_nat_atTop)
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hs
    have hb := (cutoff_real_bounds hq n).1
    rw [le_div_iff₀ hs]
    calc ((q:ℝ) - 2 / Real.sqrt n) * Real.sqrt n
        = (q:ℝ) * Real.sqrt n - 2 / Real.sqrt n * Real.sqrt n := by ring
      _ = (q:ℝ) * Real.sqrt n - 2 := by
          rw [div_mul_cancel₀ _ hs.ne']
      _ ≤ (cutoff q n : ℝ) := hb
  · filter_upwards [tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hs
    have hb := (cutoff_real_bounds hq n).2
    exact (div_le_iff₀ hs).2 hb

lemma tendsto_log_div_log_cutoff {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (cutoff q n)) atTop (𝓝 2) := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hA : Tendsto (fun n : ℕ => Real.log ((cutoff q n : ℝ) / Real.sqrt n))
      atTop (𝓝 (Real.log q)) :=
    ((Real.continuousAt_log hqR.ne').tendsto).comp (tendsto_cutoff_div_sqrt hq)
  have hAL : Tendsto (fun n : ℕ =>
      Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n) atTop (𝓝 0) :=
    hA.div_atTop tendsto_log_nat_atTop
  have hfin : Tendsto (fun n : ℕ =>
      1 / (Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n + 1/2))
      atTop (𝓝 2) := by
    have h2 : Tendsto (fun n : ℕ =>
        Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n + 1/2) atTop
        (𝓝 (0 + 1/2)) := hAL.add tendsto_const_nhds
    rw [show (0:ℝ) + 1/2 = 1/2 by norm_num] at h2
    have h3 := h2.inv₀ (by norm_num : (1:ℝ)/2 ≠ 0)
    have h5 : ((1:ℝ)/2)⁻¹ = 2 := by norm_num
    rw [h5] at h3
    exact Tendsto.congr (fun n => (one_div _).symm) h3
  refine Tendsto.congr' ?_ hfin
  filter_upwards [(tendsto_cutoff_atTop hq).eventually_ge_atTop 2,
    eventually_ge_atTop 2, tendsto_log_nat_atTop.eventually_gt_atTop 0,
    tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hK2 hn2 hlogn hsn
  have hKpos : (0:ℝ) < (cutoff q n : ℝ) := by linarith
  have hlogK : 0 < Real.log (cutoff q n) := by
    apply Real.log_pos
    linarith
  have hsplit : Real.log (cutoff q n) =
      Real.log ((cutoff q n : ℝ) / Real.sqrt n) + Real.log n / 2 := by
    have h1 : Real.log ((cutoff q n : ℝ) / Real.sqrt n) =
        Real.log (cutoff q n) - Real.log (Real.sqrt n) :=
      Real.log_div hKpos.ne' hsn.ne'
    rw [h1, Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  have hne : Real.log ((cutoff q n : ℝ) / Real.sqrt n) + Real.log n / 2 ≠ 0 := by
    rw [← hsplit]
    exact hlogK.ne'
  rw [hsplit]
  field_simp

/-- **Main asymptotic**: `π(cutoff q n) / Y n → 2q` under PNT. -/
lemma tendsto_pi_cutoff_div_Y (hPNT : PrimeNumberTheorem) {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (cutoff q n) : ℝ) / Y n) atTop
      (𝓝 (2 * (q : ℝ))) := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- PNT along the cutoff sequence
  have h1 : Tendsto (fun n : ℕ =>
      (Nat.primeCounting (cutoff q n) : ℝ) /
        ((cutoff q n : ℝ) / Real.log (cutoff q n))) atTop (𝓝 1) := by
    have hcomp := hPNT.comp (tendsto_cutoff_atTop hq)
    refine Tendsto.congr (fun n => ?_) hcomp
    simp [Function.comp, Nat.floor_natCast]
  have h3 := tendsto_cutoff_div_sqrt hq
  have h4 := tendsto_log_div_log_cutoff hq
  have hprod : Tendsto (fun n : ℕ =>
      ((Nat.primeCounting (cutoff q n) : ℝ) /
        ((cutoff q n : ℝ) / Real.log (cutoff q n))) *
      ((cutoff q n : ℝ) / Real.sqrt n) *
      (Real.log n / Real.log (cutoff q n))) atTop (𝓝 (1 * (q : ℝ) * 2)) :=
    (h1.mul h3).mul h4
  rw [show (1 : ℝ) * (q : ℝ) * 2 = 2 * (q : ℝ) by ring] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [(tendsto_cutoff_atTop hq).eventually_ge_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop 0,
    tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hK2 hlogn hsn
  have hKpos : (0:ℝ) < (cutoff q n : ℝ) := by linarith
  have hlogK : 0 < Real.log (cutoff q n) := Real.log_pos (by linarith)
  unfold Y
  field_simp

/-! ## Short-interval primes from PNT -/

lemma exists_prime_between {a b : ℕ}
    (h : Nat.primeCounting a < Nat.primeCounting b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range (b+1)).filter Nat.Prime ⊆
      (Finset.range (a+1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hpa
    push Not at hpa
    exact absurd (hcon p hp.2 hpa) (not_lt.2 hp.1)
  have hle : Nat.primeCounting b ≤ Nat.primeCounting a := by
    rw [Nat.primeCounting, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  omega

/-- `ShortIntervalPrimes` follows from the prime number theorem. -/
theorem shortIntervalPrimes_of_PNT (hPNT : PrimeNumberTheorem) :
    ShortIntervalPrimes := by
  intro δ hδ
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · -- trivial: (1−δ)x ≤ 0
    refine ⟨2, fun x hx => ⟨2, Nat.prime_two, ?_, by exact_mod_cast hx⟩⟩
    have : (1 - δ) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · -- main case 0 < δ < 1
    have h1δ : (0:ℝ) < 1 - δ := by linarith
    -- π(⌊(1−δ)x⌋) / (x/log x) → 1 − δ
    have hg : Tendsto (fun x : ℝ =>
        (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x)) atTop
        (𝓝 (1 - δ)) := by
      have hyx : Tendsto (fun x : ℝ => (1 - δ) * x) atTop atTop :=
        Tendsto.const_mul_atTop h1δ tendsto_id
      have hcomp := hPNT.comp hyx
      -- ratio correction: ((1−δ)x/log((1−δ)x)) / (x/log x) → (1−δ)
      have hratio : Tendsto (fun x : ℝ =>
          ((1 - δ) * x / Real.log ((1 - δ) * x)) / (x / Real.log x)) atTop
          (𝓝 (1 - δ)) := by
        have hlograt : Tendsto (fun x : ℝ =>
            Real.log x / Real.log ((1 - δ) * x)) atTop (𝓝 1) := by
          have hsplit : (fun x : ℝ => Real.log x / Real.log ((1 - δ) * x))
              =ᶠ[atTop] (fun x : ℝ => 1 / (Real.log (1 - δ) / Real.log x + 1)) := by
            filter_upwards [eventually_gt_atTop (1:ℝ),
              Real.tendsto_log_atTop.eventually_gt_atTop
                (max 1 (1 - Real.log (1 - δ)))] with x hx1 hlx
            have hlogx : 0 < Real.log x := by
              have h1 : (1:ℝ) ≤ max 1 (1 - Real.log (1 - δ)) := le_max_left _ _
              linarith
            have hxpos : (0:ℝ) < x := by linarith
            have hmul : Real.log ((1 - δ) * x) =
                Real.log (1 - δ) + Real.log x :=
              Real.log_mul h1δ.ne' hxpos.ne'
            have hne : Real.log (1 - δ) + Real.log x ≠ 0 := by
              have : 1 - Real.log (1 - δ) < Real.log x :=
                lt_of_le_of_lt (le_max_right _ _) hlx
              nlinarith [this]
            rw [hmul]
            field_simp
          refine Tendsto.congr' hsplit.symm ?_
          have hAL : Tendsto (fun x : ℝ =>
              Real.log (1 - δ) / Real.log x + 1) atTop (𝓝 (0 + 1)) :=
            (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
              tendsto_const_nhds
          rw [show (0:ℝ) + 1 = 1 by norm_num] at hAL
          have h3 := hAL.inv₀ (by norm_num : (1:ℝ) ≠ 0)
          rw [inv_one] at h3
          exact Tendsto.congr (fun x => (one_div _).symm) h3
        have := hlograt.const_mul (1 - δ)
        rw [mul_one] at this
        refine Tendsto.congr' ?_ this
        filter_upwards [eventually_gt_atTop (max 1 (1/(1-δ))),
          Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hlx
        have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hxpos : (0:ℝ) < x := by linarith
        have hlogy : 0 < Real.log ((1 - δ) * x) := by
          apply Real.log_pos
          rw [max_lt_iff] at hx
          calc 1 = (1 - δ) * (1/(1 - δ)) := by field_simp
            _ < (1 - δ) * x := by
                exact mul_lt_mul_of_pos_left hx.2 h1δ
        field_simp
      have hfull := hcomp.mul hratio
      rw [one_mul] at hfull
      refine Tendsto.congr' ?_ hfull
      filter_upwards [eventually_gt_atTop (max 1 (1/(1-δ))),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hlx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogy : 0 < Real.log ((1 - δ) * x) := by
        apply Real.log_pos
        rw [max_lt_iff] at hx
        calc 1 = (1 - δ) * (1/(1 - δ)) := by field_simp
          _ < (1 - δ) * x := by
              exact mul_lt_mul_of_pos_left hx.2 h1δ
      have hy : (0:ℝ) < (1 - δ) * x := by positivity
      simp only [Function.comp]
      field_simp
    -- the difference is eventually positive
    have hdiff : Tendsto (fun x : ℝ =>
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) -
        (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x)) atTop
        (𝓝 (1 - (1 - δ))) := hPNT.sub hg
    rw [show (1 : ℝ) - (1 - δ) = δ by ring] at hdiff
    have hev : ∀ᶠ x : ℝ in atTop,
        Nat.primeCounting ⌊(1 - δ) * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
      have hpos := hdiff.eventually (eventually_gt_nhds (show (0:ℝ) < δ from hδ))
      filter_upwards [hpos, eventually_gt_atTop (1:ℝ),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hx1 hlx
      by_contra hcon
      push Not at hcon
      have hxlog : (0:ℝ) < x / Real.log x := by positivity
      have hle : ((Nat.primeCounting ⌊x⌋₊ : ℝ)) ≤
          (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) := by exact_mod_cast hcon
      have hle2 : ((Nat.primeCounting ⌊x⌋₊ : ℝ)) / (x / Real.log x) ≤
          (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x) := by
        gcongr
      linarith
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hev
    refine ⟨max x₀ 1, fun x hx => ?_⟩
    have hx1 : (1:ℝ) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨p, hp, hp1, hp2⟩ :=
      exists_prime_between (hx₀ x (le_trans (le_max_left _ _) hx))
    refine ⟨p, hp, ?_, ?_⟩
    · have hfl : ((⌊(1 - δ) * x⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hp1
      have hlt := Nat.lt_floor_add_one ((1 - δ) * x)
      linarith
    · have := Nat.floor_le (show (0:ℝ) ≤ x by linarith)
      have hfl : (p : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hp2
      linarith

/-! ## Window prime counts from PNT -/

lemma cutoff_mono {q r : ℚ} (hq : 0 < q) (hr : 0 < r) (hqr : q ≤ r) (n : ℕ) :
    cutoff q n ≤ cutoff r n := by
  rw [cutoff_spec hr n]
  have h1 : ((cutoff q n : ℚ)) ^ 2 ≤ q ^ 2 * n := (cutoff_spec hq n _).1 le_rfl
  have h2 : (q:ℚ) ^ 2 ≤ r ^ 2 := by nlinarith [hq.le, hr.le]
  have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 hn]

lemma cutoff_le_self {q : ℚ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, cutoff q n ≤ n := by
  filter_upwards [tendsto_sqrt_nat_atTop.eventually_ge_atTop (q : ℝ),
    eventually_ge_atTop 1] with n h1 hn1
  have hb := (cutoff_real_bounds hq n).2
  have h2 : (cutoff q n : ℝ) ≤ Real.sqrt n * Real.sqrt n :=
    le_trans hb (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
  exact_mod_cast h2

/-- The window set of a positive rational pair `(α, β]`. -/
def winSet (α β : ℚ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p => p.Prime ∧ inWin α β n p

lemma winSet_card {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    ∀ᶠ n : ℕ in atTop, (winSet α β n).card =
      Nat.primeCounting (cutoff β n) - Nat.primeCounting (cutoff α n) := by
  filter_upwards [cutoff_le_self hβ] with n hn
  have hmono := cutoff_mono hα hβ hαβ n
  have hset : winSet α β n =
      ((Finset.Icc 1 (cutoff β n)).filter Nat.Prime) \
        ((Finset.Icc 1 (cutoff α n)).filter Nat.Prime) := by
    ext p
    simp only [winSet, inWin, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      have hcb : p ≤ cutoff β n := (cutoff_spec hβ n p).2 hhi
      have hca : ¬ p ≤ cutoff α n := by
        intro hca
        have := (cutoff_spec hα n p).1 hca
        linarith [hlo, this]
      exact ⟨⟨⟨h1, hcb⟩, hp⟩, fun hmem => hca hmem.1.2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
      have hca : ¬ p ≤ cutoff α n := fun hca => hnot ⟨⟨h1, hca⟩, hp⟩
      have hhi : ((p:ℚ)) ^ 2 ≤ β ^ 2 * n := (cutoff_spec hβ n p).1 h2
      have hlo : α ^ 2 * n < ((p:ℚ)) ^ 2 := by
        by_contra hcon
        push Not at hcon
        exact hca ((cutoff_spec hα n p).2 hcon)
      exact ⟨⟨h1, le_trans h2 hn⟩, hp, hlo, hhi⟩
  have hsub : ((Finset.Icc 1 (cutoff α n)).filter Nat.Prime) ⊆
      ((Finset.Icc 1 (cutoff β n)).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hmono⟩, hp.2⟩
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_primes_Icc, card_primes_Icc]

/-- The window endpoints of every band are ordered: `0 < a < b ≤ c < d`. -/
lemma bandQ_order : ∀ i : Fin 20, (bandQ i).1 < (bandQ i).2.1 ∧
    (bandQ i).2.1 ≤ (bandQ i).2.2.1 ∧ (bandQ i).2.2.1 < (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
    exact ⟨by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ]⟩

/-- The band set splits into its two windows. -/
lemma bandSet_eq_union (i : Fin 20) (n : ℕ) :
    bandSet i n = winSet (bandQ i).1 (bandQ i).2.1 n ∪
      winSet (bandQ i).2.2.1 (bandQ i).2.2.2 n := by
  ext p
  simp only [bandSet, winSet, Finset.mem_union, Finset.mem_filter]
  tauto

lemma bandSet_card_split (i : Fin 20) (n : ℕ) :
    (bandSet i n).card = (winSet (bandQ i).1 (bandQ i).2.1 n).card +
      (winSet (bandQ i).2.2.1 (bandQ i).2.2.2 n).card := by
  rw [bandSet_eq_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨-, hc, -⟩ := bandQ_order i
  have h1 := (Finset.mem_filter.1 hp1).2.2
  have h2 := (Finset.mem_filter.1 hp2).2.2
  exact not_inWin_both (windowPos i).2.1.le (windowPos i).2.2.2.le
    (Or.inl hc) h1 h2

/-- Per-band asymptotic count: `|bandSet i n| / Y n → bandW i`. -/
lemma tendsto_bandSet_card (hPNT : PrimeNumberTheorem) (i : Fin 20) :
    Tendsto (fun n : ℕ => ((bandSet i n).card : ℝ) / Y n) atTop
      (𝓝 (bandW i)) := by
  obtain ⟨hab, hbc, hcd⟩ := bandQ_order i
  obtain ⟨ha, hb, hc, hd⟩ := windowPos i
  -- the four cutoff asymptotics
  have hA := tendsto_pi_cutoff_div_Y hPNT ha
  have hB := tendsto_pi_cutoff_div_Y hPNT hb
  have hC := tendsto_pi_cutoff_div_Y hPNT hc
  have hD := tendsto_pi_cutoff_div_Y hPNT hd
  have hsum := (hB.sub hA).add (hD.sub hC)
  have hconst : 2 * ((bandQ i).2.1 : ℝ) - 2 * ((bandQ i).1 : ℝ) +
      (2 * ((bandQ i).2.2.2 : ℝ) - 2 * ((bandQ i).2.2.1 : ℝ)) = bandW i := by
    fin_cases i <;> norm_num [bandQ, bandW]
  rw [hconst] at hsum
  refine Tendsto.congr' ?_ hsum
  filter_upwards [winSet_card ha hb hab.le, winSet_card hc hd hcd.le] with n e1 e2
  have m1 : Nat.primeCounting (cutoff (bandQ i).1 n) ≤
      Nat.primeCounting (cutoff (bandQ i).2.1 n) :=
    Nat.monotone_primeCounting (cutoff_mono ha hb hab.le n)
  have m2 : Nat.primeCounting (cutoff (bandQ i).2.2.1 n) ≤
      Nat.primeCounting (cutoff (bandQ i).2.2.2 n) :=
    Nat.monotone_primeCounting (cutoff_mono hc hd hcd.le n)
  rw [bandSet_card_split i n, e1, e2]
  push_cast [Nat.cast_sub m1, Nat.cast_sub m2]
  ring

/-- `WindowPrimeCount` follows from the prime number theorem. -/
theorem windowPrimeCount_of_PNT (hPNT : PrimeNumberTheorem) :
    WindowPrimeCount := by
  intro δ hδ
  rw [Filter.eventually_all]
  intro i
  have h := tendsto_bandSet_card hPNT i
  have hev := h.eventually (Metric.ball_mem_nhds (bandW i) hδ)
  filter_upwards [hev, tendsto_Y_atTop.eventually_gt_atTop 0] with n hn hY
  rw [Real.dist_eq, abs_lt] at hn
  constructor
  · have h1 : (bandW i - δ) ≤ ((bandSet i n).card : ℝ) / Y n := by linarith
    calc (bandW i - δ) * Y n ≤ ((bandSet i n).card : ℝ) / Y n * Y n :=
          mul_le_mul_of_nonneg_right h1 hY.le
      _ = ((bandSet i n).card : ℝ) := by field_simp
  · have h1 : ((bandSet i n).card : ℝ) / Y n ≤ bandW i + δ := by linarith
    calc ((bandSet i n).card : ℝ)
        = ((bandSet i n).card : ℝ) / Y n * Y n := by field_simp
      _ ≤ (bandW i + δ) * Y n := mul_le_mul_of_nonneg_right h1 hY.le

end Erdos425
