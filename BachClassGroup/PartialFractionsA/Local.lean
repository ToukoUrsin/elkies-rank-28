/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Partial fractions (T3bA), part 1: local structure and the entire function G

For ξ in CriticalLineClass with ZeroSumPositivity ξ we define
Φ(z) = ∑_ρ m(ρ) (1/(z-ρ) - r(ρ)), where r(ρ) = i Im (1/(1-ρ)), show that the series converges at
every point, and that logDeriv ξ - Φ extends to an entire function GG ξ.
-/

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach.PFA

/-- The purely imaginary regulariser r(ρ) = i · Im (1/(1-ρ)). -/
def rr (ρ : ℂ) : ℂ := ((1 / (1 - ρ)).im : ℂ) * I

/-- The general term of the regularised sum over zeros. -/
def term (ξ : ℂ → ℂ) (z ρ : ℂ) : ℂ := (analyticOrderNatAt ξ ρ : ℂ) * (1 / (z - ρ) - rr ρ)

/-- The regularised sum over zeros. -/
def Phi (ξ : ℂ → ℂ) (z : ℂ) : ℂ := ∑' ρ : ℂ, term ξ z ρ

/-- The summable weights m(ρ) Re (1/(1-ρ)). -/
def wt (ξ : ℂ → ℂ) (ρ : ℂ) : ℝ := (analyticOrderNatAt ξ ρ : ℝ) * (1 / (1 - ρ)).re

/-- logDeriv ξ - Φ (junk at the zeros of ξ). -/
def HH (ξ : ℂ → ℂ) (z : ℂ) : ℂ := logDeriv ξ z - Phi ξ z

/-- The entire extension of HH ξ. -/
def GG (ξ : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) (HH ξ)

/-- The series Φ without the term ρ = z₀. -/
def tailTerm (ξ : ℂ → ℂ) (z₀ z ρ : ℂ) : ℂ := if ρ = z₀ then 0 else term ξ z ρ

/-! ### Elementary estimates -/

lemma re_one_div_nonneg {s ρ : ℂ} (hs : 1 / 2 < s.re) (hρ : ρ.re = 1 / 2) :
    0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [Complex.sub_re]
  linarith

lemma re_one_div_one_sub {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    (1 / (1 - ρ)).re = 1 / (2 * ‖1 - ρ‖ ^ 2) := by
  have hre : (1 - ρ).re = 1 / 2 := by simp [hρ]; norm_num
  have h0 : (1 - ρ) ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hn : ‖1 - ρ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
  field_simp

lemma term_bound {ρ z : ℂ} {d R : ℝ} (hρ : ρ.re = 1 / 2) (hd : 0 < d) (hdz : d ≤ ‖z - ρ‖)
    (hR : ‖z - 1‖ ≤ R) :
    ‖1 / (z - ρ) - rr ρ‖ ≤ (2 * R * (1 + R / d) + 1) * (1 / (1 - ρ)).re := by
  have hc : (1 / (1 - ρ)).re = 1 / (2 * ‖1 - ρ‖ ^ 2) := re_one_div_one_sub hρ
  have hure : (1 - ρ).re = 1 / 2 := by simp [hρ]; norm_num
  have hu0 : (1 - ρ) ≠ 0 := by
    intro h
    rw [h] at hure
    norm_num at hure
  have hv0 : z - ρ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdz
    linarith
  have hun : 0 < ‖1 - ρ‖ := norm_pos_iff.2 hu0
  have hvn : 0 < ‖z - ρ‖ := norm_pos_iff.2 hv0
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  have hdecomp : 1 / (z - ρ) - rr ρ =
      ((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ)) + ((1 / (1 - ρ)).re : ℂ) := by
    have h1 : (1 / (1 - ρ) : ℂ) = ((1 / (1 - ρ)).re : ℂ) + rr ρ := by
      simp only [rr]
      exact (Complex.re_add_im (1 / (1 - ρ))).symm
    have h2 : rr ρ = 1 / (1 - ρ) - ((1 / (1 - ρ)).re : ℂ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1.symm
    rw [h2]
    field_simp
    ring
  have huv : ‖(1 - ρ) - (z - ρ)‖ ≤ R := by
    have h : (1 - ρ) - (z - ρ) = -(z - 1) := by ring
    rw [h, norm_neg]
    exact hR
  have hule : ‖1 - ρ‖ ≤ (1 + R / d) * ‖z - ρ‖ := by
    have h1 : ‖1 - ρ‖ ≤ ‖(1 - ρ) - (z - ρ)‖ + ‖z - ρ‖ := by
      have h : (1 - ρ) = ((1 - ρ) - (z - ρ)) + (z - ρ) := by ring
      calc ‖1 - ρ‖ = ‖((1 - ρ) - (z - ρ)) + (z - ρ)‖ := by rw [← h]
        _ ≤ _ := norm_add_le _ _
    have h2 : R ≤ R / d * ‖z - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hdz hR0
    linarith
  have hM : 0 ≤ 1 + R / d := by positivity
  rw [hdecomp]
  calc ‖((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ)) + ((1 / (1 - ρ)).re : ℂ)‖
      ≤ ‖((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ))‖ + ‖((1 / (1 - ρ)).re : ℂ)‖ := norm_add_le _ _
    _ = ‖(1 - ρ) - (z - ρ)‖ / (‖z - ρ‖ * ‖1 - ρ‖) + 1 / (2 * ‖1 - ρ‖ ^ 2) := by
        rw [norm_div, norm_mul, Complex.norm_real, hc, Real.norm_of_nonneg (by positivity)]
    _ ≤ R * (1 + R / d) / ‖1 - ρ‖ ^ 2 + 1 / (2 * ‖1 - ρ‖ ^ 2) := by
        gcongr ?_ + _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : ‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖ ≤ R * ((1 + R / d) * ‖z - ρ‖) :=
          mul_le_mul huv hule (norm_nonneg _) hR0
        calc ‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖ ^ 2
            = (‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖) * ‖1 - ρ‖ := by ring
          _ ≤ (R * ((1 + R / d) * ‖z - ρ‖)) * ‖1 - ρ‖ :=
              mul_le_mul_of_nonneg_right h3 hun.le
          _ = R * (1 + R / d) * (‖z - ρ‖ * ‖1 - ρ‖) := by ring
    _ = (2 * R * (1 + R / d) + 1) * (1 / (1 - ρ)).re := by
        rw [hc]
        field_simp

/-! ### Zeros of ξ -/

section Zeros

variable {ξ : ℂ → ℂ}

lemma analyticAt (hξ : CriticalLineClass ξ) (z : ℂ) : AnalyticAt ℂ ξ z :=
  hξ.differentiable.analyticAt z

lemma order_ne_top (hξ : CriticalLineClass ξ) (z₀ : ℂ) : analyticOrderAt ξ z₀ ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  by_cases hz : z₀.re = 1 / 2
  · have hmem : z₀ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    refine hξ.ne_zero _ ?_ (hball _ hmem)
    rw [Complex.add_re, Complex.ofReal_re, hz]
    intro h'
    linarith
  · exact hξ.ne_zero _ hz (hball _ (Metric.mem_ball_self hε))

lemma eq_zero_of_order_ne_zero {ρ : ℂ} (h : analyticOrderNatAt ξ ρ ≠ 0) : ξ ρ = 0 := by
  by_contra h0
  apply h
  have h1 : analyticOrderAt ξ ρ = 0 := analyticOrderAt_eq_zero.2 (Or.inr h0)
  simp [analyticOrderNatAt, h1]

lemma re_of_order_ne_zero (hξ : CriticalLineClass ξ) {ρ : ℂ}
    (h : analyticOrderNatAt ξ ρ ≠ 0) : ρ.re = 1 / 2 := by
  by_contra h1
  exact hξ.ne_zero ρ h1 (eq_zero_of_order_ne_zero h)

lemma local_factor (hξ : CriticalLineClass ξ) (z₀ : ℂ) : ∃ ε : ℝ, 0 < ε ∧ ∃ q : ℂ → ℂ,
    DifferentiableOn ℂ q (Metric.ball z₀ ε) ∧ (∀ z ∈ Metric.ball z₀ ε, q z ≠ 0) ∧
    ∀ z ∈ Metric.ball z₀ ε, ξ z = (z - z₀) ^ analyticOrderNatAt ξ z₀ * q z := by
  obtain ⟨q, hq, hq0, hfq⟩ :=
    ((analyticAt hξ z₀).analyticOrderAt_ne_top).1 (order_ne_top hξ z₀)
  have h1 : ∀ᶠ z in 𝓝 z₀, q z ≠ 0 := hq.continuousAt.eventually_ne hq0
  have h2 := hq.eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfq.and (h1.and h2))
  refine ⟨ε, hε, q, fun z hz => (hball z hz).2.2.differentiableAt.differentiableWithinAt,
    fun z hz => (hball z hz).2.1, fun z hz => ?_⟩
  simpa [smul_eq_mul] using (hball z hz).1

lemma logDeriv_local {z₀ : ℂ} {ε : ℝ} {q : ℂ → ℂ} {m : ℕ} {f : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball z₀ ε))
    (hq0 : ∀ z ∈ Metric.ball z₀ ε, q z ≠ 0)
    (hf : ∀ z ∈ Metric.ball z₀ ε, f z = (z - z₀) ^ m * q z)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ ε) (hfz : f z ≠ 0) :
    logDeriv f z = m / (z - z₀) + logDeriv q z := by
  have hev : f =ᶠ[𝓝 z] ((fun w => (w - z₀) ^ m) * q) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    simpa using hf w hw
  have hpz : (z - z₀) ^ m ≠ 0 := by
    intro h
    apply hfz
    rw [hf z hz, h, zero_mul]
  have hqd : DifferentiableAt ℂ q z := (hq z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - z₀) z := by fun_prop
  have hpd : DifferentiableAt ℂ (fun w : ℂ => (w - z₀) ^ m) z := by fun_prop
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_mul (f := fun w : ℂ => (w - z₀) ^ m) z hpz (hq0 z hz) hpd hqd,
    logDeriv_fun_pow hsub m]
  congr 1
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', mul_one_div]

end Zeros

/-! ### The tail of the series and the local structure -/

section Local

variable {ξ : ℂ → ℂ}

lemma wt_nonneg (hξ : CriticalLineClass ξ) (ρ : ℂ) : 0 ≤ wt ξ ρ := by
  unfold wt
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _)
      (re_one_div_nonneg (by rw [Complex.one_re]; norm_num) (re_of_order_ne_zero hξ h))

lemma wt_summable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) : Summable (wt ξ) :=
  summable_of_sum_le (fun ρ => wt_nonneg hξ ρ)
    (fun F => hpos F 1 (by rw [Complex.one_re]; norm_num))

lemma tail (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ ρ, analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ → ε ≤ ‖ρ - z₀‖) :
    DifferentiableOn ℂ (fun z => ∑' ρ, tailTerm ξ z₀ z ρ) (Metric.ball z₀ (ε / 2)) ∧
    ∀ z ∈ Metric.ball z₀ (ε / 2),
      HasSum (term ξ z) (term ξ z z₀ + ∑' ρ, tailTerm ξ z₀ z ρ) := by
  set R : ℝ := ‖z₀ - 1‖ + ε / 2 with hRdef
  set K : ℝ := 2 * R * (1 + R / (ε / 2)) + 1 with hKdef
  have hR0 : 0 ≤ R := by positivity
  have hK : 0 ≤ K := by positivity
  have hsum : Summable (fun ρ => K * wt ξ ρ) := (wt_summable hξ hpos).mul_left K
  have hdist : ∀ ρ z, z ∈ Metric.ball z₀ (ε / 2) → analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ →
      ε / 2 ≤ ‖z - ρ‖ := by
    intro ρ z hz' h2 h1
    have h3 := hfar ρ h2 h1
    have h4 : ‖z - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hz'
    have h5 : ‖ρ - z₀‖ ≤ ‖z - z₀‖ + ‖z - ρ‖ := by
      have h : ρ - z₀ = (z - z₀) - (z - ρ) := by ring
      rw [h]
      exact norm_sub_le _ _
    linarith
  have hbound : ∀ ρ z, z ∈ Metric.ball z₀ (ε / 2) → ‖tailTerm ξ z₀ z ρ‖ ≤ K * wt ξ ρ := by
    intro ρ z hz'
    unfold tailTerm
    split_ifs with h1
    · simpa using mul_nonneg hK (wt_nonneg hξ ρ)
    · by_cases h2 : analyticOrderNatAt ξ ρ = 0
      · simp [term, wt, h2]
      · have hρ := re_of_order_ne_zero hξ h2
        have hd := hdist ρ z hz' h2 h1
        have hR : ‖z - 1‖ ≤ R := by
          have h4 : ‖z - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hz'
          have h : z - 1 = (z - z₀) + (z₀ - 1) := by ring
          calc ‖z - 1‖ = ‖(z - z₀) + (z₀ - 1)‖ := by rw [← h]
            _ ≤ ‖z - z₀‖ + ‖z₀ - 1‖ := norm_add_le _ _
            _ ≤ R := by rw [hRdef]; linarith
        have hb := term_bound hρ (by positivity : (0 : ℝ) < ε / 2) hd hR
        calc ‖term ξ z ρ‖ = (analyticOrderNatAt ξ ρ : ℝ) * ‖1 / (z - ρ) - rr ρ‖ := by
              rw [term, norm_mul, Complex.norm_natCast]
          _ ≤ (analyticOrderNatAt ξ ρ : ℝ) * (K * (1 / (1 - ρ)).re) :=
              mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
          _ = K * wt ξ ρ := by simp only [wt]; ring
  have hdiff : ∀ ρ, DifferentiableOn ℂ (fun z => tailTerm ξ z₀ z ρ) (Metric.ball z₀ (ε / 2)) := by
    intro ρ
    unfold tailTerm
    split_ifs with h1
    · exact differentiableOn_const _
    · by_cases h2 : analyticOrderNatAt ξ ρ = 0
      · simp only [term, h2, Nat.cast_zero, zero_mul]
        exact differentiableOn_const _
      · intro z hz'
        have hd := hdist ρ z hz' h2 h1
        have hne : z - ρ ≠ 0 := by
          intro h
          rw [h, norm_zero] at hd
          linarith
        unfold term
        exact (((DifferentiableAt.div (differentiableAt_const 1)
          (differentiableAt_id.sub_const ρ) hne).sub_const _).const_mul _).differentiableWithinAt
  refine ⟨differentiableOn_tsum_of_summable_norm hsum hdiff Metric.isOpen_ball hbound,
    fun z hz' => ?_⟩
  have hs : Summable (fun ρ => tailTerm ξ z₀ z ρ) :=
    Summable.of_norm_bounded hsum (fun ρ => hbound ρ z hz')
  have h1 := (hasSum_ite_eq z₀ (term ξ z z₀)).add hs.hasSum
  convert h1 using 1
  ext ρ
  unfold tailTerm
  split_ifs with h <;> simp [h]

lemma local_main (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z₀ : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball z₀ δ) ∧
      (∀ z ∈ Metric.ball z₀ δ, z ≠ z₀ → ξ z ≠ 0) ∧
      (∀ z ∈ Metric.ball z₀ δ, Summable (term ξ z)) ∧
      (∀ z ∈ Metric.ball z₀ δ, ξ z ≠ 0 → HH ξ z = g z) := by
  obtain ⟨ε, hε, q, hq, hq0, hfac⟩ := local_factor hξ z₀
  have hnz : ∀ z ∈ Metric.ball z₀ ε, z ≠ z₀ → ξ z ≠ 0 := by
    intro z hz hne
    rw [hfac z hz]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) (hq0 z hz)
  have hfar : ∀ ρ, analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ → ε ≤ ‖ρ - z₀‖ := by
    intro ρ hm hne
    by_contra hlt
    have hlt' : ‖ρ - z₀‖ < ε := not_le.1 hlt
    exact hnz ρ (by simpa [dist_eq_norm] using hlt') hne (eq_zero_of_order_ne_zero hm)
  obtain ⟨hT, hsumT⟩ := tail hξ hpos hε hfar
  have hsub : Metric.ball z₀ (ε / 2) ⊆ Metric.ball z₀ ε :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨ε / 2, by positivity,
    fun z => logDeriv q z + analyticOrderNatAt ξ z₀ * rr z₀ - ∑' ρ, tailTerm ξ z₀ z ρ,
    ?_, fun z hz => hnz z (hsub hz), fun z hz => (hsumT z hz).summable, ?_⟩
  · refine DifferentiableOn.sub (DifferentiableOn.add ?_ (differentiableOn_const _)) hT
    have hq' : DifferentiableOn ℂ q (Metric.ball z₀ (ε / 2)) := hq.mono hsub
    have hdq : DifferentiableOn ℂ (deriv q) (Metric.ball z₀ (ε / 2)) :=
      hq'.deriv Metric.isOpen_ball
    exact hdq.div hq' (fun z hz => hq0 z (hsub hz))
  · intro z hz hξz
    have h1 := logDeriv_local hq hq0 hfac (hsub hz) hξz
    have h2 : Phi ξ z = term ξ z z₀ + ∑' ρ, tailTerm ξ z₀ z ρ := (hsumT z hz).tsum_eq
    simp only [HH, h1, h2, term]
    ring

lemma GG_eq_local {z₀ : ℂ} {δ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ δ))
    (hnz : ∀ z ∈ Metric.ball z₀ δ, z ≠ z₀ → ξ z ≠ 0)
    (hH : ∀ z ∈ Metric.ball z₀ δ, ξ z ≠ 0 → HH ξ z = g z)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ δ) : GG ξ z = g z := by
  have hev : ∀ᶠ w in 𝓝[≠] z, HH ξ w = g w := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z₀ δ :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ≠ z₀ := by
      by_cases h : z = z₀
      · subst h
        exact eventually_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [h1, h2] with w hw1 hw2 using hH w hw1 (hnz w hw1 hw2)
  have hcont : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    ((hg z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (hcont.congr' (hev.mono fun w hw => hw.symm)).limUnder_eq

lemma GG_differentiable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) :
    Differentiable ℂ (GG ξ) := by
  intro z₀
  obtain ⟨δ, hδ, g, hg, hnz, -, hH⟩ := local_main hξ hpos z₀
  have hball := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := z₀) hδ)
  have h : GG ξ =ᶠ[𝓝 z₀] g := by
    filter_upwards [hball] with z hz using GG_eq_local hg hnz hH hz
  exact ((hg z₀ (Metric.mem_ball_self hδ)).differentiableAt hball).congr_of_eventuallyEq h

lemma GG_eq (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ} (hz : ξ z ≠ 0) :
    GG ξ z = HH ξ z := by
  obtain ⟨δ, hδ, g, hg, hnz, -, hH⟩ := local_main hξ hpos z
  rw [GG_eq_local hg hnz hH (Metric.mem_ball_self hδ), hH z (Metric.mem_ball_self hδ) hz]

lemma term_summable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z : ℂ) :
    Summable (term ξ z) := by
  obtain ⟨δ, hδ, g, -, -, hs, -⟩ := local_main hξ hpos z
  exact hs z (Metric.mem_ball_self hδ)

end Local

end Bach.PFA
