/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Laplace transforms on `(0, ∞)` and a Lerch-type uniqueness lemma

Helper file for `BachClassGroup/ExplicitFormulaB.lean`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped FourierTransform ENNReal

namespace Bach.EFB

/-- `f` has (absolutely convergent) Laplace transform `L` at `s`:
`∫₀^∞ f(u) e^{-su} du = L`. -/
def HasLap (f : ℝ → ℂ) (s : ℂ) (L : ℂ) : Prop :=
  IntegrableOn (fun u : ℝ => f u * cexp (-(s * u))) (Ioi 0) ∧
    ∫ u in Ioi 0, f u * cexp (-(s * u)) = L

namespace HasLap

variable {f g : ℝ → ℂ} {s L M : ℂ}

lemma add (hf : HasLap f s L) (hg : HasLap g s M) :
    HasLap (fun u => f u + g u) s (L + M) := by
  have h1 : IntegrableOn (fun u : ℝ => f u * cexp (-(s * u)) + g u * cexp (-(s * u))) (Ioi 0) :=
    hf.1.add hg.1
  have h2 : ∫ u in Ioi 0, (f u * cexp (-(s * u)) + g u * cexp (-(s * u))) = L + M := by
    rw [integral_add hf.1 hg.1, hf.2, hg.2]
  exact ⟨by simpa only [add_mul] using h1, by simpa only [add_mul] using h2⟩

lemma sub (hf : HasLap f s L) (hg : HasLap g s M) :
    HasLap (fun u => f u - g u) s (L - M) := by
  have h1 : IntegrableOn (fun u : ℝ => f u * cexp (-(s * u)) - g u * cexp (-(s * u))) (Ioi 0) :=
    hf.1.sub hg.1
  have h2 : ∫ u in Ioi 0, (f u * cexp (-(s * u)) - g u * cexp (-(s * u))) = L - M := by
    rw [integral_sub hf.1 hg.1, hf.2, hg.2]
  exact ⟨by simpa only [sub_mul] using h1, by simpa only [sub_mul] using h2⟩

lemma const_mul (hf : HasLap f s L) (k : ℂ) : HasLap (fun u => k * f u) s (k * L) := by
  have h1 : IntegrableOn (fun u : ℝ => k * (f u * cexp (-(s * u)))) (Ioi 0) := hf.1.const_mul k
  have h2 : ∫ u in Ioi 0, k * (f u * cexp (-(s * u))) = k * L := by
    rw [integral_const_mul, hf.2]
  exact ⟨by simpa only [mul_assoc] using h1, by simpa only [mul_assoc] using h2⟩

lemma congr (hf : HasLap f s L) (h : ∀ u, 0 < u → g u = f u) : HasLap g s L := by
  have hEq : EqOn (fun u : ℝ => g u * cexp (-(s * u))) (fun u : ℝ => f u * cexp (-(s * u)))
      (Ioi 0) := fun u hu => by simp only [h u hu]
  exact ⟨hf.1.congr_fun hEq.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hEq).trans hf.2⟩

lemma congr_val (hf : HasLap f s L) (h : L = M) : HasLap f s M := h ▸ hf

end HasLap

/-! ### Basic transforms -/

lemma hasLap_exp {w s : ℂ} (h : w.re < s.re) :
    HasLap (fun u : ℝ => cexp (w * u)) s (1 / (s - w)) := by
  have hre : (w - s).re < 0 := by rw [sub_re]; linarith
  have hEq : (fun u : ℝ => cexp (w * u) * cexp (-(s * u))) = fun u : ℝ => cexp ((w - s) * u) := by
    funext u; rw [← Complex.exp_add]; congr 1; ring
  have hne : w - s ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  have hne' : s - w ≠ 0 := fun h0 => hne (by linear_combination -h0)
  have hI : IntegrableOn (fun u : ℝ => cexp (w * u) * cexp (-(s * u))) (Ioi 0) := by
    rw [hEq]; exact integrableOn_exp_mul_complex_Ioi hre 0
  have hV : ∫ u in Ioi (0:ℝ), cexp (w * u) * cexp (-(s * u)) = 1 / (s - w) := by
    rw [hEq, integral_exp_mul_complex_Ioi hre 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_eq_div_iff hne hne']; ring
  exact ⟨hI, hV⟩

lemma integrableOn_mul_exp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) (Ioi 0) := by
  have hreal : IntegrableOn (fun u : ℝ => u * Real.exp (-(z.re * u))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := z.re)
      (by norm_num) one_pos hz
    simpa [Real.rpow_one] using this
  refine Integrable.mono' hreal (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu)]
  simp

lemma tendsto_exp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun u : ℝ => cexp (-(z * u))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz
  refine h.congr fun u => ?_
  simp [Complex.norm_exp]

lemma tendsto_mul_exp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu.le]
  simp

lemma integral_mul_exp {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0:ℝ), (u : ℂ) * cexp (-(z * u)) = 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      ((x : ℂ) * cexp (-(z * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ => cexp (-(z * u))) (cexp (-(z * x)) * (-(z * 1))) x :=
      ((h1.const_mul z).neg).cexp
    have h3 := ((h1.mul h2).const_mul (-(1 / z))).sub (h2.const_mul (1 / z ^ 2))
    convert h3 using 1
    field_simp
    ring
  have hcont : ContinuousWithinAt
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      (Ici 0) 0 := by
    have : Continuous
        (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u))) := by
      fun_prop
    exact this.continuousWithinAt
  have htend : Tendsto
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      atTop (𝓝 0) := by
    have := ((tendsto_mul_exp_neg_mul hz).const_mul (-(1 / z))).sub
      ((tendsto_exp_neg_mul hz).const_mul (1 / z ^ 2))
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrableOn_mul_exp hz) htend]
  simp

lemma hasLap_mul_exp {a : ℝ} {s : ℂ} (h : -a < s.re) :
    HasLap (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u))) s (1 / (s + a) ^ 2) := by
  have hz : 0 < (s + a).re := by rw [add_re, ofReal_re]; linarith
  have hEq : (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u))) =
      fun u : ℝ => (u : ℂ) * cexp (-((s + a) * u)) := by
    funext u; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hI : IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)))
      (Ioi 0) := by
    rw [hEq]; exact integrableOn_mul_exp hz
  have hV : ∫ u in Ioi (0:ℝ), (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)) =
      1 / (s + a) ^ 2 := by
    rw [hEq, integral_mul_exp hz]
  exact ⟨hI, hV⟩

/-- `v ↦ max(v,0) e^{-zv}` on all of `ℝ`. -/
def Pfun (z : ℂ) (v : ℝ) : ℂ := ((max v 0 : ℝ) : ℂ) * cexp (-(z * v))

lemma Pfun_eq_indicator (z : ℂ) :
    Pfun z = (Ioi (0:ℝ)).indicator (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) := by
  funext v
  by_cases hv : 0 < v
  · rw [indicator_of_mem (mem_Ioi.mpr hv), Pfun, max_eq_left hv.le]
  · rw [indicator_of_notMem (by simpa using hv), Pfun, max_eq_right (not_lt.mp hv)]; simp

lemma Pfun_of_nonpos (z : ℂ) {v : ℝ} (hv : v ≤ 0) : Pfun z v = 0 := by
  simp [Pfun, max_eq_right hv]

lemma integrable_Pfun {z : ℂ} (hz : 0 < z.re) : Integrable (Pfun z) := by
  rw [Pfun_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_mul_exp hz)

lemma integral_Pfun {z : ℂ} (hz : 0 < z.re) : ∫ v, Pfun z v = 1 / z ^ 2 := by
  rw [Pfun_eq_indicator, integral_indicator measurableSet_Ioi, integral_mul_exp hz]

/-! ### Integrability of a series -/

lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Countable ι] {F : ι → α → ℂ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ)
    (hmeas : AEStronglyMeasurable (fun a => ∑' i, F i a) μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨hmeas, ?_⟩
  have h1 : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hF_int i).norm (ae_of_all _ fun a => norm_nonneg _)]
    simp only [ofReal_norm]
  calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
        lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ := lintegral_tsum fun i => (hF_int i).1.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by simp_rw [h1]
    _ < ∞ := hF_sum.tsum_ofReal_lt_top

/-! ### Lerch's uniqueness lemma -/

/-- **Lerch's lemma** (via Fourier inversion): a function continuous on `(0, ∞)` whose
(absolutely convergent) Laplace transform vanishes on a vertical line vanishes on `(0, ∞)`. -/
theorem lerch {f : ℝ → ℂ} {σ : ℝ} (hc : ContinuousOn f (Ioi 0))
    (h : ∀ t : ℝ, HasLap f ((σ : ℂ) + t * I) 0) : ∀ u : ℝ, 0 < u → f u = 0 := by
  intro u hu
  set g : ℝ → ℂ := (Ioi (0:ℝ)).indicator (fun v : ℝ => f v * cexp (-((σ : ℂ) * v))) with hg
  have hg_int : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    simpa using (h 0).1
  have hFg : 𝓕 g = 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hpt : ∀ v : ℝ, cexp (↑(-2 * Real.pi * v * w) * I) • g v =
        (Ioi (0:ℝ)).indicator
          (fun v : ℝ => f v * cexp (-(((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) * v))) v := by
      intro v
      by_cases hv : v ∈ Ioi (0:ℝ)
      · rw [hg, indicator_of_mem hv, indicator_of_mem hv, smul_eq_mul, mul_left_comm,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [hg, indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Ioi, (h (2 * Real.pi * w)).2]
    rfl
  have hcont : ContinuousAt g u := by
    have h1 : ContinuousAt (fun v : ℝ => f v * cexp (-((σ : ℂ) * v))) u :=
      (hc.continuousAt (Ioi_mem_nhds hu)).mul (by fun_prop)
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [hg, indicator_of_mem hv]
  have hinv := hg_int.fourierInv_fourier_eq (by rw [hFg]; exact integrable_zero _ _ _) hcont
  rw [hFg, Real.fourierInv_eq] at hinv
  have hgu : g u = 0 := by simpa using hinv.symm
  rw [hg, indicator_of_mem (mem_Ioi.mpr hu)] at hgu
  exact (mul_eq_zero.mp hgu).resolve_right (Complex.exp_ne_zero _)

end Bach.EFB
