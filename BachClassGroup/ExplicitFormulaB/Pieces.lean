/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.ExplicitFormulaB.Lerch

/-!
# Laplace transforms of the pieces of the explicit formula

Helper file for `BachClassGroup/ExplicitFormulaB.lean`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Bach.EFB

/-! ### The kernels -/

lemma continuous_kern (a : ℝ) (w : ℂ) : Continuous (kern a w) := by
  show Continuous (fun u : ℝ =>
    (cexp (w * u) - cexp (-(a * u)) * (1 + (w + a) * u)) / (w + a) ^ 2)
  fun_prop

lemma continuous_kernReg (a : ℝ) (ρ : ℂ) : Continuous (kernReg a ρ) := by
  show Continuous (fun u : ℝ => kern a ρ u - u * cexp (-(a * u)) / (1 + a - ρ))
  have := continuous_kern a ρ
  fun_prop

lemma hasLap_kern {a : ℝ} {w s : ℂ} (hwa : w + a ≠ 0) (hw : w.re < s.re) (ha : -a < s.re) :
    HasLap (kern a w) s (1 / ((s - w) * (s + a) ^ 2)) := by
  have h1 := hasLap_exp hw
  have h2 : HasLap (fun u : ℝ => cexp (-((a : ℂ) * u))) s (1 / (s + a)) := by
    have := hasLap_exp (w := -(a : ℂ)) (s := s) (by simpa using ha)
    simpa [neg_mul, sub_neg_eq_add] using this
  have h3 := hasLap_mul_exp (a := a) (s := s) ha
  have h := ((h1.const_mul (1 / (w + a) ^ 2)).sub (h2.const_mul (1 / (w + a) ^ 2))).sub
    (h3.const_mul (1 / (w + a)))
  have hsw : s - w ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hsa : s + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  refine (h.congr fun u _ => ?_).congr_val ?_
  · simp only [kern]
    field_simp
    ring
  · field_simp
    ring

lemma hasLap_kernReg {a : ℝ} {ρ s : ℂ} (hρa : ρ + a ≠ 0) (hρ : ρ.re < s.re) (ha : -a < s.re) :
    HasLap (kernReg a ρ) s ((1 / (s - ρ) - 1 / (1 + a - ρ)) / (s + a) ^ 2) := by
  have h := (hasLap_kern hρa hρ ha).sub
    ((hasLap_mul_exp (a := a) (s := s) ha).const_mul (1 / (1 + a - ρ)))
  refine (h.congr fun u _ => ?_).congr_val ?_
  · simp only [kernReg]
    ring
  · rw [← div_div]
    ring

/-- The bound function for `kernReg` on the critical line. -/
def Bfun (a u : ℝ) : ℝ :=
  Real.exp (u / 2) + Real.exp (-(a * u)) + (2 * a + 1) * (u * Real.exp (-(a * u)))

lemma Bfun_le {a : ℝ} (ha : 0 < a) {u U : ℝ} (hu : 0 ≤ u) (hU : u ≤ U) :
    Bfun a u ≤ Real.exp (U / 2) + 1 + (2 * a + 1) * U := by
  have h1 : Real.exp (u / 2) ≤ Real.exp (U / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(a * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hu))
  have h3 : u * Real.exp (-(a * u)) ≤ U * 1 :=
    mul_le_mul hU h2 (Real.exp_pos _).le (hu.trans hU)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * a + 1)
  unfold Bfun
  linarith

lemma norm_kernReg_le {a : ℝ} (ha : 0 < a) {ρ : ℂ} (hρ : ρ.re = 1 / 2) {u : ℝ} (hu : 0 ≤ u) :
    ‖kernReg a ρ u‖ ≤ Bfun a u / ‖ρ + a‖ ^ 2 := by
  have hw : ρ + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp [hρ] at this
    linarith
  have hconj : (1 + a - ρ : ℂ) = (starRingEnd ℂ) (ρ + a) := by
    apply Complex.ext
    · simp only [sub_re, add_re, one_re, ofReal_re, conj_re, hρ]
      ring
    · simp
  have hw' : (1 + a - ρ : ℂ) ≠ 0 := by
    rw [hconj]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hw
  have hnorm' : ‖(1 + a - ρ : ℂ)‖ = ‖ρ + a‖ := by rw [hconj, Complex.norm_conj]
  have hEq : kernReg a ρ u = (cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2 -
      (2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ)) := by
    simp only [kernReg, kern]
    field_simp
    ring
  have hre1 : (ρ * (u : ℂ)).re = u / 2 := by
    rw [Complex.mul_re, hρ, ofReal_re, ofReal_im]
    ring
  have hE1 : ‖cexp (ρ * u)‖ = Real.exp (u / 2) := by rw [Complex.norm_exp, hre1]
  have hE2 : ‖cexp (-((a : ℂ) * u))‖ = Real.exp (-(a * u)) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hN1 : ‖(cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2‖ ≤
      (Real.exp (u / 2) + Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := by
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [hE1, hE2])) (by positivity)
  have hN2 : ‖(2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ))‖ =
      (2 * a + 1) * (u * Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := by
    have h2a : ‖(2 * (a : ℂ) + 1)‖ = 2 * a + 1 := by
      rw [show (2 * (a : ℂ) + 1) = ((2 * a + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_div, norm_mul, norm_mul, norm_mul, hnorm', hE2, h2a, Complex.norm_real,
      Real.norm_of_nonneg hu, pow_two]
  calc ‖kernReg a ρ u‖
      ≤ ‖(cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2‖ +
        ‖(2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ))‖ := by
        rw [hEq]
        exact norm_sub_le _ _
    _ ≤ (Real.exp (u / 2) + Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 +
        (2 * a + 1) * (u * Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := add_le_add hN1 hN2.le
    _ = Bfun a u / ‖ρ + a‖ ^ 2 := by
        simp only [Bfun]
        ring

lemma integrableOn_mul_exp_real {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(x * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := x)
    (by norm_num) one_pos hx
  simpa [Real.rpow_one] using this

lemma integrableOn_Bfun {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : 1 / 2 < σ) :
    IntegrableOn (fun u : ℝ => Bfun a u * Real.exp (-(σ * u))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp ((1 / 2 - σ) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun u : ℝ => Real.exp ((-(a + σ)) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h3 : IntegrableOn (fun u : ℝ => u * Real.exp (-((a + σ) * u))) (Ioi 0) :=
    integrableOn_mul_exp_real (by linarith)
  have h : IntegrableOn (fun u : ℝ => Real.exp ((1 / 2 - σ) * u) + Real.exp ((-(a + σ)) * u) +
      (2 * a + 1) * (u * Real.exp (-((a + σ) * u)))) (Ioi 0) :=
    (h1.add h2).add (h3.const_mul _)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  have e1 : Real.exp ((1 / 2 - σ) * u) = Real.exp (u / 2) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((-(a + σ)) * u) = Real.exp (-(a * u)) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((a + σ) * u)) = Real.exp (-(a * u)) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Bfun]
  rw [e1, e2, e3]
  ring

/-! ### The sum over zeros -/

/-- The sum over zeros `∑ m(ρ) kernReg a ρ u`. -/
def Zfun (a : ℝ) (m : ℂ → ℕ) (u : ℝ) : ℂ := ∑' ρ : ℂ, (m ρ : ℂ) * kernReg a ρ u

section Zeros

variable {a : ℝ} {m : ℂ → ℕ}

lemma norm_term_le (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2) (ρ : ℂ) {u : ℝ}
    (hu : 0 ≤ u) : ‖(m ρ : ℂ) * kernReg a ρ u‖ ≤ (m ρ : ℝ) / ‖ρ + a‖ ^ 2 * Bfun a u := by
  by_cases h0 : m ρ = 0
  · simp [h0]
  · rw [norm_mul, Complex.norm_natCast]
    calc (m ρ : ℝ) * ‖kernReg a ρ u‖ ≤ (m ρ : ℝ) * (Bfun a u / ‖ρ + a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_kernReg_le ha (hm ρ h0) hu) (Nat.cast_nonneg _)
      _ = (m ρ : ℝ) / ‖ρ + a‖ ^ 2 * Bfun a u := by ring

lemma summable_kernReg (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun ρ : ℂ => (m ρ : ℂ) * kernReg a ρ u) :=
  Summable.of_norm_bounded (hsum.mul_right _) fun ρ => norm_term_le ha hm ρ hu

lemma continuousOn_Zfun (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) :
    ContinuousOn (Zfun a m) (Ioi 0) := by
  intro u hu
  have hu0 : (0:ℝ) < u := hu
  have hU : ContinuousOn (fun v : ℝ => ∑' ρ : ℂ, (m ρ : ℂ) * kernReg a ρ v)
      (Icc 0 (u + 1)) := by
    refine continuousOn_tsum
      (u := fun ρ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2 *
        (Real.exp ((u + 1) / 2) + 1 + (2 * a + 1) * (u + 1)))
      (fun ρ => (continuous_const.mul (continuous_kernReg a ρ)).continuousOn)
      (hsum.mul_right _) fun ρ v hv => ?_
    exact (norm_term_le ha hm ρ hv.1).trans
      (mul_le_mul_of_nonneg_left (Bfun_le ha hv.1 hv.2) (by positivity))
  exact (hU.continuousAt (Icc_mem_nhds hu0 (by linarith))).continuousWithinAt

lemma hasLap_Zfun (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) {S : ℂ → ℂ} {s : ℂ}
    (hs : 1 < s.re)
    (hS : HasSum (fun ρ : ℂ => (m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ)))
      (S s - S (1 + a))) :
    HasLap (Zfun a m) s ((S s - S (1 + a)) / (s + a) ^ 2) := by
  have hne : ∀ ρ : ℂ, m ρ ≠ 0 → ρ + a ≠ 0 := fun ρ hρ h0 => by
    have := congrArg Complex.re h0
    simp [hm ρ hρ] at this
    linarith
  set T : Set ℂ := {ρ | m ρ ≠ 0} with hT
  have hcount : T.Countable := by
    refine hsum.countable_support.mono fun ρ hρ => ?_
    exact Function.mem_support.mpr (div_ne_zero (Nat.cast_ne_zero.mpr hρ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne ρ hρ))))
  have : Countable T := hcount.to_subtype
  let F : T → ℝ → ℂ := fun ρ u => (m ρ : ℂ) * kernReg a ρ u * cexp (-(s * u))
  have hlap : ∀ ρ : T, HasLap (fun u => (m ρ : ℂ) * kernReg a ρ u) s
      ((m ρ : ℂ) * ((1 / (s - ρ) - 1 / (1 + a - ρ)) / (s + a) ^ 2)) := fun ρ => by
    have hρ := hm ρ ρ.2
    exact (hasLap_kernReg (hne ρ ρ.2) (by rw [hρ]; linarith) (by linarith)).const_mul _
  have hF_int : ∀ ρ : T, Integrable (F ρ) (volume.restrict (Ioi 0)) := fun ρ => (hlap ρ).1
  set J : ℝ := ∫ u in Ioi (0:ℝ), Bfun a u * Real.exp (-(s.re * u)) with hJ
  have hBint := integrableOn_Bfun ha (σ := s.re) (by linarith)
  have hF_norm : ∀ ρ : T, ∫ u in Ioi (0:ℝ), ‖F ρ u‖ ≤ (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * J :=
    fun ρ => by
    rw [hJ, ← integral_const_mul]
    refine setIntegral_mono_on (hF_int ρ).norm (hBint.const_mul _) measurableSet_Ioi
      fun u hu => ?_
    have hu0 : (0:ℝ) ≤ u := le_of_lt hu
    have h1 := norm_term_le ha hm ρ hu0
    have h2 : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
    simp only [F]
    rw [norm_mul, Complex.norm_exp, h2]
    calc ‖(m ρ : ℂ) * kernReg a ρ u‖ * Real.exp (-(s.re * u))
        ≤ (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * Bfun a u * Real.exp (-(s.re * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * (Bfun a u * Real.exp (-(s.re * u))) := by ring
  have hF_sum : Summable fun ρ : T => ∫ u in Ioi (0:ℝ), ‖F ρ u‖ :=
    Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun u => norm_nonneg _) hF_norm
      ((hsum.comp_injective Subtype.val_injective).mul_right J)
  have hsumI := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hsupp : Function.support (fun ρ : ℂ => (m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) ⊆ T := by
    intro ρ hρ
    by_contra h0
    exact hρ (by simp [(not_not.mp h0 : m ρ = 0)])
  have hS' : HasSum (fun ρ : T => ∫ u in Ioi (0:ℝ), F ρ u) ((S s - S (1 + a)) / (s + a) ^ 2) := by
    have h1 := ((hasSum_subtype_iff_of_support_subset hsupp).mpr hS).div_const ((s + a) ^ 2)
    have hval : (fun ρ : T => ∫ u in Ioi (0:ℝ), F ρ u) = fun ρ : T =>
        ((m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) / (s + a) ^ 2 := by
      funext ρ
      rw [show (∫ u in Ioi (0:ℝ), F ρ u) = _ from (hlap ρ).2]
      ring
    rw [hval]
    exact h1
  have hint_eq : ∫ u in Ioi (0:ℝ), ∑' ρ : T, F ρ u = (S s - S (1 + a)) / (s + a) ^ 2 :=
    hsumI.unique hS'
  have hpt : ∀ u : ℝ, ∑' ρ : T, F ρ u = Zfun a m u * cexp (-(s * u)) := fun u => by
    simp only [F]
    rw [tsum_mul_right]
    congr 1
    exact tsum_subtype_eq_of_support_subset (f := fun ρ : ℂ => (m ρ : ℂ) * kernReg a ρ u)
      (fun ρ hρ => by
        by_contra h0
        exact hρ (by simp [(not_not.mp h0 : m ρ = 0)]))
  have hmeas : AEStronglyMeasurable (fun u => ∑' ρ : T, F ρ u) (volume.restrict (Ioi 0)) := by
    simp only [hpt]
    exact ((continuousOn_Zfun ha hm hsum).mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  have hI := integrable_tsum_of_summable_integral_norm hF_int hF_sum hmeas
  simp only [hpt] at hI hint_eq
  exact ⟨hI, hint_eq⟩

end Zeros

/-! ### The smoothed coefficient sum -/

/-- The `n`-th summand of the smoothed coefficient sum (without the coefficient),
extended by `0` to `u < log n`. -/
def cT (a : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (((n : ℝ) ^ a * Real.exp (-(a * u)) * max (u - Real.log n) 0 : ℝ) : ℂ)

/-- The smoothed coefficient sum, as an infinite (locally finite) sum. -/
def Afun (a : ℝ) (c : ℕ → ℂ) (u : ℝ) : ℂ := ∑' n : ℕ, c n * cT a n u

lemma continuous_cT (a : ℝ) (n : ℕ) : Continuous (cT a n) := by
  show Continuous (fun u : ℝ =>
    (((n : ℝ) ^ a * Real.exp (-(a * u)) * max (u - Real.log n) 0 : ℝ) : ℂ))
  exact continuous_ofReal.comp ((continuous_const.mul (by fun_prop)).mul
    ((continuous_id.sub continuous_const).max continuous_const))

lemma cT_zero {a : ℝ} (ha : 0 < a) (u : ℝ) : cT a 0 u = 0 := by
  simp [cT, Real.zero_rpow ha.ne']

lemma cT_of_lt {a : ℝ} {n : ℕ} {u : ℝ} (h : u < Real.log n) : cT a n u = 0 := by
  simp [cT, max_eq_right (sub_nonpos.mpr h.le)]

lemma Afun_eq_sum {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) {u U : ℝ} (h : u ≤ U) :
    Afun a c u = ∑ n ∈ Finset.Icc 1 ⌊Real.exp U⌋₊, c n * cT a n u := by
  unfold Afun
  refine tsum_eq_sum fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [cT_zero ha, mul_zero]
  · have hn' : ⌊Real.exp U⌋₊ < n := by
      by_contra hle
      exact hn (Finset.mem_Icc.mpr ⟨hpos, not_lt.mp hle⟩)
    have h1 : Real.exp U < n := (Nat.floor_lt (Real.exp_pos U).le).mp hn'
    have h2 : U < Real.log n := (Real.lt_log_iff_exp_lt (by exact_mod_cast hpos)).mpr h1
    rw [cT_of_lt (lt_of_le_of_lt h h2), mul_zero]

lemma Afun_eq {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) (u : ℝ) :
    Afun a c u = ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
      c n * (((n : ℝ) ^ a * Real.exp (-(a * u)) * (u - Real.log n) : ℝ) : ℂ) := by
  rw [Afun_eq_sum ha c le_rfl]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have h3 : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp h2
  have h4 : Real.log n ≤ u := (Real.log_le_iff_le_exp (by exact_mod_cast h1)).mpr h3
  rw [cT, max_eq_left (sub_nonneg.mpr h4)]

lemma continuous_Afun {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) : Continuous (Afun a c) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hOn : ContinuousOn (Afun a c) (Iio (u + 1)) := by
    have hcont : Continuous
        (fun v : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp (u + 1)⌋₊, c n * cT a n v) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_cT a n)
    exact hcont.continuousOn.congr fun v hv => Afun_eq_sum ha c (le_of_lt hv)
  exact hOn.continuousAt (Iio_mem_nhds (by linarith))

lemma cT_mul_exp {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) (s : ℂ) (n : ℕ) (u : ℝ) :
    c n * cT a n u * cexp (-(s * u)) =
      LSeries.term c s n * Pfun (s + a) (u - Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [cT_zero ha]
  · have hn0 : n ≠ 0 := hpos.ne'
    have hnR : (0:ℝ) < n := by exact_mod_cast hpos
    rw [LSeries.term_of_ne_zero hn0, cT, Pfun]
    have hpow : ((n : ℝ) ^ a : ℝ) = Real.exp (Real.log n * a) := Real.rpow_def_of_pos hnR a
    have hcpow : (n : ℂ) ^ s = cexp (((Real.log n : ℝ) : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0), Complex.natCast_log]
    rw [hpow, hcpow, div_eq_mul_inv, ← Complex.exp_neg]
    generalize Real.log (n : ℝ) = L
    generalize max (u - L) 0 = M
    push_cast
    have key : cexp ((L : ℂ) * a) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)) =
        cexp (-((L : ℂ) * s)) * cexp (-((s + a) * ((u : ℂ) - L))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    linear_combination (c n * (M : ℂ)) * key

lemma hasLap_Afun {a : ℝ} (ha : 0 < a) {c : ℕ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hc : LSeriesSummable c s) : HasLap (Afun a c) s (LSeries c s / (s + a) ^ 2) := by
  have hz : 0 < (s + a).re := by
    rw [add_re, ofReal_re]
    linarith
  let F : ℕ → ℝ → ℂ := fun n u => c n * cT a n u * cexp (-(s * u))
  have hF : ∀ n u, F n u = LSeries.term c s n * Pfun (s + a) (u - Real.log n) :=
    fun n u => cT_mul_exp ha c s n u
  have hP := integrable_Pfun hz
  have hF_int' : ∀ n, Integrable (F n) := fun n => by
    rw [funext (hF n)]
    exact (hP.comp_sub_right _).const_mul _
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hF_int' n).restrict
  set J : ℝ := ∫ v, ‖Pfun (s + a) v‖ with hJ
  have hF_norm : ∀ n, ∫ u in Ioi (0:ℝ), ‖F n u‖ ≤ ‖LSeries.term c s n‖ * J := fun n => by
    calc ∫ u in Ioi (0:ℝ), ‖F n u‖ ≤ ∫ u, ‖F n u‖ :=
          setIntegral_le_integral (hF_int' n).norm (ae_of_all _ fun u => norm_nonneg _)
      _ = ∫ u, ‖LSeries.term c s n‖ * ‖Pfun (s + a) (u - Real.log n)‖ := by
          simp only [hF, norm_mul]
      _ = ‖LSeries.term c s n‖ * J := by
          rw [integral_const_mul, hJ, integral_sub_right_eq_self (fun v => ‖Pfun (s + a) v‖)]
  have hF_sum : Summable fun n => ∫ u in Ioi (0:ℝ), ‖F n u‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) hF_norm
      ((Summable.norm hc).mul_right J)
  have hsumI := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hF_val : ∀ n, ∫ u in Ioi (0:ℝ), F n u = LSeries.term c s n / (s + a) ^ 2 := fun n => by
    have h0 : ∀ u, u ∉ Ioi (0:ℝ) → F n u = 0 := fun u hu => by
      have h1 := Real.log_natCast_nonneg n
      have h2 : u ≤ 0 := not_lt.mp hu
      rw [hF, Pfun_of_nonpos _ (by linarith), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    simp only [hF]
    rw [integral_const_mul, integral_sub_right_eq_self (Pfun (s + a)), integral_Pfun hz]
    ring
  have hsum2 : HasSum (fun n => LSeries.term c s n / (s + a) ^ 2)
      (LSeries c s / (s + a) ^ 2) := (Summable.hasSum hc).div_const _
  have hint_eq : ∫ u in Ioi (0:ℝ), ∑' n, F n u = LSeries c s / (s + a) ^ 2 := by
    refine hsumI.unique ?_
    simp only [hF_val]
    exact hsum2
  have hpt : ∀ u : ℝ, ∑' n, F n u = Afun a c u * cexp (-(s * u)) := fun u => by
    simp only [F]
    rw [tsum_mul_right]
    rfl
  have hmeas : AEStronglyMeasurable (fun u => ∑' n, F n u) (volume.restrict (Ioi 0)) := by
    simp only [hpt]
    exact ((continuous_Afun ha c).mul (by fun_prop)).aestronglyMeasurable
  have hI := integrable_tsum_of_summable_integral_norm hF_int hF_sum hmeas
  simp only [hpt] at hI hint_eq
  exact ⟨hI, hint_eq⟩

end Bach.EFB
