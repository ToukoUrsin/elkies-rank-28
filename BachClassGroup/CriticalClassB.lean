/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface T4 (variant B): growth conditions for completed class-group L-functions

Main result: Bach.completedLCriticalLineClassB, of type
CompletedLZeros K → GammaRatioBound → (norm bound on even characters) → CompletedLCriticalLineClass K.

All helper lemmas live in the namespace Bach.CCB.
-/

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate Classical

namespace Bach

namespace CCB

/-! ## Grönwall along a segment -/

/-- If the derivative of L is bounded by M times L on the half-strip
(σ₀ ≤ Re z, |Im z| ≤ T), then the norm of L grows at most by exp (M ‖q - p‖) between two
points p, q of this (convex) set. -/
lemma norm_le_of_deriv_le {L : ℂ → ℂ} (hL : Differentiable ℂ L) {σ₀ T M : ℝ}
    (hM : ∀ z : ℂ, σ₀ ≤ z.re → |z.im| ≤ T → ‖deriv L z‖ ≤ M * ‖L z‖)
    {p q : ℂ} (hp : σ₀ ≤ p.re) (hq : σ₀ ≤ q.re) (hpT : |p.im| ≤ T) (hqT : |q.im| ≤ T) :
    ‖L q‖ ≤ ‖L p‖ * Real.exp (M * ‖q - p‖) := by
  have hmem : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 →
      σ₀ ≤ (p + (t : ℂ) * (q - p)).re ∧ |(p + (t : ℂ) * (q - p)).im| ≤ T := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [abs_le] at hpT hqT ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im]
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hq), mul_nonneg h1t (sub_nonneg.2 hp)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hqT.1), mul_nonneg h1t (sub_nonneg.2 hpT.1)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hqT.2), mul_nonneg h1t (sub_nonneg.2 hpT.2)]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (p + (t : ℂ) * (q - p)))
      (deriv L (p + (t : ℂ) * (q - p)) * (q - p)) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => p + z * (q - p)) (q - p) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (q - p)).const_add p
    have h2 : HasDerivAt (fun z : ℂ => L (p + z * (q - p)))
        (deriv L (p + (t : ℂ) * (q - p)) * (q - p)) (t : ℂ) :=
      (hL (p + (t : ℂ) * (q - p))).hasDerivAt.comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => L (p + (t : ℂ) * (q - p))) (Set.Icc 0 1) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖deriv L (p + (t : ℂ) * (q - p)) * (q - p)‖ ≤
        M * ‖q - p‖ * ‖L (p + (t : ℂ) * (q - p))‖ + 0 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    have h3 := hM _ h1 h2
    rw [norm_mul, add_zero]
    calc ‖deriv L (p + (t : ℂ) * (q - p))‖ * ‖q - p‖
        ≤ M * ‖L (p + (t : ℂ) * (q - p))‖ * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = M * ‖q - p‖ * ‖L (p + (t : ℂ) * (q - p))‖ := by ring
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t : ℝ => L (p + (t : ℂ) * (q - p)))
    (f' := fun t : ℝ => deriv L (p + (t : ℂ) * (q - p)) * (q - p))
    (δ := ‖L p‖) (K := M * ‖q - p‖) (ε := 0) (a := 0) (b := 1) hcont
    (fun t _ => (hderiv t).hasDerivWithinAt) (by simp) hbound 1 (by simp)
  rw [gronwallBound_ε0] at hb
  simpa using hb

/-! ## Abstract data on L and its consequences -/

/-- What we use about the entire Hecke L-function. -/
structure LData (L : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ L
  strip : ∃ A : ℕ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ (4 + |w.im|) ^ A
  logd : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
    L s ≠ 0 ∧ ‖deriv L s‖ ≤ C * Real.log (2 + |s.im|) * ‖L s‖

/-- Elementary real inequalities used to get an exp (B r^{3/2}) bound. -/
lemma real_aux {r T : ℝ} (hT0 : 0 ≤ T) (hTr : T ≤ r) (hr : 2 ≤ r) :
    Real.log (2 + T) * (2 * r + 3) ≤ 4 * ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) ∧
    3 + r ≤ 2 * ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) := by
  have hX : (2 + r) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h1 : Real.log (2 + T) ≤ 2 * (2 + r) ^ (1 / 2 : ℝ) := by
    calc Real.log (2 + T) ≤ Real.log (2 + r) := Real.log_le_log (by linarith) (by linarith)
      _ ≤ (2 + r) ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div (by linarith) (by norm_num)
      _ = 2 * (2 + r) ^ (1 / 2 : ℝ) := by ring
  have h2 : (2 + r) ^ (3 / 2 : ℝ) = (2 + r) ^ (1 / 2 : ℝ) * (2 + r) := by
    rw [← Real.rpow_add_one (by linarith)]
    norm_num
  have h3 : 1 ≤ (2 + r) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  constructor
  · have h4 : Real.log (2 + T) * (2 * r + 3) ≤ 2 * (2 + r) ^ (1 / 2 : ℝ) * (2 * (2 + r)) :=
      mul_le_mul h1 (by linarith) (by linarith) (by linarith)
    nlinarith
  · nlinarith

/-- Growth of L (s - δ) / L (s + δ) in the half-plane Re s > 1/2. -/
lemma LData.ratio_growth {L : ℂ → ℂ} (h : LData L) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ B : ℝ, ∀ s : ℂ, 1 / 2 < s.re → 2 ≤ ‖s‖ →
      ‖L (s - δ) / L (s + δ)‖ ≤ ‖L 2‖⁻¹ * Real.exp (B * ‖s‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA⟩ := h.strip
  obtain ⟨C, hC, hCb⟩ := h.logd (1 / 2 + δ) (by linarith)
  refine ⟨(2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ), ?_⟩
  intro s hs hr
  have hT0 : 0 ≤ |s.im| := abs_nonneg _
  have hTr : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C * Real.log (2 + |s.im|) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact mul_nonneg hC.le (Real.log_nonneg (by linarith))
  have hM : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → |z.im| ≤ |s.im| → ‖deriv L z‖ ≤ M * ‖L z‖ := by
    intro z hz hzT
    refine (hCb z hz).2.trans ?_
    have h1 : Real.log (2 + |z.im|) ≤ Real.log (2 + |s.im|) :=
      Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
    rw [hMdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) (norm_nonneg _)
  have h2re : (2 : ℂ).re = 2 := by simp
  have h2im : (2 : ℂ).im = 0 := by simp
  have hre1 : (s - (δ : ℂ)).re = s.re - δ := by simp
  have him1 : (s - (δ : ℂ)).im = s.im := by simp
  have hre2 : (s + (δ : ℂ)).re = s.re + δ := by simp
  have him2 : (s + (δ : ℂ)).im = s.im := by simp
  -- numerator
  have hnum : ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := by
    have hexp1 : 1 ≤ Real.exp (M * ‖s‖) := Real.one_le_exp (mul_nonneg hM0 (norm_nonneg _))
    have hpow0 : 0 ≤ (4 + |s.im|) ^ A := pow_nonneg (by linarith) _
    rcases le_or_gt (s - (δ : ℂ)).re 4 with h4 | h4
    · have h5 := hA (s - δ) (by rw [hre1]; linarith) h4
      rw [him1] at h5
      calc ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A := h5
        _ = (4 + |s.im|) ^ A * 1 := (mul_one _).symm
        _ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := mul_le_mul_of_nonneg_left hexp1 hpow0
    · have hpre : (⟨4, s.im⟩ : ℂ).re = 4 := rfl
      have hpim : (⟨4, s.im⟩ : ℂ).im = s.im := rfl
      have hpL : ‖L ⟨4, s.im⟩‖ ≤ (4 + |s.im|) ^ A := by
        have h5 := hA ⟨4, s.im⟩ (by rw [hpre]; norm_num) (by rw [hpre])
        rwa [hpim] at h5
      have hseg := norm_le_of_deriv_le h.diff hM (p := ⟨4, s.im⟩) (q := s - δ)
        (by rw [hpre]; linarith) (by rw [hre1]; linarith) (by rw [hpim]) (by rw [him1])
      have hnorm : ‖(s - (δ : ℂ)) - ⟨4, s.im⟩‖ ≤ ‖s‖ := by
        have h6 : (s - (δ : ℂ)) - ⟨4, s.im⟩ = ((s.re - δ - 4 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [h6, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by rw [hre1] at h4; linarith)]
        have h7 := Complex.re_le_norm s
        linarith
      calc ‖L (s - δ)‖ ≤ ‖L ⟨4, s.im⟩‖ * Real.exp (M * ‖(s - (δ : ℂ)) - ⟨4, s.im⟩‖) := hseg
        _ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) :=
          mul_le_mul hpL (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hM0))
            (Real.exp_pos _).le hpow0
  -- denominator
  have hden : ‖L 2‖ ≤ ‖L (s + δ)‖ * Real.exp (M * (‖s‖ + 3)) := by
    have hseg := norm_le_of_deriv_le h.diff hM (p := s + δ) (q := 2)
      (by rw [hre2]; linarith) (by rw [h2re]; linarith) (by rw [him2])
      (by rw [h2im, abs_zero]; exact hT0)
    have hnorm : ‖(2 : ℂ) - (s + δ)‖ ≤ ‖s‖ + 3 := by
      have h8 : ‖(2 : ℂ)‖ = 2 := by simp
      have h9 : ‖(δ : ℂ)‖ = δ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      calc ‖(2 : ℂ) - (s + δ)‖ ≤ ‖(2 : ℂ)‖ + ‖s + (δ : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(2 : ℂ)‖ + (‖s‖ + ‖(δ : ℂ)‖) := by gcongr; exact norm_add_le _ _
        _ ≤ ‖s‖ + 3 := by rw [h8, h9]; linarith
    exact hseg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hM0)) (norm_nonneg _))
  have hLpos : 0 < ‖L (s + δ)‖ := norm_pos_iff.mpr (hCb _ (by rw [hre2]; linarith)).1
  have hL2pos : 0 < ‖L 2‖ := norm_pos_iff.mpr (hCb 2 (by rw [h2re]; linarith)).1
  obtain ⟨hr1, hr2⟩ := real_aux hT0 hTr hr
  have hexp : (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3)) ≤
      Real.exp ((2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ)) := by
    have h4 : 4 + |s.im| ≤ Real.exp (3 + ‖s‖) := by
      have := Real.add_one_le_exp (3 + ‖s‖); linarith
    have h5 : (4 + |s.im|) ^ A ≤ Real.exp (A * (3 + ‖s‖)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) h4 A
    calc (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3))
        ≤ Real.exp (A * (3 + ‖s‖)) * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3)) := by
          gcongr
      _ = Real.exp (A * (3 + ‖s‖) + M * ‖s‖ + M * (‖s‖ + 3)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have e1 : (A : ℝ) * (3 + ‖s‖) ≤ A * (2 * ((2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg A)
          have e2 : C * (Real.log (2 + |s.im|) * (2 * ‖s‖ + 3)) ≤
              C * (4 * ((2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hr1 hC.le
          rw [hMdef]
          linarith
  rw [norm_div, div_le_iff₀ hLpos]
  calc ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := hnum
    _ = ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖)) * ‖L 2‖ := by
        field_simp
    _ ≤ ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖)) *
          (‖L (s + δ)‖ * Real.exp (M * (‖s‖ + 3))) := by
        gcongr
    _ = ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3))) *
          ‖L (s + δ)‖ := by ring
    _ ≤ ‖L 2‖⁻¹ * Real.exp ((2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ)) *
          ‖L (s + δ)‖ := by
        gcongr

/-- Bounded growth of L between real points ≥ 1. -/
lemma LData.real_shift {L : ℂ → ℂ} (h : LData L) :
    ∃ C₁ : ℝ, ∀ p q : ℂ, 1 ≤ p.re → 1 ≤ q.re → p.im = 0 → q.im = 0 →
      L p ≠ 0 ∧ ‖L q‖ ≤ ‖L p‖ * Real.exp (C₁ * ‖q - p‖) := by
  obtain ⟨C, hC, hCb⟩ := h.logd 1 (by norm_num)
  refine ⟨C * Real.log 2, fun p q hp hq hp0 hq0 => ⟨(hCb p hp).1, ?_⟩⟩
  have hM : ∀ z : ℂ, 1 ≤ z.re → |z.im| ≤ 0 → ‖deriv L z‖ ≤ C * Real.log 2 * ‖L z‖ := by
    intro z hz hz0
    have h1 := (hCb z hz).2
    rw [abs_nonpos_iff.mp hz0, abs_zero, add_zero] at h1
    exact h1
  exact norm_le_of_deriv_le h.diff hM hp hq (by rw [hp0, abs_zero]) (by rw [hq0, abs_zero])

/-! ## The polynomial factor -/

lemma P_ratio_le (c : Prop) [Decidable c] {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(if c then s - (δ : ℂ) else 1) / (if c then s + (δ : ℂ) else 1)‖ ≤ 1 := by
  split_ifs
  · rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith [mul_nonneg hs hδ.le]
  · simp

lemma P_add_two (c : Prop) [Decidable c] {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖(if c then (σ : ℂ) + 2 else 1)‖ ≤ 2 * ‖(if c then (σ : ℂ) else 1)‖ := by
  split_ifs
  · have h1 : (σ : ℂ) + 2 = ((σ + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp

/-! ## The archimedean factor -/

section Gamma

variable (K : Type) [Field K] [NumberField K]

/-- The absolute discriminant as a real number. -/
def dR : ℝ := ((|NumberField.discr K| : ℤ) : ℝ)

lemma dR_pos : 0 < dR K := by
  unfold dR
  exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)

lemma zetaGammaFactor_eq [NumberField.IsTotallyReal K] (s : ℂ) :
    AbelianQuotient.zetaGammaFactor K s =
      ((dR K : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K := by
  unfold AbelianQuotient.zetaGammaFactor dR
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one, Complex.ofReal_intCast]

lemma zetaGammaFactor_ratio_le [NumberField.IsTotallyReal K] {δ Cg : ℝ}
    (hCg : ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ Cg) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖AbelianQuotient.zetaGammaFactor K (s - δ) / AbelianQuotient.zetaGammaFactor K (s + δ)‖ ≤
      dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K := by
  rw [zetaGammaFactor_eq, zetaGammaFactor_eq, mul_div_mul_comm, ← div_pow, norm_mul, norm_pow]
  have h1 : ‖((dR K : ℝ) : ℂ) ^ ((s - δ) / 2) / ((dR K : ℝ) : ℂ) ^ ((s + δ) / 2)‖ =
      dR K ^ (-δ) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (dR_pos K),
      Complex.norm_cpow_eq_rpow_re_of_pos (dR_pos K), ← Real.rpow_sub (dR_pos K)]
    congr 1
    simp
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCg s hs) _)
    (Real.rpow_nonneg (dR_pos K).le _)

lemma zetaGammaFactor_add_two [NumberField.IsTotallyReal K] {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ ≤
      dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
  have hσpos : 0 < σ := by linarith
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσpos.ne'
  have hd0 : ((dR K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (dR_pos K).ne'
  have e : AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2) =
      ((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2) * ((dR K : ℝ) : ℂ) *
        (Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)) ^ InfinitePlace.nrRealPlaces K := by
    rw [zetaGammaFactor_eq, Complex.Gammaℝ_add_two hσ0,
      show ((σ : ℂ) + 2) / 2 = (σ : ℂ) / 2 + 1 by ring, Complex.cpow_add _ _ hd0,
      Complex.cpow_one]
  have h : ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ≤ σ * ‖Complex.Gammaℝ σ‖ := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hσpos, h2, div_div,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg hσpos.le (norm_nonneg (Complex.Gammaℝ σ))]
  calc ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖
      = ‖((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * dR K *
          ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ^ InfinitePlace.nrRealPlaces K := by
        rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (dR_pos K)]
    _ ≤ ‖((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * dR K *
          (σ * ‖Complex.Gammaℝ σ‖) ^ InfinitePlace.nrRealPlaces K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _)
          (mul_nonneg (norm_nonneg _) (dR_pos K).le)
    _ = dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
        rw [zetaGammaFactor_eq, norm_mul, norm_pow, mul_pow]
        ring

/-- Splitting the ratio of the completed function into its three factors. -/
lemma norm_ratio_le {Λ L : ℂ → ℂ} (c : Prop) [Decidable c]
    (hEq : ∀ s : ℂ, 0 < s.re →
      Λ s = (if c then s else 1) * AbelianQuotient.zetaGammaFactor K s * L s)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {a b d : ℝ}
    (ha : ‖(if c then z else 1) / (if c then w else 1)‖ ≤ a)
    (hb : ‖AbelianQuotient.zetaGammaFactor K z / AbelianQuotient.zetaGammaFactor K w‖ ≤ b)
    (hd : ‖L z / L w‖ ≤ d) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖Λ z / Λ w‖ ≤ a * b * d := by
  rw [hEq z hz, hEq w hw, mul_div_mul_comm, mul_div_mul_comm, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) ha0) hd (norm_nonneg _)
    (mul_nonneg ha0 hb0)

/-- The data on L from the upstream axioms. -/
lemma lData {χ : RayClassCharacter K ⊤} (hN : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) {L : ℂ → ℂ}
    (hL : New.IsEntireRayHeckeL K χ L) (hnz : ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0) : LData L := by
  obtain ⟨A₀, hA₀⟩ := New.norm_entireRayHeckeL_le_poly_uniform K
  have hstrip : ∀ w : ℂ, -1 / 10 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ (4 + |w.im|) ^ A₀ := by
    intro w hw hw4
    have h1 := hA₀ ⊤ top_ne_bot χ L hL w hw hw4
    have h13 : ((Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℕ) : ℝ) + 3 = 4 := by
      rw [Ideal.absNorm_top]; norm_num
    rwa [h13] at h1
  refine ⟨hL.1, ⟨A₀, fun w hw hw4 => hstrip w (by linarith) hw4⟩, ?_⟩
  intro σ₀ hσ₀
  obtain ⟨C, hC, hb⟩ := New.norm_logDeriv_entireRayHeckeL_le_of_re_ge hN hL
    (σ_zf := 1 / 2) (by norm_num) (by norm_num) hnz
    ⟨2 ^ A₀, A₀, by positivity, fun w hw hw4 => by
      refine (hstrip w (by linarith) hw4).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [abs_nonneg w.im]) (by linarith [abs_nonneg w.im]) _⟩
    hσ₀
  refine ⟨C, hC, fun s hs => ⟨(hb s hs).1, ?_⟩⟩
  have h1 := (hb s hs).2
  rwa [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hb s hs).1)] at h1

end Gamma

end CCB

open CCB

variable (K : Type) [Field K] [NumberField K]

/-- **Interface T4** (variant B): completed class-group L-functions are in the critical-line
class. -/
theorem completedLCriticalLineClassB (hZ : CompletedLZeros K) (hG : GammaRatioBound)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    CompletedLCriticalLineClass K := by
  intro _ χ hχ Λ hΛ
  obtain ⟨hL, hEq, hne⟩ := hZ χ hχ Λ hΛ
  have hnz : ∀ s : ℂ, 1 / 2 < s.re → New.entireRayHeckeL K χ s ≠ 0 := by
    intro s hs h0
    refine hne s (by linarith) ?_
    rw [hEq s (by linarith), h0, mul_zero]
  have hD : LData (New.entireRayHeckeL K χ) := lData K (hN χ hχ) hL hnz
  have hd0 : 0 < dR K := dR_pos K
  refine ⟨hΛ.differentiable, hΛ.functional_equation, hne, ?_, ?_, ?_⟩
  · -- ratio_growth
    intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨B, hB⟩ := hD.ratio_growth hδ hδ'
    refine ⟨3 / 2, by norm_num, B, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K * ‖New.entireRayHeckeL K χ 2‖⁻¹, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with s hs2 hs
    have hs' : 1 / 2 < s.re := hs
    rw [Real.norm_eq_abs, Real.abs_exp]
    have key := norm_ratio_le K _ hEq (z := s - δ) (w := s + δ)
      (by simp; linarith) (by simp; linarith) (P_ratio_le _ hδ (by linarith))
      (zetaGammaFactor_ratio_le K hCg s hs'.le) (hB s hs' hs2) zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    refine key.trans (le_of_eq ?_)
    ring
  · -- ratio_real
    intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine Filter.isBoundedUnder_of_eventually_le
      (a := 1 * (dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K) * Real.exp (C₁ * (2 * δ))) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    refine norm_ratio_le K _ hEq (z := (x : ℂ) - δ) (w := (x : ℂ) + δ)
      (by simp; linarith) (by simp; linarith) (P_ratio_le _ hδ (by simp; linarith))
      (zetaGammaFactor_ratio_le K hCg x (by simp; linarith)) ?_ zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    obtain ⟨hne', hle⟩ := hC₁ ((x : ℂ) + δ) ((x : ℂ) - δ) (by simp; linarith)
      (by simp; linarith) (by simp) (by simp)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne')]
    have hn : ‖((x : ℂ) - δ) - ((x : ℂ) + δ)‖ = 2 * δ := by
      have h1 : ((x : ℂ) - δ) - ((x : ℂ) + δ) = ((-(2 * δ) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    rw [hn] at hle
    linarith
  · -- growth_real
    obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine ⟨2 * dR K * Real.exp (C₁ * 2), InfinitePlace.nrRealPlaces K, fun σ hσ => ?_⟩
    have hσpos : 0 < σ := by linarith
    have hσ0 : (0 : ℝ) < ((σ : ℂ)).re := by simp; linarith
    have hσ2 : (0 : ℝ) < ((σ : ℂ) + 2).re := by simp; linarith
    have h1 := P_add_two χ.IsPrincipal hσ
    have h2 := zetaGammaFactor_add_two K hσ
    obtain ⟨-, h3⟩ := hC₁ (σ : ℂ) ((σ : ℂ) + 2) (by simp; linarith) (by simp; linarith)
      (by simp) (by simp)
    have hn : ‖((σ : ℂ) + 2) - σ‖ = 2 := by simp
    rw [hn] at h3
    rw [hEq _ hσ0, hEq _ hσ2, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖(if χ.IsPrincipal then (σ : ℂ) + 2 else 1)‖ *
          ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ *
          ‖New.entireRayHeckeL K χ ((σ : ℂ) + 2)‖
        ≤ (2 * ‖(if χ.IsPrincipal then (σ : ℂ) else 1)‖) *
          (dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖) *
          (‖New.entireRayHeckeL K χ σ‖ * Real.exp (C₁ * 2)) := by
          gcongr
      _ = _ := by ring

end Bach

#print axioms Bach.completedLCriticalLineClassB
