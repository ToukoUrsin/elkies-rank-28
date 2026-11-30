/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.BachIneq.Kernel

/-!
# Bach's inequality (interface T8), assembled from the other interfaces

Kernel parameter `a = 1/2`.  The explicit formula is applied to the Dirichlet series with
coefficients `c = Λ_{χ₀} - Λ_χ` (`χ₀` the trivial character), which vanish up to `x` when `χ` is
trivial on the primes of norm `≤ x`.
-/

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

private lemma trivChar_apply (I : Ideal (𝓞 K)) : trivChar K I = if I = ⊥ then 0 else 1 := rfl

lemma trivChar_isEvenRayChar : ERH.IsEvenRayChar (trivChar K) := by
  intro α hα _
  have h : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hα
  rw [trivChar_apply, ite_eq_right h]

private lemma trivChar_isPrincipal : (trivChar K).IsPrincipal := by
  intro I hI _
  rw [trivChar_apply, ite_eq_right hI]

/-- The archimedean term `(log |d|)/2 + n Γ_ℝ'/Γ_ℝ(s)`. -/
def archTerm (s : ℂ) : ℂ :=
  (Real.log (absDiscr K) : ℂ) / 2 + (Module.finrank ℚ K : ℂ) * logDeriv Complex.Gammaℝ s

lemma archTerm_re (s : ℂ) : (archTerm K s).re =
    Real.log (absDiscr K) / 2 + (Module.finrank ℚ K : ℝ) * (logDeriv Complex.Gammaℝ s).re := by
  have h : ((Real.log (absDiscr K) : ℂ) / 2) = ((Real.log (absDiscr K) / 2 : ℝ) : ℂ) := by simp
  rw [archTerm, Complex.add_re, natCast_mul_re, h, Complex.ofReal_re]

/-- **Interface T8**: Bach's inequality. -/
theorem bachInequality (h1 : ThetaPackage K) (h3 : CompletedLCriticalLineClass K)
    (h4 : PositivityThm) (h5 : PartialFractionsThm) (h6 : VonMangoldtFacts K)
    (h7 : LogDerivCompletedL K) (h8 : DigammaBound) (h9 : ExplicitFormula)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    BachInequality K := by
  intro hTR χ hχ hnp x hx htriv
  have := hTR
  obtain ⟨-, hvmle, hvmeq⟩ := h6
  have hχ₀ := trivChar_isEvenRayChar K
  have hp₀ := trivChar_isPrincipal K
  obtain ⟨Λ₁, hΛ₁⟩ := h1 (trivChar K) hχ₀
  obtain ⟨Λ₂, hΛ₂⟩ := h1 χ hχ
  have hC1 := h3 (trivChar K) hχ₀ Λ₁ hΛ₁
  have hC2 := h3 χ hχ Λ₂ hΛ₂
  have hPF1 := h5 Λ₁ hC1 (h4 Λ₁ hC1)
  have hPF2 := h5 Λ₂ hC2 (h4 Λ₂ hC2)
  -- the two logarithmic-derivative series
  have hL1 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K (trivChar K)) s
      (1 / s + 1 / (s - 1) + archTerm K s - logDeriv Λ₁ s) := by
    intro s hs
    have h := h7 (trivChar K) hχ₀ Λ₁ hΛ₁ s hs
    rw [ite_eq_left hp₀] at h
    exact h
  have hL2 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K χ) s
      (archTerm K s - logDeriv Λ₂ s) := by
    intro s hs
    have h := h7 χ hχ Λ₂ hΛ₂ s hs
    rw [ite_eq_right hnp, zero_add] at h
    exact h
  have hLc : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) s
        (1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s) := by
    intro s hs
    have h := (hL1 s hs).sub (hL2 s hs)
    have e : 1 / s + 1 / (s - 1) + archTerm K s - logDeriv Λ₁ s -
        (archTerm K s - logDeriv Λ₂ s) = 1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s := by
      ring
    rw [e] at h
    exact h
  have hx0 : 0 < x := by linarith
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have hczero : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (Real.log x)⌋₊,
      (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) n = 0 := by
    intro n hn
    rw [Real.exp_log hx0] at hn
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 (Finset.mem_Icc.1 hn).2
    rw [Pi.sub_apply, hvmeq χ x htriv n hnx, sub_self]
  have key := abstract_bach h9 (1 / 2) rfl
    (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) Λ₁ Λ₂ hPF1 hPF2
    hC1.ne_zero hC2.ne_zero (fun s hs => (hLc s hs).LSeriesSummable)
    (fun s hs => (hLc s hs).LSeries_eq) (Real.log x) hu hczero
  -- the point s₀ = 3/2
  have hs₀ : (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; norm_num
  have hs₀' : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hs₀re : 1 < (3 / 2 : ℂ).re := by rw [hs₀', Complex.ofReal_re]; norm_num
  rw [hs₀] at key
  have hE1 : 0 ≤ (logDeriv Λ₁ (3 / 2)).re := by
    have h := h4 Λ₁ hC1 ∅ (3 / 2) (by linarith)
    simpa using h
  have hZ := (hL1 (3 / 2) hs₀re).add (hL2 (3 / 2) hs₀re)
  have hZre := Complex.hasSum_re hZ
  have hterm : ∀ n : ℕ, 0 ≤ (LSeries.term
      (New.vonMangoldtRay K (trivChar K) + New.vonMangoldtRay K χ) (3 / 2) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, hs₀', ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.div_ofReal_re]
      apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Pi.add_apply, Complex.add_re]
      have i1 := hvmle χ (hN χ hχ) n
      have i2 := Complex.abs_re_le_norm (New.vonMangoldtRay K χ n)
      have i3 := neg_abs_le (New.vonMangoldtRay K χ n).re
      linarith
  have hV := hasSum_le hterm hasSum_zero hZre
  have hfrac : (1 : ℂ) / (3 / 2) + 1 / (3 / 2 - 1) = ((8 / 3 : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hfrac] at hV
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, archTerm_re] at hV
  have hdig := h8
  unfold DigammaBound at hdig
  -- elementary facts
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hncst : 0 ≤ (Module.finrank ℚ K : ℝ) *
      (Real.log Real.pi + Real.eulerMascheroniConstant) := mul_nonneg hn0 (by linarith)
  have hng : (Module.finrank ℚ K : ℝ) * (logDeriv Complex.Gammaℝ (3 / 2)).re ≤
      (Module.finrank ℚ K : ℝ) * (-(Real.log Real.pi + Real.eulerMascheroniConstant) / 2) :=
    mul_le_mul_of_nonneg_left hdig hn0
  have hsq : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.exp_half, Real.exp_log hx0]
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hF : Real.exp (-(Real.log x / 2)) = 1 / Real.sqrt x := by
    rw [Real.exp_neg, hsq, one_div]
  have hk0 : 0 ≤ 1 - 1 / Real.sqrt x * (1 + Real.log x / 2) := by
    have h := Real.add_one_le_exp (Real.log x / 2)
    rw [hsq] at h
    have h' : 1 / Real.sqrt x * (1 + Real.log x / 2) ≤ 1 / Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [one_div, inv_mul_cancel₀ hsqpos.ne'] at h'
    rw [one_div]
    linarith
  rw [Real.exp_log hx0, hsq, hF] at key
  have hA : 0 ≤ Real.sqrt x + 1 / Real.sqrt x := by positivity
  have hB : 0 ≤ Real.log x * (1 / Real.sqrt x) := mul_nonneg hu (by positivity)
  have p1 := mul_le_mul_of_nonneg_left (a := Real.sqrt x + 1 / Real.sqrt x)
    (b := (logDeriv Λ₁ (3 / 2)).re + (logDeriv Λ₂ (3 / 2)).re)
    (c := Real.log (absDiscr K) -
      (Module.finrank ℚ K : ℝ) * (Real.log Real.pi + Real.eulerMascheroniConstant) + 8 / 3)
    (by linarith) hA
  have p2 := mul_le_mul_of_nonneg_left (a := Real.log x * (1 / Real.sqrt x))
    (b := (logDeriv Λ₂ (3 / 2)).re - (logDeriv Λ₁ (3 / 2)).re + 2 / 3)
    (c := Real.log (absDiscr K) + 16 / 3)
    (by linarith) hB
  have e1 : 4 / 9 / Real.sqrt x = 4 / 9 * (1 / Real.sqrt x) := by ring
  have e2 : Real.log x / Real.sqrt x = Real.log x * (1 / Real.sqrt x) := by ring
  rw [e1, e2]
  linarith

end Bach

#print axioms Bach.bachInequality
