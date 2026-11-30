/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface T6: logarithmic derivative of the completed function as a Dirichlet series

For a totally real field `K`, an even character `χ` of modulus `⊤` and a completed function `Λ`
of `χ`, on `Re s > 1`:
`∑ c_χ(n) n^{-s} = [1/s + 1/(s-1) if χ principal] + (log |d_K|)/2 + n Γ_ℝ'/Γ_ℝ(s) - Λ'/Λ(s)`.
-/

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

/-- `Γ_ℝ` is differentiable on `Re s > 0`. -/
lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z
    simp
  rwa [e] at h

variable (K : Type) [Field K] [NumberField K]

private lemma absDiscr_pos : 0 < absDiscr K := by
  unfold absDiscr
  exact abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))

lemma discr_cast_eq : (((|NumberField.discr K| : ℤ)) : ℂ) = ((absDiscr K : ℝ) : ℂ) := by
  rw [absDiscr, ← Int.cast_abs, Complex.ofReal_intCast]

/-- For totally real `K` the archimedean factor is `|d_K|^{s/2} Γ_ℝ(s)^n`. -/
lemma zetaGammaFactor_eq [IsTotallyReal K] :
    AbelianQuotient.zetaGammaFactor K =
      fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ Module.finrank ℚ K := by
  funext z
  rw [AbelianQuotient.zetaGammaFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one,
    discr_cast_eq, IsTotallyReal.finrank]

/-- Non-vanishing, differentiability and logarithmic derivative of the archimedean factor on
`Re s > 0` (totally real `K`). -/
lemma zetaGammaFactor_facts [IsTotallyReal K] {s : ℂ} (hs : 0 < s.re) :
    AbelianQuotient.zetaGammaFactor K s ≠ 0 ∧
    DifferentiableAt ℂ (AbelianQuotient.zetaGammaFactor K) s ∧
    logDeriv (AbelianQuotient.zetaGammaFactor K) s =
      (Real.log (absDiscr K) : ℂ) / 2 +
        (Module.finrank ℚ K : ℂ) * logDeriv Complex.Gammaℝ s := by
  rw [zetaGammaFactor_eq]
  have hD : ((absDiscr K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  have hΓ0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hΓd : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_Gammaℝ hs
  have hf : HasDerivAt (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2))
      (((absDiscr K : ℝ) : ℂ) ^ (s / 2) * Complex.log ((absDiscr K : ℝ) : ℂ) * (1 / 2)) s := by
    have h := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow
      (c := ((absDiscr K : ℝ) : ℂ)) (Or.inl hD)
    simpa using h
  have hf0 : ((absDiscr K : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hD)
  have hg0 : Complex.Gammaℝ s ^ Module.finrank ℚ K ≠ 0 := pow_ne_zero _ hΓ0
  have hgd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ z ^ Module.finrank ℚ K) s :=
    hΓd.pow _
  have hmul : logDeriv (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ Module.finrank ℚ K) s =
      logDeriv (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gammaℝ z ^ Module.finrank ℚ K) s :=
    logDeriv_fun_mul s hf0 hg0 hf.differentiableAt hgd
  refine ⟨mul_ne_zero hf0 hg0, hf.differentiableAt.mul hgd, ?_⟩
  rw [hmul, logDeriv_fun_pow hΓd, logDeriv_apply, hf.deriv,
    Complex.ofReal_log (absDiscr_pos K).le]
  field_simp

/-- **Interface T6.** -/
theorem logDerivCompletedL (hZ : CompletedLZeros K)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    LogDerivCompletedL K := by
  intro _ χ hχ Λ hΛ s hs
  obtain ⟨hL, hprod, -⟩ := hZ χ hχ Λ hΛ
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hL0 : New.entireRayHeckeL K χ s ≠ 0 :=
    LiteratureERH.totallyReal_uniformSign K (m := ⊤) top_ne_bot χ (Or.inl hχ) (by linarith)
  have hLd : DifferentiableAt ℂ (New.entireRayHeckeL K χ) s := hL.1 s
  obtain ⟨hG0, hGd, hGl⟩ := zetaGammaFactor_facts K hs0
  have hsum := New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay (hN χ hχ) hL hs
  have hev : Λ =ᶠ[𝓝 s] fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z := by
    have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs0] with z hz
    exact hprod z hz
  have hlog : logDeriv Λ s = logDeriv (fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z) s :=
    (logDeriv_congr_nhds hev).self_of_nhds
  convert hsum using 1
  rw [hlog]
  by_cases hP : χ.IsPrincipal
  · simp only [hP, ite_true]
    have h1 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s =
        1 / s + logDeriv (AbelianQuotient.zetaGammaFactor K) s := by
      have h := logDeriv_fun_mul (f := fun z : ℂ => z)
        (g := AbelianQuotient.zetaGammaFactor K) s hsne hG0 differentiableAt_fun_id hGd
      rw [h, logDeriv_id']
    have h2 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z)
        (g := New.entireRayHeckeL K χ) s (mul_ne_zero hsne hG0) hL0
        (differentiableAt_fun_id.mul hGd) hLd
    rw [h2, h1, hGl]
    ring
  · simp only [hP, ite_false, one_mul]
    have h2 : logDeriv (fun z : ℂ => AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (AbelianQuotient.zetaGammaFactor K) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := AbelianQuotient.zetaGammaFactor K)
        (g := New.entireRayHeckeL K χ) s hG0 hL0 hGd hLd
    rw [h2, hGl]
    ring

end Bach

#print axioms Bach.logDerivCompletedL
