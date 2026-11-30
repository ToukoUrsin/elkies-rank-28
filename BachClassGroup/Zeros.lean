/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface T2: zeros of the completed class-group `L`-function lie on the critical line

From the upstream GRH axiom `LiteratureERH.totallyReal_uniformSign`, the identity theorem on the
half-plane `Re s > 0`, and the functional equation.
-/

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate Classical

namespace Bach

/-- `Γ_ℂ` does not vanish on `Re s > 0`. -/
lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)

/-- `Γ_ℝ` is differentiable on `Re s > 0`. -/
lemma differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  have he : Complex.Gammaℝ = (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)⁻¹ := by
    funext z; simp
  rw [he]; exact h

/-- `Γ_ℂ` is differentiable on `Re s > 0`. -/
lemma differentiableAt_Gammaℂ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m hm => ?_
    have : s.re = -(m : ℝ) := by rw [hm]; simp
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h2π)
  have he : Complex.Gammaℂ = fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
    funext z; exact Complex.Gammaℂ_def z
  rw [he]
  exact ((differentiableAt_const _).mul hc).mul hG

section

variable (K : Type) [Field K] [NumberField K]

lemma absDiscr_cast_ne_zero : (((|NumberField.discr K| : ℤ)) : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (abs_ne_zero.mpr (NumberField.discr_ne_zero K))

/-- The archimedean factor does not vanish on `Re s > 0`. -/
lemma zetaGammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    AbelianQuotient.zetaGammaFactor K s ≠ 0 := by
  unfold AbelianQuotient.zetaGammaFactor
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (absDiscr_cast_ne_zero K))

/-- The archimedean factor is differentiable on `Re s > 0`. -/
lemma differentiableAt_zetaGammaFactor {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (AbelianQuotient.zetaGammaFactor K) s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (((|NumberField.discr K| : ℤ)) : ℂ) ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl (absDiscr_cast_ne_zero K))
  have he : AbelianQuotient.zetaGammaFactor K = fun z : ℂ =>
      (((|NumberField.discr K| : ℤ)) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ NumberField.InfinitePlace.nrComplexPlaces K := by
    funext z; rfl
  rw [he]
  exact (h1.mul ((differentiableAt_Gammaℝ_of_re_pos hs).pow _)).mul
    ((differentiableAt_Gammaℂ_of_re_pos hs).pow _)

/-- By GRH (upstream axiom), `New.entireRayHeckeL K χ` is not the junk value `0`, hence it is an
entire Hecke `L`-function of `χ`. -/
lemma isEntireRayHeckeL_entireRayHeckeL [NumberField.IsTotallyReal K]
    (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) := by
  by_cases h : ∃ L : ℂ → ℂ, New.IsEntireRayHeckeL K χ L
  · have he : New.entireRayHeckeL K χ = h.choose := by
      simp only [New.entireRayHeckeL, h, ↓reduceDIte]
    rw [he]; exact h.choose_spec
  · exfalso
    have he : New.entireRayHeckeL K χ = 0 := by
      simp only [New.entireRayHeckeL, h, ↓reduceDIte]
    have h1 := LiteratureERH.totallyReal_uniformSign K (m := ⊤) top_ne_bot χ (Or.inl hχ)
      (ρ := 1) (by norm_num)
    rw [he] at h1
    exact h1 rfl

/-- **Interface T2**: GRH for the completed function, from the upstream axiom. -/
theorem completedLZeros : CompletedLZeros K := by
  intro _ χ hχ Λ hΛ
  have hL := isEntireRayHeckeL_entireRayHeckeL K χ hχ
  have hnz : ∀ ρ : ℂ, 1 / 2 < ρ.re → New.entireRayHeckeL K χ ρ ≠ 0 := fun ρ hρ =>
    LiteratureERH.totallyReal_uniformSign K (m := ⊤) top_ne_bot χ (Or.inl hχ) hρ
  have hEq : ∀ s : ℂ, 0 < s.re → Λ s = (if χ.IsPrincipal then s else 1) *
      AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
    have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hf : AnalyticOnNhd ℂ Λ {s : ℂ | 0 < s.re} :=
      hΛ.differentiable.differentiableOn.analyticOnNhd hU
    have hg : AnalyticOnNhd ℂ (fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s) {s : ℂ | 0 < s.re} := by
      refine DifferentiableOn.analyticOnNhd ?_ hU
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      have hp : DifferentiableAt ℂ (fun s : ℂ => if χ.IsPrincipal then s else 1) s := by
        by_cases hpr : χ.IsPrincipal
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_id
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_const _
      exact (hp.mul (differentiableAt_zetaGammaFactor K hs)).mul (hL.1 s)
    have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
    have hev : Λ =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
      have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with s hs
      rw [hΛ.eq_series s hs, hL.2 s hs]
      split_ifs <;> ring
    exact fun s hs => hf.eqOn_of_preconnected_of_eventuallyEq hg
      (convex_halfSpace_re_gt 0).isPreconnected h2 hev hs
  have hpos : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0 := by
    intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [hEq s hs0]
    refine mul_ne_zero (mul_ne_zero ?_ (zetaGammaFactor_ne_zero K hs0)) (hnz s hs)
    split_ifs
    · intro h0; rw [h0] at hs0; simp at hs0
    · exact one_ne_zero
  refine ⟨hL, hEq, ?_⟩
  intro s hs
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨W, -, hfe⟩ := hΛ.functional_equation
    have h1 : Λ (1 - conj s) ≠ 0 := hpos _ (by simp; linarith)
    intro h0
    have h2 := hfe s
    rw [h0, mul_zero] at h2
    exact h1 ((map_eq_zero _).mp h2)
  · exact hpos s h

end

end Bach

#print axioms Bach.completedLZeros
