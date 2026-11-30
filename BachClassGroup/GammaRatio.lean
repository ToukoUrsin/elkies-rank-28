/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# T4a: boundedness of the ratio `Γ_ℝ(s-δ)/Γ_ℝ(s+δ)` on `Re s ≥ 1/2`

`Γ_ℝ(s-δ)/Γ_ℝ(s+δ) = π^δ Γ(u)/Γ(u+δ)` with `u = (s-δ)/2`, and
`Γ(u)/Γ(u+δ) = B(u,δ)/Γ(δ)`, where `|B(u,δ)| ≤ ∫₀¹ t^{x₀-1}(1-t)^{δ-1} dt` as soon as
`Re u ≥ x₀ > 0`.
-/

open Complex MeasureTheory Set

namespace Bach

/-- Uniform bound for the Beta integral on a right half-plane `Re u ≥ x₀ > 0`. -/
lemma norm_betaIntegral_le {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ : 0 < δ) {u : ℂ} (hu : x₀ ≤ u.re) :
    ‖Complex.betaIntegral u δ‖ ≤
      ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ ((x₀ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖ := by
  have hgint : IntervalIntegrable
      (fun t : ℝ => ‖(t : ℂ) ^ ((x₀ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖) volume 0 1 :=
    (Complex.betaIntegral_convergent (u := (x₀ : ℂ)) (v := (δ : ℂ))
      (by simpa using hx₀) (by simpa using hδ)).norm
  unfold Complex.betaIntegral
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hgint
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_
  simp only [sub_re, ofReal_re, one_re]
  linarith

/-- `Γ(u)/Γ(u+δ) = B(u,δ)/Γ(δ)` for `Re u > 0`, `δ > 0`. -/
lemma Gamma_div_Gamma_add {u : ℂ} {δ : ℝ} (hu : 0 < u.re) (hδ : 0 < δ) :
    Complex.Gamma u / Complex.Gamma (u + δ) =
      Complex.betaIntegral u δ / Complex.Gamma δ := by
  have hδre : 0 < (δ : ℂ).re := by simpa using hδ
  have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hδre
  have hne : Complex.Gamma (u + δ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, ofReal_re]; linarith)
  have hneδ : Complex.Gamma (δ : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hδre
  rw [div_eq_div_iff hne hneδ, hmul]
  ring

/-- `Γ_ℝ(s-δ)/Γ_ℝ(s+δ) = π^δ Γ(u)/Γ(u+δ)`, `u = (s-δ)/2`. -/
lemma Gammaℝ_ratio (s : ℂ) (δ : ℝ) :
    Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ) =
      (Real.pi : ℂ) ^ (δ : ℂ) *
        (Complex.Gamma ((s - δ) / 2) / Complex.Gamma ((s - δ) / 2 + δ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : (s + δ) / 2 = (s - δ) / 2 + δ := by ring
  have e3 : (Real.pi : ℂ) ^ (-(s - δ) / 2) =
      (Real.pi : ℂ) ^ (δ : ℂ) * (Real.pi : ℂ) ^ (-(s + δ) / 2) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1
    ring
  have hne : (Real.pi : ℂ) ^ (-(s + δ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi]
    exact Complex.exp_ne_zero _
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, e3, e1, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ hne]

/-- **Interface T4a**: `Γ_ℝ(s-δ)/Γ_ℝ(s+δ)` is bounded on `Re s ≥ 1/2` for `0 < δ < 1/2`. -/
theorem gammaRatioBound : GammaRatioBound := by
  intro δ hδ hδ2
  have hx₀ : 0 < (1 / 2 - δ) / 2 := by linarith
  refine ⟨Real.pi ^ δ * ((∫ t in (0 : ℝ)..1,
      ‖(t : ℂ) ^ ((((1 / 2 - δ) / 2 : ℝ) : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖) /
        ‖Complex.Gamma δ‖), fun s hs => ?_⟩
  have hure : (1 / 2 - δ) / 2 ≤ ((s - δ) / 2).re := by
    have h : ((s - δ) / 2).re = (s.re - δ) / 2 := by simp
    rw [h]
    linarith
  rw [Gammaℝ_ratio, Gamma_div_Gamma_add (lt_of_lt_of_le hx₀ hure) hδ, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.ofReal_re]
  gcongr
  exact norm_betaIntegral_le hx₀ hδ hure

end Bach

#print axioms Bach.gammaRatioBound
