/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.ExplicitFormulaB.Pieces

/-!
# Interface T7: the explicit formula with kernel `1/(s+a)²`

Proof by Laplace-transform uniqueness.  Both sides of the formula are functions of `u ≥ 0`,
continuous on `(0, ∞)`, whose (absolutely convergent) Laplace transforms agree on `Re s > 1`:

* `∫₀^∞ A(u) e^{-su} du = (∑ c(n) n^{-s}) / (s+a)²` (`Bach.EFB.hasLap_Afun`),
* `∫₀^∞ kern a w u e^{-su} du = 1/((s-w)(s+a)²)` (`Bach.EFB.hasLap_kern`),
* `∫₀^∞ (∑ m(ρ) kernReg a ρ u) e^{-su} du = (S(s) - S(1+a))/(s+a)²` (`Bach.EFB.hasLap_Zfun`),
* `∫₀^∞ u e^{-au} e^{-su} du = 1/(s+a)²` (`Bach.EFB.hasLap_mul_exp`).

Lerch's lemma (`Bach.EFB.lerch`, by Fourier inversion) on the line `Re s = 2` then gives
equality for `u > 0`; at `u = 0` both sides vanish.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Bach

open EFB

/-- **Interface T7**: the explicit formula with kernel `1/(s+a)²`. -/
theorem explicitFormulaB : ExplicitFormula := by
  intro a c m₁ m₂ S₁ S₂ ha hc hm₁ hm₂ hs₁ hs₂ hS₁ hS₂ hL u hu
  refine ⟨summable_kernReg ha hm₁ hs₁ hu, summable_kernReg ha hm₂ hs₂ hu, ?_⟩
  rcases hu.eq_or_lt with rfl | hu'
  · simp [kern, kernReg]
  · let R : ℝ → ℂ := fun v => kern a 0 v + kern a 1 v - Zfun a m₁ v + Zfun a m₂ v +
      (S₂ (1 + a) - S₁ (1 + a)) * ((v : ℂ) * cexp (-((a : ℂ) * v)))
    have hlap : ∀ s : ℂ, 1 < s.re → HasLap (fun v => Afun a c v - R v) s 0 := by
      intro s hs
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0] at hs
        simp at hs
        linarith
      have hs1 : s - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hsa : s + a ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have h1a : (1 : ℂ) + a ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hA := hasLap_Afun ha (by linarith) (hc s hs)
      have hk0 := hasLap_kern (a := a) (w := 0) (s := s) (by simpa using ha.ne')
        (by simpa using (by linarith : (0:ℝ) < s.re)) (by linarith)
      have hk1 := hasLap_kern (a := a) (w := 1) (s := s) h1a (by simpa using hs) (by linarith)
      have hZ1 := hasLap_Zfun ha hm₁ hs₁ hs (hS₁ s hs)
      have hZ2 := hasLap_Zfun ha hm₂ hs₂ hs (hS₂ s hs)
      have hU := (hasLap_mul_exp (a := a) (s := s) (by linarith)).const_mul
        (S₂ (1 + a) - S₁ (1 + a))
      have h := hA.sub ((((hk0.add hk1).sub hZ1).add hZ2).add hU)
      refine h.congr_val ?_
      rw [hL s hs, sub_zero]
      field_simp
      ring
    have hcont : ContinuousOn (fun v => Afun a c v - R v) (Ioi 0) := by
      have hR : ContinuousOn R (Ioi 0) :=
        ((((continuous_kern a 0).add (continuous_kern a 1)).continuousOn.sub
          (continuousOn_Zfun ha hm₁ hs₁)).add (continuousOn_Zfun ha hm₂ hs₂)).add
          (Continuous.continuousOn (by fun_prop))
      exact (continuous_Afun ha c).continuousOn.sub hR
    have hzero := lerch (σ := 2) hcont
      (fun t => hlap _ (by norm_num [Complex.add_re, Complex.mul_re])) u hu'
    have hAR : Afun a c u = R u := sub_eq_zero.mp hzero
    have hcast : ((u * Real.exp (-(a * u)) : ℝ) : ℂ) = (u : ℂ) * cexp (-((a : ℂ) * u)) := by
      simp
    rw [← Afun_eq ha c u, hAR, hcast]
    rfl

end Bach

#print axioms Bach.explicitFormulaB
