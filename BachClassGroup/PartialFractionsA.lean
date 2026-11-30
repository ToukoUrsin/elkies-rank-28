/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.PartialFractionsA.Global

/-!
# Step T3bA: partial fractions of ξ'/ξ from positivity (Hadamard-type theorem)

Main result: Bach.partialFractionsThmA : AffineLemma → PartialFractionsThm.
-/

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach

theorem partialFractionsThmA (hA : AffineLemma) : PartialFractionsThm := by
  intro ξ hξ hpos
  obtain ⟨α, β, hα, hG⟩ := hA (PFA.GG ξ) (PFA.GG_differentiable hξ hpos)
    (fun s hs => PFA.re_GG_nonneg hξ hpos hs) (fun s hs => PFA.re_GG_nonpos hξ hpos hs)
  have hα0 : α = 0 := PFA.alpha_zero hξ hpos hα hG
  have key : ∀ s : ℂ, 1 / 2 < s.re → logDeriv ξ s = β * I + PFA.Phi ξ s := by
    intro s hs
    have h1 := PFA.GG_eq hξ hpos (hξ.ne_zero s hs.ne')
    rw [hG s, hα0, PFA.HH, Complex.ofReal_zero, zero_mul, zero_add] at h1
    rw [h1]
    ring
  refine ⟨fun s hs => ?_, fun s s₁ hs hs₁ => ?_⟩
  · have h := PFA.hasSum_re_Phi hξ hpos s
    have e : (logDeriv ξ s).re = (PFA.Phi ξ s).re := by
      rw [key s hs, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add]
    rw [e]
    exact h
  · have h1 := (PFA.term_summable hξ hpos s).hasSum
    have h2 := (PFA.term_summable hξ hpos s₁).hasSum
    have h3 := h1.sub h2
    have e1 : (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℂ) * (1 / (s - ρ) - 1 / (s₁ - ρ))) =
        fun ρ => PFA.term ξ s ρ - PFA.term ξ s₁ ρ := by
      ext ρ
      simp only [PFA.term]
      ring
    have e2 : logDeriv ξ s - logDeriv ξ s₁ =
        (∑' ρ, PFA.term ξ s ρ) - ∑' ρ, PFA.term ξ s₁ ρ := by
      rw [key s hs, key s₁ hs₁, PFA.Phi, PFA.Phi]
      ring
    rw [e1, e2]
    exact h3

end Bach

#print axioms Bach.partialFractionsThmA
