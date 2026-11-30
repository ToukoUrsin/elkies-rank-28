/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces
import DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassConeSeries

/-!
# Twisted class sums as Dirichlet series over ideals, and conjugation lemmas (step T1A)
-/

noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach.ThetaA

variable (K : Type) [Field K] [NumberField K]

theorem hasSum_class_twist (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦
        a (ClassGroup.mk0 I) * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have h : ∀ C ∈ (Finset.univ : Finset (ClassGroup (𝓞 K))),
      HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ if ClassGroup.mk0 I = C then
        a C * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) else 0)
        (a C * partialDedekindZeta K C s) := by
    intro C _
    have h1 := (hasSum_inverseIdealClass_inverseNormPower K C hs).mul_left (a C)
    have hz : ∀ I ∉ Set.range (Subtype.val : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} → _),
        (fun I : (Ideal (𝓞 K))⁰ ↦ if ClassGroup.mk0 I = C then
          a C * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) else 0) I = 0 := by
      intro I hI
      have hne : ¬ ClassGroup.mk0 I = C := fun hC ↦ hI ⟨⟨I, hC⟩, rfl⟩
      exact ite_eq_right hne
    refine (Function.Injective.hasSum_iff Subtype.val_injective hz).mp ?_
    convert h1 using 1
    funext I
    exact ite_eq_left I.2
  convert hasSum_sum h using 1
  funext I
  symm
  rw [Finset.sum_eq_single (ClassGroup.mk0 I)]
  · rw [ite_eq_left rfl]
  · intro C _ hC
    rw [ite_eq_right (Ne.symm hC)]
  · intro hI
    exact absurd (Finset.mem_univ _) hI

theorem hasSum_ideal_twist (a : ClassGroup (𝓞 K) → ℂ) (χ : Ideal (𝓞 K) → ℂ) (hχ0 : χ ⊥ = 0)
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, χ (I : Ideal (𝓞 K)) = a (ClassGroup.mk0 I))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * (I.absNorm : ℂ) ^ (-s))
      (∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have h := hasSum_class_twist K a hs
  have hz : ∀ I ∉ Set.range (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)),
      (fun I : Ideal (𝓞 K) ↦ χ I * (I.absNorm : ℂ) ^ (-s)) I = 0 := by
    intro I hI
    have hbot : I = ⊥ := by
      by_contra h0
      exact hI ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩, rfl⟩
    subst hbot
    show χ ⊥ * _ = 0
    rw [hχ0, zero_mul]
  refine (Function.Injective.hasSum_iff Subtype.val_injective hz).mp ?_
  convert h using 1
  funext I
  show χ (I : Ideal (𝓞 K)) * _ = _
  rw [hχ I]

theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ (conj s)) = (n : ℂ) ^ s := by
  have h := Complex.cpow_conj (n : ℂ) (conj s)
    (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_conj, Complex.conj_natCast] at h
  exact h.symm

theorem partialDedekindZeta_conj (C : ClassGroup (𝓞 K)) (s : ℂ) :
    conj (partialDedekindZeta K C (conj s)) = partialDedekindZeta K C s := by
  unfold partialDedekindZeta LSeries
  refine (Complex.conj_tsum _).trans (tsum_congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, Complex.conj_natCast,
      natCast_cpow_conj]

theorem zetaGammaFactor_conj (s : ℂ) :
    conj (zetaGammaFactor K (conj s)) = zetaGammaFactor K s := by
  unfold zetaGammaFactor
  have hd : ((|NumberField.discr K| : ℤ) : ℂ) = ((|NumberField.discr K|.toNat : ℕ) : ℂ) := by
    have h : (|NumberField.discr K| : ℤ) = ((|NumberField.discr K|.toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (abs_nonneg _)).symm
    calc ((|NumberField.discr K| : ℤ) : ℂ)
        = (((|NumberField.discr K|.toNat : ℕ) : ℤ) : ℂ) := congrArg _ h
      _ = _ := Int.cast_natCast _
  have h2 : conj s / 2 = conj (s / 2) := by rw [map_div₀, Complex.conj_ofNat]
  rw [hd, h2]
  simp only [map_mul, map_pow, Complex.Gammaℝ_conj, Complex.Gammaℂ_conj, Complex.conj_conj,
    natCast_cpow_conj]

end Bach.ThetaA
