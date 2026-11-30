/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces
import BachClassGroup.ThetaA.Pair
import BachClassGroup.ThetaA.Series

/-!
# Hecke's functional equation for class-group `L`-functions (step T1A)

Main result: `Bach.thetaPackageA : ThetaPackage K` for every number field `K`: for every even
character `χ` of modulus `⊤` there is an entire completed `L`-function with functional equation.
Also `Bach.evenCharFactorsA : EvenCharFactors K`.
-/

noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta DedekindZetaZeroFree.Hecke
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

/-- An even character of modulus `⊤` factors through the class group. -/
theorem evenCharFactorsA : EvenCharFactors K := by
  intro χ hχ
  have hspan : ∀ α : 𝓞 K, α ≠ 0 → χ.toFun (Ideal.span {α}) = 1 :=
    fun α hα ↦ hχ α hα Submodule.mem_top
  have hne : ∀ I : (Ideal (𝓞 K))⁰, χ.toFun (I : Ideal (𝓞 K)) ≠ 0 := by
    intro I h
    rcases (χ.eq_zero_iff' _).mp h with h0 | h0
    · exact (mem_nonZeroDivisors_iff_ne_zero.mp I.2) h0
    · exact h0 (by simp)
  have hwd : ∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = ClassGroup.mk0 J →
      χ.toFun (I : Ideal (𝓞 K)) = χ.toFun (J : Ideal (𝓞 K)) := by
    intro I J h
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    have h2 := congrArg χ.toFun hxy
    rw [χ.map_mul', χ.map_mul', hspan x hx, hspan y hy, one_mul, one_mul] at h2
    exact h2
  have hspec : ∀ C : ClassGroup (𝓞 K),
      ClassGroup.mk0 (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C)) = C :=
    fun C ↦ Classical.choose_spec (ClassGroup.mk0_surjective (R := 𝓞 K) C)
  let ψ₀ : ClassGroup (𝓞 K) →* ℂ :=
    { toFun := fun C ↦ χ.toFun
        ((Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C) : (Ideal (𝓞 K))⁰) :
          Ideal (𝓞 K))
      map_one' := by
        have h1 := hwd (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) 1)) 1
          (by rw [hspec, map_one])
        rw [h1, Submonoid.coe_one, Ideal.one_eq_top]
        exact χ.map_top'
      map_mul' := by
        intro C D
        have h1 := hwd (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) (C * D)))
          (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C) *
            Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) D))
          (by rw [hspec, map_mul, hspec, hspec])
        rw [h1, Submonoid.coe_mul]
        exact χ.map_mul' _ _ }
  refine ⟨ψ₀.toHomUnits, fun I ↦ ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  exact (hwd _ I (hspec _)).symm

namespace ThetaA

/-- Abstract core: from `M(1-s) = N(s)` and `conj M(conj s) = c N(s)` on `Re s > 1` we get the
functional equation `conj M(1 - conj s) = c M(s)`. -/
theorem conj_symm_of_core {M N : ℂ → ℂ} (hM : Differentiable ℂ M) (hN : Differentiable ℂ N)
    (hFE : ∀ s, M (1 - s) = N s) {c : ℂ}
    (hc : ∀ s : ℂ, 1 < s.re → conj (M (conj s)) = c * N s) :
    ∀ s, conj (M (1 - conj s)) = c * M s := by
  have hM' : Differentiable ℂ (conj ∘ M ∘ conj) := fun z ↦ by
    have h := (hM (conj z)).conj_conj
    rwa [Complex.conj_conj] at h
  have hcN : Differentiable ℂ (fun s ↦ c * N s) := hN.const_mul c
  have heq : (conj ∘ M ∘ conj) = fun s ↦ c * N s := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hM')
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hcN)
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds h2] with s hs
    exact hc s hs
  intro s
  have h1 := congrFun heq (1 - s)
  simp only [Function.comp_apply, map_sub, map_one] at h1
  rw [h1, ← hFE (1 - s), sub_sub_cancel]

theorem poleCleared_eq (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1) {s : ℂ}
    (h0 : s ≠ 0) (h1 : s ≠ 1) :
    s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀ = s * (s - 1) * P.Λ s := by
  rw [P.Λ₀_eq s, hk, hε]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  simp only [smul_eq_mul, Complex.ofReal_one]
  field_simp
  ring

theorem poleCleared_FE (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1) (s : ℂ) :
    (1 - s) * ((1 - s) - 1) * P.Λ₀ (1 - s) - ((1 - s) - 1) * P.f₀ + (1 - s) * P.g₀ =
      s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀ := by
  have h := P.functional_equation₀ s
  rw [hk, hε, one_smul, Complex.ofReal_one] at h
  rw [h]
  ring

theorem norm_char_eq_one (ψ : ClassGroup (𝓞 K) →* ℂˣ) (C : ClassGroup (𝓞 K)) :
    ‖(ψ C : ℂ)‖ = 1 := by
  have h : (ψ C) ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : (ψ C : ℂ) ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Fintype.card_ne_zero

/-- Assembly: an entire `M` with the right Dirichlet series and dual is a completed `L`-function. -/
theorem isCompletedL_of (χ : RayClassCharacter K ⊤) (ψ : ClassGroup (𝓞 K) →* ℂˣ)
    (hψ : ∀ I : (Ideal (𝓞 K))⁰, χ (I : Ideal (𝓞 K)) = (ψ (ClassGroup.mk0 I) : ℂ))
    (q : ℂ → ℂ) (hq : ∀ s, conj (q (conj s)) = q s)
    (hqχ : ∀ s, q s = if χ.IsPrincipal then s * (s - 1) else 1)
    {M N : ℂ → ℂ} (hM : Differentiable ℂ M) (hN : Differentiable ℂ N)
    (hFE : ∀ s, M (1 - s) = N s)
    (hMs : ∀ s : ℂ, 1 < s.re → M s = q s * (zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s))
    (hNs : ∀ s : ℂ, 1 < s.re → N s = q s * (zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) *
        partialDedekindZeta K C s)) :
    IsCompletedL K χ M where
  differentiable := hM
  functional_equation := by
    refine ⟨(ψ (principalTraceDualClass K) : ℂ), norm_char_eq_one K ψ _, ?_⟩
    apply conj_symm_of_core hM hN hFE
    intro s hs
    have hs' : 1 < (conj s).re := by rwa [Complex.conj_re]
    have hterm : ∀ C : ClassGroup (𝓞 K), conj (ψ C : ℂ) =
        (ψ (principalTraceDualClass K) : ℂ) * (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) := by
      intro C
      rw [map_mul, map_inv, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, ← Complex.inv_eq_conj (norm_char_eq_one K ψ C),
        mul_inv_cancel_left₀ (Units.ne_zero _)]
    rw [hMs (conj s) hs', hNs s hs]
    simp only [map_mul, map_sum, hq, zetaGammaFactor_conj, partialDedekindZeta_conj, hterm]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  eq_series := by
    intro s hs
    have h0 : χ.toFun ⊥ = 0 := (χ.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    have hsum := hasSum_ideal_twist K (fun C ↦ (ψ C : ℂ)) χ.toFun h0 hψ hs
    rw [hMs s hs, hqχ s]
    have ht : ∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-s) =
        ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s := hsum.tsum_eq
    rw [ht]
    ring

end ThetaA

open ThetaA

/-- **Interface T1**: Hecke's theorem for class-group characters, via the DZ theta functions. -/
theorem thetaPackageA : ThetaPackage K := by
  intro χ hχ
  obtain ⟨ψ, hψ⟩ := evenCharFactorsA K χ hχ
  obtain ⟨P, hP⟩ : ∃ P : WeakFEPair ℂ, P = twistedPair K (fun C ↦ (ψ C : ℂ)) := ⟨_, rfl⟩
  have hk : P.k = 1 := by rw [hP]; rfl
  have hε : P.ε = 1 := by rw [hP]; rfl
  have hk' : P.symm.k = 1 := hk
  have hε' : P.symm.ε = 1 := by rw [WeakFEPair.symm_ε, hε, inv_one]
  have hΛ : ∀ s : ℂ, 1 < s.re → P.Λ s = zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s := by
    intro s hs
    rw [hP]
    exact twistedPair_Λ K _ hs
  have hΛ' : ∀ s : ℂ, 1 < s.re → P.symm.Λ s = zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) *
        partialDedekindZeta K C s := by
    intro s hs
    rw [hP]
    exact twistedPair_symm_Λ K _ hs
  have hne : ∀ s : ℂ, 1 < s.re → s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    constructor
    · rintro rfl
      simp at hs
      linarith
    · rintro rfl
      simp at hs
  by_cases hp : χ.IsPrincipal
  · refine ⟨fun s ↦ s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀, ?_⟩
    refine isCompletedL_of K χ ψ hψ (fun s ↦ s * (s - 1)) ?_ ?_
      (N := fun s ↦ s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀) ?_ ?_ ?_ ?_ ?_
    · intro s
      simp only [map_mul, map_sub, map_one, Complex.conj_conj]
    · intro s
      rw [ite_eq_left hp]
    · exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        P.differentiable_Λ₀).sub ((differentiable_id.sub_const 1).mul_const _)).add
          (differentiable_id.mul_const _)
    · exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        P.symm.differentiable_Λ₀).sub ((differentiable_id.sub_const 1).mul_const _)).add
          (differentiable_id.mul_const _)
    · intro s
      exact poleCleared_FE P hk hε s
    · intro s hs
      show s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀ = s * (s - 1) * _
      rw [poleCleared_eq P hk hε (hne s hs).1 (hne s hs).2, hΛ s hs]
    · intro s hs
      have h := poleCleared_eq P.symm hk' hε' (hne s hs).1 (hne s hs).2
      rw [WeakFEPair.symm_f₀, WeakFEPair.symm_g₀] at h
      show s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀ = s * (s - 1) * _
      rw [h, hΛ' s hs]
  · -- non-principal: the constant terms vanish
    have hex : ∃ C₀ : ClassGroup (𝓞 K), (ψ C₀ : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hp
      intro I hI _
      have h := hψ ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
      rw [hall] at h
      exact h
    obtain ⟨C₀, hC₀⟩ := hex
    have hsum : ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
      have e := Equiv.sum_comp (Equiv.mulLeft C₀) (fun C ↦ (ψ C : ℂ))
      have h1 : (ψ C₀ : ℂ) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) =
          ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) := by
        rw [Finset.mul_sum, ← e]
        apply Finset.sum_congr rfl
        intro C _
        rw [Equiv.coe_mulLeft, map_mul, Units.val_mul]
      have h2 : ((ψ C₀ : ℂ) - 1) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
        rw [sub_mul, one_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hC₀)
    have hf0 : P.f₀ = 0 := by
      rw [hP, twistedPair_f₀, hsum, mul_zero]
    have hg0 : P.g₀ = 0 := by
      rw [hP, twistedPair_g₀, hsum, mul_zero]
    have hΛ₀ : ∀ s, P.Λ₀ s = P.Λ s := by
      intro s
      rw [P.Λ₀_eq s, hf0, hg0, smul_zero, smul_zero, add_zero, add_zero]
    have hΛ₀' : ∀ s, P.symm.Λ₀ s = P.symm.Λ s := by
      intro s
      rw [P.symm.Λ₀_eq s, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀, hf0, hg0, smul_zero, smul_zero,
        add_zero, add_zero]
    refine ⟨P.Λ₀, ?_⟩
    refine isCompletedL_of K χ ψ hψ (fun _ ↦ 1) ?_ ?_ (N := P.symm.Λ₀) ?_ ?_ ?_ ?_ ?_
    · intro s
      simp only [map_one]
    · intro s
      rw [ite_eq_right hp]
    · exact P.differentiable_Λ₀
    · exact P.symm.differentiable_Λ₀
    · intro s
      have h := P.functional_equation₀ s
      rw [hk, hε, one_smul, Complex.ofReal_one] at h
      exact h
    · intro s hs
      rw [hΛ₀ s, hΛ s hs, one_mul]
    · intro s hs
      rw [hΛ₀' s, hΛ' s hs, one_mul]

end Bach

#print axioms Bach.thetaPackageA
#print axioms Bach.evenCharFactorsA
