/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces
import DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin
import DedekindZetaZeroFree.Theta.Inversion.MixedPairConstantTermSelfDuality

/-!
# Twisted theta pairs (step T1A)

For a coefficient function `a` on the class group we build the `WeakFEPair`
`f = α ∑_C a(C) θ_C`, `g = α ∑_C a(C) θ*_C` and compute the Mellin transforms of `f - f₀` and
`g - g₀` on `Re s > 1`.
-/

noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta DedekindZetaZeroFree.Hecke
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach.ThetaA

variable (K : Type) [Field K] [NumberField K]

/-- The theta function attached to the class `C` (DZ normalisation). -/
abbrev thetaC (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  mixedAngularAverage K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t

/-- The dual theta function attached to the class `C`. -/
abbrev thetaD (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  mixedNegAngularAverage K
    (traceDualIdealUnit K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t

theorem twisted_primal_integrable (a : ClassGroup (𝓞 K) → ℂ) :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact ((locallyIntegrableOn_mixedAngularAverage K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
      hs hsc).const_mul (a C)

theorem twisted_dual_integrable (a : ClassGroup (𝓞 K) → ℂ) :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact ((locallyIntegrableOn_mixedNegAngularAverage K
    (traceDualIdealUnit K
      (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
        hs hsc).const_mul (a C)

/-- The theta pair twisted by a coefficient function on the class group. -/
def twistedPair (a : ClassGroup (𝓞 K) → ℂ) : WeakFEPair ℂ where
  f := fun t ↦ (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t
  g := fun t ↦ (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t
  k := 1
  ε := 1
  f₀ := (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C
  g₀ := (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C
  hk := by norm_num
  hε := by norm_num
  hf_int := twisted_primal_integrable K a
  hg_int := twisted_dual_integrable K a
  h_feq := by
    intro x hx
    simp only [Real.rpow_one, one_mul, smul_eq_mul]
    simp_rw [thetaC, thetaD, mixedAngularAverage_poisson K _ x hx]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  hf_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ (mixedAngularAverage_isBigO_rpow K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r).const_mul_left
          (a C))).const_mul_left (alpha K : ℂ)
    refine h.congr_left (fun t ↦ ?_)
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_one]
  hg_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ (mixedNegAngularAverage_isBigO_rpow K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r).const_mul_left
            (a C))).const_mul_left (alpha K : ℂ)
    refine h.congr_left (fun t ↦ ?_)
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_one]

@[simp] theorem twistedPair_k (a : ClassGroup (𝓞 K) → ℂ) : (twistedPair K a).k = 1 := rfl
@[simp] theorem twistedPair_ε (a : ClassGroup (𝓞 K) → ℂ) : (twistedPair K a).ε = 1 := rfl
theorem twistedPair_f₀ (a : ClassGroup (𝓞 K) → ℂ) :
    (twistedPair K a).f₀ = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C := rfl
theorem twistedPair_g₀ (a : ClassGroup (𝓞 K) → ℂ) :
    (twistedPair K a).g₀ = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C := rfl

theorem hasMellin_finset_sum' {s : ℂ} {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℂ) (m : ι → ℂ)
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  induction t using Finset.induction with
  | empty =>
      constructor
      · show MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0)
        simp
      · simp [mellin]
  | insert a t ha ih =>
      have hfa := h a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hft
      have hadd := hasMellin_add hfa.1 ih'.1
      rw [hfa.2, ih'.2] at hadd
      convert hadd using 2
      · exact Finset.sum_insert ha
      · exact Finset.sum_insert ha

theorem hasMellin_congr_Ioi {f g : ℝ → ℂ} {s m : ℂ} (h : Set.EqOn f g (Set.Ioi 0))
    (hf : HasMellin f s m) : HasMellin g s m := by
  have h' : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t)
      (Set.Ioi 0) := fun t ht ↦ by simp only [h ht]
  refine ⟨MeasureTheory.IntegrableOn.congr_fun hf.1 h' measurableSet_Ioi, ?_⟩
  rw [← hf.2]
  exact (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h').symm

/-- Mellin transform of `f - f₀` for the twisted pair. -/
theorem hasMellin_twisted_f (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (twistedPair K a).f t - (twistedPair K a).f₀) s
      (zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have hfun : (fun t : ℝ ↦ (twistedPair K a).f t - (twistedPair K a).f₀) =
      (fun t => ∑ C : ClassGroup (𝓞 K), a C • ((alpha K : ℂ) * (thetaC K C t - 1))) := by
    funext t
    change (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t -
      (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C = _
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hfun]
  have h := hasMellin_finset_sum' (Finset.univ : Finset (ClassGroup (𝓞 K)))
    (fun C t => a C • ((alpha K : ℂ) * (thetaC K C t - 1)))
    (fun C => a C • (zetaGammaFactor K s * partialDedekindZeta K C s))
    (fun C _ => by
      have h1 := hasMellin_classTheta K C hs
      have h2 := hasMellin_const_smul h1.1 (a C)
      rw [h1.2] at h2
      exact h2)
  convert h using 1
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

theorem thetaD_eq (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    thetaD K C t = thetaC K (principalTraceDualClassEquiv K C) t := by
  unfold thetaD thetaC
  rw [mixedNegAngularAverage_eq_mixedAngularAverage K _ t ht]
  exact mixedAngularAverage_class_invariant K _ _
    (mk_traceDual_inverseClassIdealRepresentative K C) t ht

theorem twistedPair_f_apply (a : ClassGroup (𝓞 K) → ℂ) (t : ℝ) :
    (twistedPair K a).f t = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t := rfl
theorem twistedPair_g_apply (a : ClassGroup (𝓞 K) → ℂ) (t : ℝ) :
    (twistedPair K a).g t = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t := rfl

theorem traceDual_invol (C : ClassGroup (𝓞 K)) :
    (principalTraceDualClass K)⁻¹ * ((principalTraceDualClass K)⁻¹ * C⁻¹)⁻¹ = C := by
  rw [mul_inv_rev, inv_inv, inv_inv, mul_comm C, inv_mul_cancel_left]

theorem sum_thetaD (a : ClassGroup (𝓞 K) → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t =
      ∑ C : ClassGroup (𝓞 K), a ((principalTraceDualClass K)⁻¹ * C⁻¹) * thetaC K C t := by
  rw [← (principalTraceDualClassEquiv K).sum_comp
    (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹) * thetaC K C t)]
  apply Finset.sum_congr rfl
  intro C _
  rw [thetaD_eq K C ht]
  simp only [principalTraceDualClassEquiv_apply, traceDual_invol]

theorem sum_traceDual (a : ClassGroup (𝓞 K) → ℂ) :
    ∑ C : ClassGroup (𝓞 K), a C =
      ∑ C : ClassGroup (𝓞 K), a ((principalTraceDualClass K)⁻¹ * C⁻¹) := by
  rw [← (principalTraceDualClassEquiv K).sum_comp
    (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹))]
  apply Finset.sum_congr rfl
  intro C _
  simp only [principalTraceDualClassEquiv_apply, traceDual_invol]

/-- Mellin transform of `g - g₀` for the twisted pair. -/
theorem hasMellin_twisted_g (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (twistedPair K a).g t - (twistedPair K a).g₀) s
      (zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K),
        a ((principalTraceDualClass K)⁻¹ * C⁻¹) * partialDedekindZeta K C s) := by
  have h := hasMellin_twisted_f K (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹)) hs
  refine hasMellin_congr_Ioi ?_ h
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  simp only [twistedPair_f_apply, twistedPair_g_apply, twistedPair_f₀, twistedPair_g₀]
  rw [sum_thetaD K a ht', ← sum_traceDual K a]

/-- The value of `Λ` for the twisted pair on `Re s > 1`. -/
theorem twistedPair_Λ (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    (twistedPair K a).Λ s =
      zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s := by
  have h1 := (twistedPair K a).hasMellin (s := s) (by simpa using hs)
  exact h1.2.symm.trans (hasMellin_twisted_f K a hs).2

/-- The value of the dual `Λ` for the twisted pair on `Re s > 1`. -/
theorem twistedPair_symm_Λ (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    (twistedPair K a).symm.Λ s =
      zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K),
        a ((principalTraceDualClass K)⁻¹ * C⁻¹) * partialDedekindZeta K C s := by
  have h1 := (twistedPair K a).symm.hasMellin (s := s) (by simpa using hs)
  exact h1.2.symm.trans (hasMellin_twisted_g K a hs).2

end Bach.ThetaA
