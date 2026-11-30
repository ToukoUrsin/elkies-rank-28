/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

ADAPTED MATERIAL.  The transfer lemmas in this file follow the pattern of EllipticCurves/RankExample.lean
and of the proof of `WeierstrassCurve.Affine.two_mul_card_selmerGroup₂_le` in
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
Changes made here, November 2026: rewritten for the cubic field of the Elkies curve.
-/
/-
Elkies' rank-28 curve: the everywhere unramified norm-one square
classes of the cubic field `K = ℚ[X]/(g)`:
`#(A(∅,2) ∩ ker N) ≤ 4 * #Cl(𝓞 K)[2]`.

Built on Michael Stoll's 2-descent library (`EllipticCurves/`, Apache-2.0); the transfer
lemmas follow the pattern of `EllipticCurves/RankExample.lean` and of the proof of
`WeierstrassCurve.Affine.two_mul_card_selmerGroup₂_le` there.
-/
import Mathlib
import EllipticCurves.SelmerGroup
import Elkies28.Defs

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

/-! ### The fundamental exact sequence for `K(∅, n)`, as a cardinality bound -/

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The class group of the ring of `∅`-integers is the class group of `R`. -/
noncomputable def classGroupEmptyIntegerEquiv :
    ClassGroup ((∅ : Set (HeightOneSpectrum R)).integer K) ≃* ClassGroup R :=
  (SInteger.classGroupEquiv K (∅ : Set (HeightOneSpectrum R))).trans
    ((QuotientGroup.quotientMulEquivOfEq
      (by rw [Set.image_empty, Subgroup.closure_empty])).trans QuotientGroup.quotientBot)

/-- **The everywhere-unramified Selmer group bound**:
`#K(∅,n) ≤ #(Rˣ/(Rˣ)ⁿ) * #Cl(R)[n]`, from the fundamental exact sequence
`1 → Rˣ/(Rˣ)ⁿ → K(∅,n) → Cl(R)[n] → 1` (`ker_toSClassGroup`, `range_toSClassGroup`). -/
theorem card_selmerGroup_empty_le_mul (n : ℕ) [NeZero n] [IsMulFG Rˣ] :
    Nat.card (selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) *
        Nat.card (powMonoidHom n : ClassGroup R →* ClassGroup R).ker := by
  have hfg := fg_sUnit K (∅ : Set (HeightOneSpectrum R)) Set.finite_empty
  have hfi := Subgroup.finiteIndex_range_powMonoidHom_of_fg
    ((∅ : Set (HeightOneSpectrum R)).unit K) (NeZero.ne n)
  rw [← Subgroup.card_ker_mul_card_range (toSClassGroup K (∅ : Set (HeightOneSpectrum R)) n)]
  refine Nat.mul_le_mul ?_ (le_of_eq ?_)
  · rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    refine (Nat.card_le_card_of_surjective
      (sUnitModPowToSelmer K (∅ : Set (HeightOneSpectrum R)) n).rangeRestrict
      (sUnitModPowToSelmer K (∅ : Set (HeightOneSpectrum R)) n).rangeRestrict_surjective).trans_eq
        ?_
    exact Nat.card_congr
      (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv
  · rw [range_toSClassGroup]
    refine Nat.card_congr (Equiv.subtypeEquiv (classGroupEmptyIntegerEquiv K).toEquiv fun c ↦ ?_)
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply,
      MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_pow, EmbeddingLike.map_eq_one_iff]

end IsDedekindDomain

/-- A cubic number field has unit rank at most `2` (Dirichlet). -/
theorem NumberField.finrank_additive_units_le_two_of_finrank_eq_three {L : Type*} [Field L]
    [NumberField L] (h3 : Module.finrank ℚ L = 3) :
    Module.finrank ℤ (Additive (𝓞 L)ˣ) ≤ 2 := by
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank L
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

namespace Elkies28

/-! ### `E` is an elliptic curve -/

/-- The model `E : Y² = g(X)` of Elkies' curve is nonsingular. -/
theorem isElliptic_E : E.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.Δ_eq_discr_f, E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  norm_num

instance instIsEllipticE_descent : E.IsElliptic := isElliptic_E

/-! ### The cubic field -/

noncomputable instance instUniqueFactors_descent : Unique E.f.Factors :=
  Polynomial.Factors.unique irreducible_f E.monic_f

/-- The unique monic irreducible factor of `g`: `g` itself. By construction
`AdjoinRoot (p₀ : ℚ[X])` is definitionally `K`. -/
noncomputable def p₀ : E.f.Factors := ⟨E.f, E.monic_f, irreducible_f, dvd_rfl⟩

lemma not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

lemma finrank_adjoinRoot_factor (p : E.f.Factors) :
    Module.finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree p.ne_zero, Polynomial.Factors.coe_eq irreducible_f E.monic_f p,
    natDegree_f]

/-- The unramified 2-Selmer group of the field factor: at most `2^(2+1) * #Cl[2]`. -/
theorem card_selmerGroupFactor_empty_le (p : E.f.Factors) :
    Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p) ≤
      8 * Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
  have hFU : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hchar : CharZero (E.ringOfIntegersFactor (𝓞 ℚ) p) := by
    have : CharZero (AdjoinRoot (p : ℚ[X])) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))).injective
    exact charZero_of_inj_zero fun n hn ↦ by
      have h0 := congrArg (algebraMap (E.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))) hn
      rw [map_natCast, map_zero] at h0
      exact_mod_cast h0
  have hSA : E.selmerGroupFactor (𝓞 ℚ) ∅ p =
      selmerGroup (R := E.ringOfIntegersFactor (𝓞 ℚ) p) (K := AdjoinRoot (p : ℚ[X]))
        (S := (∅ : Set (HeightOneSpectrum (E.ringOfIntegersFactor (𝓞 ℚ) p)))) (n := 2) := by
    change selmerGroup
      (S := HeightOneSpectrum.primesAbove (𝓞 ℚ) (E.ringOfIntegersFactor (𝓞 ℚ) p) ∅) (n := 2)
      = _
    rw [HeightOneSpectrum.primesAbove_empty]
  have hr : Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) ≤ 2 :=
    (NumberField.finrank_additive_units_integralClosure ℚ _).trans_le
      (NumberField.finrank_additive_units_le_two_of_finrank_eq_three (finrank_adjoinRoot_factor p))
  let e : E.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
    (IsIntegralClosure.equiv (𝓞 ℚ) (integralClosure (𝓞 ℚ) (AdjoinRoot (p : ℚ[X])))
      (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv
  have hcl : Nat.card (powMonoidHom 2 : ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)).ker =
      Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (ClassGroup.mulEquiv e).toEquiv fun c ↦ ?_)
    rw [MonoidHom.mem_ker, powMonoidHom_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      ← map_pow, EmbeddingLike.map_eq_one_iff]
  rw [hSA]
  refine (card_selmerGroup_empty_le_mul (AdjoinRoot (p : ℚ[X])) 2).trans ?_
  rw [Units.card_modPow_two _ (by rw [ringChar.eq_zero]; norm_num), hcl]
  refine Nat.mul_le_mul_right _ ?_
  calc 2 ^ (Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) + 1)
      ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 := by norm_num

/-- **The unramified norm-one classes**: the group `A(∅,2) ∩ ker N` of everywhere unramified
square classes of `K = ℚ[X]/(g)` with square norm has at most `4 * #Cl(𝓞 K)[2]` elements:
`#K(∅,2) ≤ #(𝓞ˣ/𝓞ˣ²) * #Cl[2] ≤ 2^3 * #Cl[2]` (unit rank `≤ 2`), and the class of `-1` is
unramified with non-square norm `-1`, which halves the count. -/
theorem card_selmerGroupA_empty_inf_ker_le :
    Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M) ≤
      4 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfinA : Finite (E.selmerGroupA (𝓞 ℚ) ∅) :=
    E.finite_selmerGroupA (𝓞 ℚ) ∅ Set.finite_empty
  have h1 := Subgroup.two_mul_card_inf_ker_le (normM (W := E))
    (E.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) (E.normM_neg_one_ne_one not_isSquare_neg_one)
  have h2 := E.card_selmerGroupA_le_prod (𝓞 ℚ) ∅ Set.finite_empty
  rw [Fintype.prod_unique, show (default : E.f.Factors) = p₀ from Subsingleton.elim _ _] at h2
  have h3 : Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p₀) ≤
      8 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_selmerGroupFactor_empty_le p₀
  omega

end Elkies28

#print axioms Elkies28.card_selmerGroupA_empty_inf_ker_le
