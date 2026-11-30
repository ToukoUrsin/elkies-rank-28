/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

ADAPTED MATERIAL.  The proof of `exists_eq_discr_mul_sq_of_isIntegral` follows the proof of
`NumberField.exists_eq_discr_mul_sq` in
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
Changes made here, November 2026: the statement is generalised to an arbitrary family of integral
elements.  The rest of the file is this project's.
-/
/-
Elkies' rank-28 curve: the cubic field K = ℚ[X]/(g).

* K is a totally real cubic number field, θ is integral with minimal polynomial g;
* the norm form N(A + Bθ);
* disc g = d_K · k² and dK0 = d_K · q² with dK0 = 2³·17·19·48463·20650099·P45·P78
  (the discriminant of the order ℤ[1, (θ-1)/3, (θ²-86179398620255θ+231686890412236)/576208144512000]),
  hence 0 < d_K ≤ dK0.
-/
import Mathlib
import Elkies28.Defs

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Matrix

/-
Note on instances.  Instance search finds DivisionRing.toRatAlgebra for Algebra ℚ K, whereas the
AdjoinRoot API (and Stoll's library, for a general base field) is stated with
AdjoinRoot.instAlgebra.  The two are definitionally equal, but not reducibly so: rw with an
AdjoinRoot lemma fails on statements about K, while exact / have-with-type work.  All statements
below use the instances found by instance search.
-/

namespace Elkies28

noncomputable section

/-! ### The field K, the integral element θ -/

instance instNumberFieldK : NumberField K := inferInstance

theorem finrank_K : Module.finrank ℚ K = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree E.f_ne_zero, natDegree_f]

theorem aeval_θ_gZ : aeval θ gZ = 0 := by
  have h : eval₂ (AdjoinRoot.of E.f) θ (gZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [← f_eq_map]
    exact AdjoinRoot.eval₂_root E.f
  rw [eval₂_map] at h
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of E.f).comp (algebraMap ℤ ℚ))]
  exact h

/-- The defining relation g(θ) = 0. -/
theorem θ_rel : θ ^ 3 - 3 * θ ^ 2 - 321084198649208425360531331349416684014883684994863304024 * θ
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 = 0 := by
  have h := aeval_θ_gZ
  simpa only [gZ, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using h

theorem θ_cube : θ ^ 3 = 3 * θ ^ 2 + 321084198649208425360531331349416684014883684994863304024 * θ
    - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  linear_combination θ_rel

theorem isIntegral_θ : IsIntegral ℤ θ :=
  ⟨gZ, gZ_monic, by rw [← aeval_def]; exact aeval_θ_gZ⟩

/-- θ as an element of the ring of integers of K. -/
def θ' : 𝓞 K := ⟨θ, isIntegral_θ⟩

@[simp] theorem coe_θ' : (θ' : K) = θ := rfl

@[simp] theorem algebraMap_θ' : algebraMap (𝓞 K) K θ' = θ := rfl

theorem minpoly_θ : minpoly ℚ θ = E.f := by
  have h : minpoly ℚ θ = E.f * C E.f.leadingCoeff⁻¹ := AdjoinRoot.minpoly_root E.f_ne_zero
  rw [h, E.monic_f.leadingCoeff, inv_one, map_one, mul_one]

theorem minpoly_int_θ : minpoly ℤ θ = gZ := by
  have h : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_θ
  have h2 : gZ.map (algebraMap ℤ ℚ) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    f_eq_map.symm.trans (minpoly_θ.symm.trans h)
  exact (Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int h2).symm

theorem minpoly_θ' : minpoly ℤ θ' = gZ :=
  (RingOfIntegers.minpoly_coe θ').symm.trans minpoly_int_θ

/-! ### The norm form -/

/-- N(A + Bθ) = -B³ g(-A/B) = A³ + 3A²B + a₄AB² - a₆B³. -/
theorem norm_algebraMap_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K A + algebraMap ℚ K B * θ) =
      A ^ 3 + 3 * A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  by_cases hB : B = 0
  · subst hB
    rw [map_zero, zero_mul, add_zero, Algebra.norm_algebraMap, finrank_K]
    ring
  · have h1 : AdjoinRoot.mk E.f (C (-A / B) - X) = algebraMap ℚ K (-A / B) - θ := by
      rw [map_sub, AdjoinRoot.mk_X]
      rfl
    have key : algebraMap ℚ K A + algebraMap ℚ K B * θ =
        algebraMap ℚ K (-B) * AdjoinRoot.mk E.f (C (-A / B) - X) := by
      rw [h1, mul_sub, ← map_mul, show (-B) * (-A / B) = A by field_simp, map_neg]
      ring
    have hn : Algebra.norm ℚ (AdjoinRoot.mk E.f (C (-A / B) - X)) = E.f.eval (-A / B) :=
      E.norm_mk_C_sub_X (-A / B)
    rw [key, map_mul, Algebra.norm_algebraMap, finrank_K, hn]
    simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [show E.a₂ = -3 from rfl]
    field_simp
    ring

theorem norm_ratCast_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      A ^ 3 + 3 * A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  rw [← eq_ratCast (algebraMap ℚ K) A, ← eq_ratCast (algebraMap ℚ K) B]
  exact norm_algebraMap_add_mul_θ A B

/-- The norm form on ℤ + ℤθ, with explicit integer coefficients. -/
theorem norm_intCast_add_mul_θ (A B : ℤ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      ((A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2
        - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3 : ℤ) : ℚ) := by
  have h := norm_ratCast_add_mul_θ A B
  rw [Rat.cast_intCast, Rat.cast_intCast] at h
  rw [h, show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  push_cast
  ring

/-- The norm form on ℤ + ℤθ ⊆ 𝓞 K. -/
theorem norm_θ' (A B : ℤ) :
    Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') =
      A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2
        - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, ← norm_intCast_add_mul_θ]
  simp

/-! ### K is totally real -/

/-- A monic real cubic with three distinct real roots has no other complex root. -/
private lemma cubic_root_real {a b c r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (h1 : r₁ ^ 3 + a * r₁ ^ 2 + b * r₁ + c = 0) (h2 : r₂ ^ 3 + a * r₂ ^ 2 + b * r₂ + c = 0)
    (h3 : r₃ ^ 3 + a * r₃ ^ 2 + b * r₃ + c = 0) {z : ℂ}
    (hz : z ^ 3 + a * z ^ 2 + b * z + c = 0) : z = r₁ ∨ z = r₂ ∨ z = r₃ := by
  have h1' : (r₁ : ℂ) ^ 3 + a * r₁ ^ 2 + b * r₁ + c = 0 := by exact_mod_cast h1
  have h2' : (r₂ : ℂ) ^ 3 + a * r₂ ^ 2 + b * r₂ + c = 0 := by exact_mod_cast h2
  have h3' : (r₃ : ℂ) ^ 3 + a * r₃ ^ 2 + b * r₃ + c = 0 := by exact_mod_cast h3
  have n12 : (r₂ : ℂ) - r₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h12.symm)
  have n13 : (r₃ : ℂ) - r₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h13.symm)
  have n23 : (r₃ : ℂ) - r₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h23.symm)
  by_cases hz1 : z = r₁
  · exact Or.inl hz1
  right
  have e1 : (z - r₁) * (z ^ 2 + z * r₁ + r₁ ^ 2 + a * (z + r₁) + b) = 0 := by
    linear_combination hz - h1'
  have Qz := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hz1)
  have e2 : ((r₂ : ℂ) - r₁) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 + a * (r₂ + r₁) + b) = 0 := by
    linear_combination h2' - h1'
  have Q2 := (mul_eq_zero.mp e2).resolve_left n12
  have e3 : ((r₃ : ℂ) - r₁) * (r₃ ^ 2 + r₃ * r₁ + r₁ ^ 2 + a * (r₃ + r₁) + b) = 0 := by
    linear_combination h3' - h1'
  have Q3 := (mul_eq_zero.mp e3).resolve_left n13
  have e4 : ((r₃ : ℂ) - r₂) * (r₃ + r₂ + r₁ + a) = 0 := by
    linear_combination Q3 - Q2
  have S := (mul_eq_zero.mp e4).resolve_left n23
  have e5 : (z - r₂) * (z + r₂ + r₁ + a) = 0 := by
    linear_combination Qz - Q2
  rcases mul_eq_zero.mp e5 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h - S

/-- The real cubic function g. -/
private def gR (x : ℝ) : ℝ :=
  x ^ 3 + (-3) * x ^ 2 + (-321084198649208425360531331349416684014883684994863304024) * x
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

private lemma continuous_gR : Continuous gR := by
  unfold gR
  fun_prop

/-- g has three distinct real roots (sign changes at -3·10²⁸, 0, 10²⁸, 2·10²⁸). -/
private lemma exists_real_roots :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ gR r₁ = 0 ∧ gR r₂ = 0 ∧ gR r₃ = 0 := by
  have ha : gR (-30000000000000000000000000000) < 0 := by unfold gR; norm_num
  have hb : 0 < gR 0 := by unfold gR; norm_num
  have hc : gR 10000000000000000000000000000 < 0 := by unfold gR; norm_num
  have hd : 0 < gR 20000000000000000000000000000 := by unfold gR; norm_num
  obtain ⟨r₁, hr₁, e₁⟩ := intermediate_value_Icc
    (show (-30000000000000000000000000000 : ℝ) ≤ 0 by norm_num) continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR (-30000000000000000000000000000)) (gR 0) from ⟨ha.le, hb.le⟩)
  obtain ⟨r₂, hr₂, e₂⟩ := intermediate_value_Icc'
    (show (0 : ℝ) ≤ 10000000000000000000000000000 by norm_num) continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR 10000000000000000000000000000) (gR 0) from ⟨hc.le, hb.le⟩)
  obtain ⟨r₃, hr₃, e₃⟩ := intermediate_value_Icc
    (show (10000000000000000000000000000 : ℝ) ≤ 20000000000000000000000000000 by norm_num)
    continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR 10000000000000000000000000000) (gR 20000000000000000000000000000)
      from ⟨hc.le, hd.le⟩)
  have k1 : r₁ < 0 := lt_of_le_of_ne hr₁.2 (fun h => by rw [h] at e₁; exact hb.ne' e₁)
  have k2 : 0 < r₂ := lt_of_le_of_ne hr₂.1 (fun h => by rw [← h] at e₂; exact hb.ne' e₂)
  have k3 : r₂ < 10000000000000000000000000000 :=
    lt_of_le_of_ne hr₂.2 (fun h => by rw [h] at e₂; exact hc.ne e₂)
  have k4 : 10000000000000000000000000000 < r₃ :=
    lt_of_le_of_ne hr₃.1 (fun h => by rw [← h] at e₃; exact hc.ne e₃)
  exact ⟨r₁, r₂, r₃, (k1.trans k2).ne, (k1.trans (k2.trans (k3.trans k4))).ne, (k3.trans k4).ne,
    e₁, e₂, e₃⟩

instance instIsTotallyRealK : IsTotallyReal K := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, h1, h2, h3⟩ := exists_real_roots
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  generalize v.embedding = φ
  have hz : (φ θ) ^ 3 + ((-3 : ℝ) : ℂ) * (φ θ) ^ 2
      + ((-321084198649208425360531331349416684014883684994863304024 : ℝ) : ℂ) * φ θ
      + ((2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 : ℝ) : ℂ) = 0 := by
    have h := congrArg φ θ_rel
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    push_cast
    linear_combination h
  have hreal : (starRingEnd ℂ) (φ θ) = φ θ := by
    rcases cubic_root_real h12 h13 h23 h1 h2 h3 hz with h | h | h <;>
      rw [h, Complex.conj_ofReal]
  have hext : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom :=
    AdjoinRoot.algHom_ext (by exact hreal)
  exact RingHom.ext fun x => DFunLike.congr_fun hext x

/-! ### The discriminant of g -/

/-- The discriminant of g. -/
def discG : ℤ :=
  916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000

theorem discG_factorisation : discG = 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3
    * 48463 * 20650099 * 315574902691581877528345013999136728634663121
    * 376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  unfold discG
  norm_num

theorem discr_f_E : E.f.discr = (discG : ℚ) := by
  rw [discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  unfold discG
  norm_num

theorem discr_powerBasis :
    Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis = (discG : ℚ) := by
  have hder : (derivative E.f).natDegree = E.f.natDegree - 1 := by
    rw [natDegree_f]
    exact E.natDegree_derivative_f (by norm_num)
  exact (AdjoinRoot.discr_powerBasis_eq_discr E.monic_f hder).trans discr_f_E

/-- The field discriminant times a square is disc g. -/
theorem exists_discr_mul_sq_eq_discG : ∃ k : ℤ, NumberField.discr K * k ^ 2 = discG := by
  obtain ⟨q, hq⟩ := NumberField.exists_eq_discr_mul_sq (AdjoinRoot.powerBasis E.f_ne_zero)
    isIntegral_θ discr_powerBasis
  exact ⟨q, hq.symm⟩

/-! ### An order of discriminant dK0, and the bound d_K ≤ dK0 -/

/-- The discriminant of any family of [F : ℚ] integral elements of a number field F is
the field discriminant times a square. (Generalisation to arbitrary integral families of
NumberField.exists_eq_discr_mul_sq from Michael Stoll's EllipticCurves library,
Apache-2.0, whose proof this follows.) -/
theorem exists_eq_discr_mul_sq_of_isIntegral {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) (hv : ∀ i, IsIntegral ℤ (v i))
    (hcard : Fintype.card ι = Module.finrank ℚ F) {d : ℤ}
    (hd : Algebra.discr ℚ v = (d : ℚ)) : ∃ q : ℤ, d = NumberField.discr F * q ^ 2 := by
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card ι := by
    rw [hcard, Module.finrank_eq_card_basis (integralBasis F)]
  let b := (integralBasis F).reindex (Fintype.equivOfCardEq hc)
  have hP (i j : ι) : IsIntegral ℤ (b.toMatrix v i j) := by
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 F) (v j) (hv j), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ v = (b.toMatrix v).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul v]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (NumberField.discr F : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((NumberField.discr F * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h

/-- The integral element (θ - 1)/3. -/
def ω₂ : K := (θ - 1) / 3

/-- The integral element (θ² - 86179398620255 θ + 231686890412236)/576208144512000. -/
def ω₃ : K := (θ ^ 2 - 86179398620255 * θ + 231686890412236) / 576208144512000

theorem isIntegral_ω₂ : IsIntegral ℤ ω₂ := by
  refine ⟨X ^ 3 - 35676022072134269484503481261046298223875964999429256003 * X
    + 81734190921553911625559669772737848345984148653181341176726216553622238508296306498, by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₂
  linear_combination (1 / 27 : K) * θ_rel

theorem isIntegral_ω₃ : IsIntegral ℤ ω₃ := by
  refine ⟨X ^ 3 - 1114472961575854947295269276311470353946082 * X ^ 2
    + 310512495520912546005841277893131876111513812669920995845843572691359596740191106346 * X
    - 25456394134274919537573492454230228076376500486824924312982520162986041456394418592780004607944612123051664380783411984561140,
    by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₃
  linear_combination ((1 / 191310222933967866776914901732425728000000000 : K) * θ ^ 3
    - (43089699310127 / 31885037155661311129485816955404288000000000 : K) * θ ^ 2
    - (107028066216402808453510443775712005925079257959388743493 / 63770074311322622258971633910808576000000000 : K) * θ
    - (11259301810622081342076352188316830819876598221545039024848154770045141833374481937 / 976072565989631973351606641491968000000000 : K)) * θ_rel

/-- The integral elements 1, ω₂, ω₃ (in fact a ℤ-basis of 𝓞 K). -/
def ωv : Fin 3 → K := ![1, ω₂, ω₃]

theorem isIntegral_ωv (i : Fin 3) : IsIntegral ℤ (ωv i) := by
  fin_cases i
  · exact isIntegral_one
  · exact isIntegral_ω₂
  · exact isIntegral_ω₃

/-- The upper bound for the discriminant of K (in fact equal to it):
dK0 = 2³·17·19·48463·20650099·P45·P78. -/
def dK0 : ℤ :=
  306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184

theorem dK0_factorisation : dK0 = 2 ^ 3 * 17 * 19 * 48463 * 20650099
    * 315574902691581877528345013999136728634663121
    * 376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  unfold dK0
  norm_num

theorem discG_eq_dK0_mul_sq :
    discG = dK0 * (2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ^ 2 * 19) ^ 2 := by
  unfold discG dK0
  norm_num

theorem dK0_pos : 0 < dK0 := by
  unfold dK0
  norm_num

/-- The matrix expressing 1, ω₂, ω₃ in terms of 1, θ, θ² (columns). -/
private def Pω : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, -1 / 3, 231686890412236 / 576208144512000;
     0, 1 / 3, -86179398620255 / 576208144512000;
     0, 0, 1 / 576208144512000]

private lemma det_Pω : Pω.det = 1 / 1728624433536000 := by
  unfold Pω
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  norm_num

private lemma discr_pow_θ : Algebra.discr ℚ (fun i : Fin 3 => θ ^ (i : ℕ)) = (discG : ℚ) := by
  have hdim : (AdjoinRoot.powerBasis E.f_ne_zero).dim = 3 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_f]
  have h : Algebra.discr ℚ ((AdjoinRoot.powerBasis E.f_ne_zero).basis ∘ (finCongr hdim).symm) =
      Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis :=
    Algebra.discr_reindex ℚ _ (finCongr hdim)
  rw [discr_powerBasis] at h
  rw [← h]
  congr 1
  funext i
  simp [PowerBasis.coe_basis]

theorem discr_ωv : Algebra.discr ℚ ωv = (dK0 : ℚ) := by
  have hω : ωv = (fun i : Fin 3 => θ ^ (i : ℕ)) ᵥ* Pω.map (algebraMap ℚ K) := by
    funext j
    fin_cases j
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₂]
      ring
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₃]
      ring
  rw [hω, Algebra.discr_of_matrix_vecMul, discr_pow_θ, det_Pω]
  unfold discG dK0
  norm_num

/-- dK0 is the field discriminant times a square (so d_K ∣ dK0). -/
theorem exists_discr_mul_sq_eq_dK0 : ∃ q : ℤ, NumberField.discr K * q ^ 2 = dK0 := by
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq_of_isIntegral ωv isIntegral_ωv
    (by rw [finrank_K, Fintype.card_fin]) discr_ωv
  exact ⟨q, hq.symm⟩

theorem discr_pos : 0 < NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have h := dK0_pos
  rw [← hq] at h
  by_contra hd
  exact absurd h (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (sq_nonneg q)))

theorem discr_le_dK0 : NumberField.discr K ≤ dK0 := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := dK0_pos
    rw [← hq] at h
    simp at h
  have h1 : 1 ≤ q ^ 2 := by
    have : 0 < q ^ 2 := by positivity
    linarith
  rw [← hq]
  exact le_mul_of_one_le_right discr_pos.le h1

theorem abs_discr_le_dK0 : |NumberField.discr K| ≤ dK0 := by
  rw [abs_of_pos discr_pos]
  exact discr_le_dK0

/-! ### Primes dividing the field discriminant -/

/-- If d · q² = p^(2n+1) · m with p prime and p ∤ m, then p ∣ d. -/
private lemma dvd_of_mul_sq_eq {p : ℤ} (hp : Prime p) {d m : ℤ} (hm : ¬ p ∣ m) :
    ∀ (n : ℕ) (q : ℤ), d * q ^ 2 = p ^ (2 * n + 1) * m → p ∣ d := by
  intro n
  induction n with
  | zero =>
    intro q h
    by_contra hd
    have h1 : p ∣ d * q ^ 2 := ⟨m, by rw [h]; ring⟩
    obtain ⟨q', rfl⟩ : p ∣ q := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h1).resolve_left hd)
    apply hm
    refine ⟨d * q' ^ 2, ?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination -h
  | succ n ih =>
    intro q h
    by_contra hd
    have h1 : p ∣ d * q ^ 2 := ⟨p ^ (2 * n + 2) * m, by rw [h]; ring⟩
    obtain ⟨q', rfl⟩ : p ∣ q := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h1).resolve_left hd)
    apply hd
    apply ih q'
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination h

theorem two_dvd_discr : (2 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq Int.prime_two
    (m := 38357210659979435470443488343896161962465440179750617592414199017339823784897953550673261736829406500081617245221043425886948528541173523)
    (by norm_num) 1 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem seventeen_dvd_discr : (17 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 18050452075284440221385170985362899747042560084588525925841976008159917075246095788552123170272661882391349291868726318064446366372316952)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem nineteen_dvd_discr : (19 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 16150404488412393882291995092166805036827553759894996881016504849406241593641243600283478626033434315823838840093070916162925696227862536)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem p48463_dvd_discr : (48463 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 6331793023127653751594988068241117877550368764583392293900781877694707101895954200222563479244686709461918122315340515591184784852968)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

end

end Elkies28

#print axioms Elkies28.instIsTotallyRealK
#print axioms Elkies28.norm_θ'
#print axioms Elkies28.minpoly_θ'
#print axioms Elkies28.exists_discr_mul_sq_eq_discG
#print axioms Elkies28.abs_discr_le_dK0
#print axioms Elkies28.two_dvd_discr
#print axioms Elkies28.p48463_dvd_discr
