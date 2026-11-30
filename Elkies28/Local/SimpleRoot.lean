/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

ADAPTED MATERIAL.  The lemmas marked "copied from Stoll" in this file (about 70 lines) are copies of
`private` lemmas of EllipticCurves/SelmerGroup.lean and EllipticCurves/WeakMordellWeil.lean of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
Changes made here, November 2026: the lemmas are renamed, some are merged or lightly adapted to the
setting of this file, and the comments are new.  The rest of the file is this project's.
-/
/-
Elkies' rank-28 curve: the local image of the 2-descent map at a finite place
where the cubic has a simple root (any residue characteristic, including 2).

Main results (for a number field `F`, a curve `W` with `a₁ = a₃ = 0`, integral at `v`, and a root
`ρ` of `f` in `F_v` with `f'(ρ)` a unit):

* `card_range_μ_le_two_mul_of_simple_root`: the unramified classes have index at most 2 in the
  local image of the descent map;
* `range_μ_le_selmerGroupA_empty_of_simple_root`: if moreover `v(disc f)` is odd, the local image
  is unramified.

Attribution: the lemmas marked "copied from Stoll" are copies (verbatim or lightly adapted) of
`private` lemmas of Michael Stoll's `EllipticCurves/SelmerGroup.lean` and
`EllipticCurves/WeakMordellWeil.lean` (Apache-2.0), which cannot be imported.
-/
import Mathlib
import EllipticCurves.SelmerGroup

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

section Arith

open WithZero

/- copied from Stoll (SelmerGroup.lean, `exp_sum`) -/
private lemma exp_sum' {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    exp (∑ q ∈ s, g q) = ∏ q ∈ s, exp (g q) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, exp_add, ih]

/- copied from Stoll (SelmerGroup.lean, `sum_mul_log_eq`) -/
private lemma sum_mul_log_eq' {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} (ht : ∀ q, t q ≠ 0)
    (e : ι → ℕ) {c : ℤᵐ⁰} (hprod : ∏ q, t q ^ e q = c) :
    ∑ q, (e q : ℤ) * log (t q) = log c := by
  have h : ∏ q, t q ^ e q = exp (∑ q, (e q : ℤ) * log (t q)) := by
    rw [exp_sum']
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [show ((e q : ℤ) * log (t q)) = e q • log (t q) by rw [nsmul_eq_mul], exp_nsmul,
      exp_log (ht q)]
  rw [← hprod, h, log_exp]

/-- If all terms but the one at `q₀` are even, the sum minus the term at `q₀` is even. -/
private lemma two_dvd_sum_sub {ι : Type*} [Fintype ι] (e : ι → ℕ) (l : ι → ℤ) (q₀ : ι)
    (hev : ∀ q, q ≠ q₀ → (2 : ℤ) ∣ l q) :
    (2 : ℤ) ∣ (∑ q, (e q : ℤ) * l q) - (e q₀ : ℤ) * l q₀ := by
  classical
  rw [← Finset.add_sum_erase _ (fun q ↦ (e q : ℤ) * l q) (Finset.mem_univ q₀),
    add_sub_cancel_left]
  exact Finset.dvd_sum fun q hq ↦ (hev q (Finset.mem_erase.mp hq).1).mul_left _

private lemma eq_one_of_exp_pow {a b : ℕ} (h : exp (-1 : ℤ) = (exp (-1 : ℤ) ^ a) ^ b) :
    b = 1 := by
  have h2 := congrArg log h
  rw [← pow_mul, log_exp, log_pow, log_exp, nsmul_eq_mul] at h2
  have h3 : ((a * b : ℕ) : ℤ) = 1 := by linarith
  have h4 : a * b = 1 := by exact_mod_cast h3
  exact Nat.dvd_one.mp (Dvd.intro_left a h4)

end Arith

section General

variable {K : Type*} [Field K] (W : Affine K)

/-- In `K[X]/(X - a)` the class of `g` is the scalar `g(a)`. -/
private lemma mk_eq_algebraMap_eval {p : K[X]} {a : K} (hp : p = X - C a) (g : K[X]) :
    AdjoinRoot.mk p g = algebraMap K (AdjoinRoot p) (g.eval a) := by
  subst hp
  have h : AdjoinRoot.mk (X - C a) g = AdjoinRoot.mk (X - C a) (C (g.eval a)) :=
    AdjoinRoot.mk_eq_mk.mpr X_sub_C_dvd_sub_C_eval
  rw [h]
  rfl

/- copied from Stoll (WeakMordellWeil.lean, `cubic_coeff_le_one` and
`Valuation.le_one_of_root_cubic`) -/
private lemma le_one_of_root_cubic' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) {a b c t : K} (ha : u a ≤ 1) (hb : u b ≤ 1) (hc : u c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) : u t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine u.le_one_of_root_monic hp (fun i hi ↦ ?_) (by rw [hdeg]; norm_num) (by simpa using heq)
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma map_root_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (hW : W.IsIntegralAt u) {x : K} (hx : W.f.eval x = 0) : u x ≤ 1 := by
  rw [eval_f] at hx
  exact le_one_of_root_cubic' u hW.a₂ hW.a₄ hW.a₆ hx

/-- The value at a simple root `ρ` (`f'(ρ)` a unit) of the representative `x - T + f(T)/(T - x)`
of a 2-torsion point `x` is a unit. -/
private lemma map_torsion_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (hW : W.IsIntegralAt u) {ρ x : K} (hρ : W.f.eval ρ = 0)
    (hρ' : u ((derivative W.f).eval ρ) = 1) (hx : W.f.eval x = 0) :
    u ((C x - X + W.fCofactor x).eval ρ) = 1 := by
  have hd : (derivative W.f).eval ρ = 3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄ := by
    rw [derivative_f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have he : (C x - X + W.fCofactor x).eval ρ =
      x - ρ + (ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄)) := by
    simp only [fCofactor, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  rw [hd] at hρ'
  rw [he]
  by_cases hne : x = ρ
  · subst hne
    have h1 : x - x + (x ^ 2 + (x + W.a₂) * x + (x ^ 2 + W.a₂ * x + W.a₄)) =
        3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by ring
    rw [h1]
    exact hρ'
  · have hxr : u x ≤ 1 := W.map_root_le_one hW hx
    have hρr : u ρ ≤ 1 := W.map_root_le_one hW hρ
    have h0 : ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄) = 0 := by
      rw [eval_f] at hρ hx
      have h2 : (x - ρ) * (ρ ^ 2 + (x + W.a₂) * ρ + (x ^ 2 + W.a₂ * x + W.a₄)) = 0 := by
        linear_combination hx - hρ
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    rw [h0, add_zero]
    have hfac : (x - ρ) * (-(2 * ρ + x + W.a₂)) = 3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄ := by
      linear_combination (-1 : K) * h0
    have hmem : 2 * ρ + x + W.a₂ ∈ u.integer :=
      add_mem (add_mem (mul_mem (ofNat_mem _ 2) hρr) hxr) hW.a₂
    refine u.eq_one_of_mul_eq_one (u.map_sub_le hxr hρr) ?_ (by rw [hfac]; exact hρ')
    rw [Valuation.map_neg]
    exact hmem

private lemma eval_fCofactor_eq {ρ r : K} (hr : (W.fCofactor ρ).eval r = 0) :
    r ^ 2 + (ρ + W.a₂) * r + (ρ ^ 2 + W.a₂ * ρ + W.a₄) = 0 := by
  have h := hr
  simp only [fCofactor, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  exact h

/-- A root of the quadratic cofactor splits it into linear factors. -/
private lemma fCofactor_eq_mul_of_root {ρ r : K} (hr : (W.fCofactor ρ).eval r = 0) :
    W.fCofactor ρ = (X - C r) * (X - C (-(ρ + W.a₂) - r)) := by
  have h0 := W.eval_fCofactor_eq hr
  have hc : ρ ^ 2 + W.a₂ * ρ + W.a₄ = r * (-(ρ + W.a₂) - r) := by linear_combination h0
  simp only [fCofactor]
  rw [hc]
  simp only [map_mul, map_sub, map_neg, map_add]
  ring

/-- If `f` has a root `ρ` and the cofactor has a root too, then `disc f` is a square. -/
private lemma discr_f_eq_sq_of_roots {ρ r : K} (hρ : W.f.eval ρ = 0)
    (hr : (W.fCofactor ρ).eval r = 0) :
    W.f.discr = ((2 * r + ρ + W.a₂) * (3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄)) ^ 2 := by
  have h0 := W.eval_fCofactor_eq hr
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hρ, W.discr_fCofactor]
  linear_combination (-4 * (3 * ρ ^ 2 + 2 * W.a₂ * ρ + W.a₄) ^ 2) * h0

end General

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] (W : Affine F)

local notation:max "F_[" v "]" => HeightOneSpectrum.adicCompletion F v
local notation:max "𝒪_[" v "]" => HeightOneSpectrum.adicCompletionIntegers F v
local notation:max "𝕎[" v "]" =>
  WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum WithZero

variable (v : HeightOneSpectrum (𝓞 F))

/- copied from Stoll (SelmerGroup.lean, `instFintypeFactorsBaseChange`) -/
@[implicit_reducible]
private noncomputable def instFintypeFactorsBC : Fintype 𝕎[v].f.Factors :=
  have : Finite 𝕎[v].f.Factors := Polynomial.Factors.finite 𝕎[v].f_ne_zero
  Fintype.ofFinite _

attribute [local instance] instFintypeFactorsBC

/- copied from Stoll (SelmerGroup.lean, `isIntegralAt_adicCompletion`) -/
private lemma isIntegralAt_adicCompletion' (hW : W.IsIntegralAt (v.valuation F))
    (P : HeightOneSpectrum 𝒪_[v]) : 𝕎[v].IsIntegralAt (P.valuation F_[v]) :=
  have key (z : F) : P.valuation F_[v] (algebraMap F F_[v] z) = v.valuation F z :=
    v.valuation_adicCompletion_algebraMap P z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

private lemma isIntegralAt_valued (hW : W.IsIntegralAt (v.valuation F)) :
    𝕎[v].IsIntegralAt (Valued.v : Valuation F_[v] ℤᵐ⁰) :=
  have key (z : F) : Valued.v (algebraMap F F_[v] z) = v.valuation F z :=
    v.valuedAdicCompletion_eq_valuation' z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/- copied from Stoll (SelmerGroup.lean, `factorPrime`): the unique prime of the ring of integers
of a field factor of the completed étale algebra. -/
private noncomputable def fPrime (q : 𝕎[v].f.Factors) :
    HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q) := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  exact IsDiscreteValuationRing.maximalIdeal _

/- copied from Stoll (SelmerGroup.lean, `eq_factorPrime`) -/
private lemma eq_fPrime {q : 𝕎[v].f.Factors}
    (w w' : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) : w = w' := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

/- copied from Stoll (SelmerGroup.lean, `valued_norm_projFactor`) -/
private lemma valued_norm_projFactor' (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q))
    {z : AdjoinRoot (q : F_[v][X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm F_[v] z) =
      w.valuation (AdjoinRoot (q : F_[v][X])) z ^ w.asIdeal.inertiaDeg 𝒪_[v] := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  have hFrac : IsFractionRing (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X])))
      (AdjoinRoot (q : F_[v][X])) :=
    isFractionRing_ringOfIntegersFactor (W := 𝕎[v]) 𝒪_[v] q
  exact valued_norm_eq_pow_inertiaDeg (K := F) v (AdjoinRoot (q : F_[v][X])) w hz

/- copied from Stoll (SelmerGroup.lean, `mk_derivative_ne_zero`) -/
private lemma mk_derivative_ne_zero' (q : 𝕎[v].f.Factors) :
    AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  obtain ⟨a, b, hab⟩ := separable_f 𝕎[v]
  exact q.prime.not_isUnit <| isUnit_of_dvd_one <|
    hab ▸ dvd_add (q.dvd.mul_left a) (hdvd.mul_left b)

/- copied from Stoll (SelmerGroup.lean, `prod_valuation_deriv`) -/
private lemma prod_valuation_deriv' :
    ∏ q : 𝕎[v].f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f))
        ^ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v] =
      v.valuation F W.f.discr := by
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  calc ∏ q : 𝕎[v].f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f))
        ^ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v]
      = ∏ q : 𝕎[v].f.Factors, Valued.v (Algebra.norm F_[v] (projFactor 𝕎[v].f_ne_zero
          𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (derivative 𝕎[v].f)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [projFactor_mk,
          W.valued_norm_projFactor' v q (W.fPrime v q) (W.mk_derivative_ne_zero' v q)]
    _ = Valued.v (Algebra.norm F_[v] (AdjoinRoot.mk 𝕎[v].f (derivative 𝕎[v].f))) := by
        rw [norm_eq_prod_norm_projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f, map_prod]
    _ = v.valuation F W.f.discr := by
        rw [𝕎[v].norm_mk_derivative_f three_ne_zero, Valuation.map_neg,
          W.baseChange_discr_f F_[v]]
        exact v.valuedAdicCompletion_eq_valuation' _

/-! ### New material -/

omit [W.IsElliptic] [W.IsCharNeTwoNF] in
/-- The valuation of `F_v` at the prime of `𝒪_v` below a prime of a field factor is the
canonical one. -/
private lemma under_valuation_eq (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) (c : F_[v]) :
    (w.under 𝒪_[v]).valuation F_[v] c = Valued.v c := by
  rw [(w.under 𝒪_[v]).eq_maximalIdeal, valuation_maximalIdeal_adicCompletionIntegers]

private lemma valuation_algebraMap_eq_one' (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) {c : F_[v]}
    (hc : Valued.v c = 1) :
    w.valuation (AdjoinRoot (q : F_[v][X]))
      (algebraMap F_[v] (AdjoinRoot (q : F_[v][X])) c) = 1 :=
  𝕎[v].valuation_algebraMap_eq_one 𝒪_[v] q (w := w) ((W.under_valuation_eq v q w c).trans hc)

/-- A linear factor has inertia degree one. -/
private lemma inertiaDeg_eq_one_of_linear (q : 𝕎[v].f.Factors) {r : F_[v]}
    (hq : (q : F_[v][X]) = X - C r) :
    (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v] = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hcv : Valued.v (algebraMap F F_[v] π) = exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  have hc0 : algebraMap F F_[v] π ≠ 0 := by
    intro h
    rw [h, map_zero] at hcv
    exact exp_ne_zero hcv.symm
  have hdeg : (q : F_[v][X]).natDegree = 1 := by rw [hq, natDegree_X_sub_C]
  have h1 := W.valued_norm_projFactor' v q (W.fPrime v q)
    ((map_ne_zero (algebraMap F_[v] (AdjoinRoot (q : F_[v][X])))).mpr hc0)
  rw [Algebra.norm_algebraMap, AdjoinRoot.finrank_eq_natDegree q.ne_zero, hdeg, pow_one,
    ← 𝕎[v].valuation_algebraMap_eq 𝒪_[v] q (W.fPrime v q), W.under_valuation_eq v q, hcv] at h1
  exact eq_one_of_exp_pow h1

/-- The parity of the valuation of the component at the factor `q`, as a character of the
group of square classes of the completed étale algebra. -/
private noncomputable def par (q : 𝕎[v].f.Factors) : 𝕎[v].M →* Multiplicative (ZMod 2) :=
  ((W.fPrime v q).valuationOfNeZeroMod 2).comp
    ((Pi.evalMonoidHom (fun p : 𝕎[v].f.Factors ↦ Units.modPow (AdjoinRoot (p : F_[v][X])) 2) q).comp
      (AdjoinRoot.modPowEquivPiFactors 𝕎[v].f_ne_zero 𝕎[v].squarefree_f 2).toMonoidHom)

private lemma par_mk_toAdd (q : 𝕎[v].f.Factors) (a : (𝕎[v].A)ˣ) :
    W.par v q (QuotientGroup.mk a : 𝕎[v].M) = 1 ↔ (2 : ℤ) ∣ Multiplicative.toAdd
      ((W.fPrime v q).valuationOfNeZero
        (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom a)) := by
  have h1 : W.par v q (QuotientGroup.mk a : 𝕎[v].M) = (W.fPrime v q).valuationOfNeZeroMod 2
      (QuotientGroup.mk
        (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom a)) :=
    congrArg ((W.fPrime v q).valuationOfNeZeroMod 2)
      (AdjoinRoot.modPowEquivPiFactors_mk 𝕎[v].f_ne_zero 𝕎[v].squarefree_f 2 a q)
  rw [h1]
  exact (W.fPrime v q).valuationOfNeZeroMod_mk_eq_one_iff 2 _

private lemma par_mk (q : 𝕎[v].f.Factors) (a : (𝕎[v].A)ˣ) :
    W.par v q (QuotientGroup.mk a : 𝕎[v].M) = 1 ↔
      (2 : ℤ) ∣ log ((W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A))) := by
  rw [W.par_mk_toAdd v q a]
  have h2 : (((W.fPrime v q).valuationOfNeZero
      (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom a) :
        Multiplicative ℤ) : ℤᵐ⁰) =
      (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A)) :=
    (W.fPrime v q).valuationOfNeZero_eq _
  rw [← h2]
  exact Iff.rfl

/-- A class is unramified iff all its parity characters vanish. -/
private lemma mem_selmerGroupA_iff_par (m : 𝕎[v].M) :
    m ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅ ↔ ∀ q, W.par v q m = 1 := by
  rw [mem_selmerGroupA_iff]
  refine forall_congr' fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (IsDedekindDomain.mem_selmerGroupAbove_iff 𝒪_[v] _ _ ∅ 2 _).mp h
    exact h' (W.fPrime v q) fun hc ↦
      Set.notMem_empty _ ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp hc)
  · refine (IsDedekindDomain.mem_selmerGroupAbove_iff 𝒪_[v] _ _ ∅ 2 _).mpr fun w _ ↦ ?_
    rw [W.eq_fPrime v w (W.fPrime v q)]
    exact h

/-- Norm parity: for a class of trivial norm, the weighted sum of the valuations of its
components is even. -/
private lemma two_dvd_sum_of_normM (a : (𝕎[v].A)ˣ)
    (h : normM (W := 𝕎[v]) (QuotientGroup.mk a : 𝕎[v].M) = 1) :
    (2 : ℤ) ∣ ∑ q : 𝕎[v].f.Factors, ((W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v] : ℤ) *
      log ((W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A))) := by
  obtain ⟨c, hc⟩ : ∃ c : F_[v], c ^ 2 = Algebra.norm F_[v] (a : 𝕎[v].A) := by
    have h1 : (QuotientGroup.mk a : 𝕎[v].M) = (a.isUnit.unit : 𝕎[v].M) :=
      congrArg _ (Units.ext rfl)
    rw [h1, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff] at h
    exact h
  have hu (q : 𝕎[v].f.Factors) :
      projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A) ≠ 0 :=
    (a.isUnit.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).ne_zero
  have hprod : ∏ q : 𝕎[v].f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A))
        ^ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v] = Valued.v c ^ 2 := by
    calc ∏ q : 𝕎[v].f.Factors, (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
          (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A))
            ^ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v]
        = ∏ q : 𝕎[v].f.Factors, Valued.v (Algebra.norm F_[v]
          (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A))) :=
        Finset.prod_congr rfl fun q _ ↦
          (W.valued_norm_projFactor' v q (W.fPrime v q) (hu q)).symm
      _ = Valued.v (Algebra.norm F_[v] (a : 𝕎[v].A)) := by
        rw [norm_eq_prod_norm_projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f, map_prod]
      _ = Valued.v c ^ 2 := by rw [← hc, map_pow]
  have hsum := sum_mul_log_eq'
    (t := fun q : 𝕎[v].f.Factors ↦ (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A)))
    (fun q ↦ ((W.fPrime v q).valuation _).ne_zero_iff.mpr (hu q))
    (fun q ↦ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v]) hprod
  rw [log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  exact Dvd.intro _ hsum.symm

/-- For a class of trivial norm: if the valuation is even at all factors but `q`, and `q` has
odd inertia degree, then the valuation is even at `q` as well. -/
private lemma par_eq_one_of_forall_ne {m : 𝕎[v].M} (hm : m ∈ (normM (W := 𝕎[v])).ker)
    (q : 𝕎[v].f.Factors) (he : ¬ (2 : ℤ) ∣ ((W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v] : ℤ))
    (h : ∀ q', q' ≠ q → W.par v q' m = 1) : W.par v q m = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective m
  have hN := W.two_dvd_sum_of_normM v a (MonoidHom.mem_ker.mp hm)
  have hG := two_dvd_sum_sub
    (fun q : 𝕎[v].f.Factors ↦ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v])
    (fun q ↦ log ((W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (a : 𝕎[v].A)))) q
    (fun q' hq' ↦ (W.par_mk v q' a).mp (h q' hq'))
  have h2 := dvd_sub hN hG
  rw [sub_sub_cancel] at h2
  exact (W.par_mk v q a).mpr ((Int.prime_two.dvd_or_dvd h2).resolve_left he)

/-- If `v(disc f)` is odd and `f'(θ)` is a unit at all factors but `q₀`, then `q₀` has odd
inertia degree. -/
private lemma not_two_dvd_inertiaDeg {k : ℕ}
    (hd : v.valuation F W.f.discr = exp (-(2 * (k : ℤ) + 1))) (q₀ : 𝕎[v].f.Factors)
    (h1 : ∀ q : 𝕎[v].f.Factors, q ≠ q₀ →
      (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)) = 1) :
    ¬ (2 : ℤ) ∣ ((W.fPrime v q₀).asIdeal.inertiaDeg 𝒪_[v] : ℤ) := by
  intro he
  have hsum := sum_mul_log_eq'
    (t := fun q : 𝕎[v].f.Factors ↦ (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)))
    (fun q ↦ ((W.fPrime v q).valuation _).ne_zero_iff.mpr (W.mk_derivative_ne_zero' v q))
    (fun q ↦ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v]) ((W.prod_valuation_deriv' v).trans hd)
  rw [log_exp] at hsum
  have hG := two_dvd_sum_sub
    (fun q : 𝕎[v].f.Factors ↦ (W.fPrime v q).asIdeal.inertiaDeg 𝒪_[v])
    (fun q ↦ log ((W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)))) q₀
    (fun q hq ↦ by rw [h1 q hq, log_one]; exact dvd_zero _)
  rw [hsum] at hG
  have h3 := dvd_add hG (he.mul_right (log ((W.fPrime v q₀).valuation
    (AdjoinRoot (q₀ : F_[v][X])) (AdjoinRoot.mk (q₀ : F_[v][X]) (derivative 𝕎[v].f)))))
  rw [sub_add_cancel] at h3
  omega

/-- Evenness at the linear factor of a simple root, for every class in the local image. -/
private lemma par_root_μ [DecidableEq F_[v]] (hW : W.IsIntegralAt (v.valuation F)) {ρ : F_[v]}
    (hρ : 𝕎[v].f.eval ρ = 0) (hρ' : Valued.v ((derivative 𝕎[v].f).eval ρ) = 1)
    (q : 𝕎[v].f.Factors) (hq : (q : F_[v][X]) = X - C ρ) {m : 𝕎[v].M}
    (hm : m ∈ (μ (W := 𝕎[v])).range) : W.par v q m = 1 := by
  obtain ⟨P, rfl⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero, map_one]
  | .some x y h =>
    rw [μ₀_some]
    rcases eq_or_ne (𝕎[v].f.eval x) 0 with hx | hx
    · rw [μX_of_eval_f_eq_zero hx]
      refine (W.par_mk v q _).mpr ?_
      have hval : (W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
          (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q
            (AdjoinRoot.mk 𝕎[v].f (C x - X + 𝕎[v].fCofactor x))) = 1 := by
        rw [AdjoinRoot.projFactor_mk, mk_eq_algebraMap_eval hq]
        exact W.valuation_algebraMap_eq_one' v q _
          (𝕎[v].map_torsion_eq_one (W.isIntegralAt_valued v hW) hρ hρ' hx)
      change (2 : ℤ) ∣ log ((W.fPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
          (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q
            (AdjoinRoot.mk 𝕎[v].f (C x - X + 𝕎[v].fCofactor x))))
      rw [hval, log_one]
      exact dvd_zero _
    · rw [μX_of_eval_f_ne_zero hx]
      refine (W.par_mk_toAdd v q _).mpr ?_
      refine 𝕎[v].even_valuationOfNeZero_sub_root 𝒪_[v] q h.1 hx _
        (𝕎[v].projFactor_mk_C_sub_X x q) (W.fPrime v q)
        (W.isIntegralAt_adicCompletion' v hW _) ?_
      rw [← 𝕎[v].mk_derivative_f (q : F_[v][X]), mk_eq_algebraMap_eval hq]
      exact W.valuation_algebraMap_eq_one' v q _ hρ'

/-- The key dichotomy. Either the quadratic cofactor of the simple root is irreducible, or it
splits; in both cases one parity character cuts out the unramified classes in the local image,
and if `v(disc f)` is odd the cofactor is irreducible of odd inertia degree, so that norm
parity kills this last character. -/
private lemma key [DecidableEq F_[v]] (hW : W.IsIntegralAt (v.valuation F)) {ρ : F_[v]}
    (hρ : 𝕎[v].f.eval ρ = 0) (hρ' : Valued.v ((derivative 𝕎[v].f).eval ρ) = 1) :
    (∃ q₀ : 𝕎[v].f.Factors, ∀ m ∈ (μ (W := 𝕎[v])).range, W.par v q₀ m = 1 →
      m ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅) ∧
    (∀ k : ℕ, v.valuation F W.f.discr = exp (-(2 * (k : ℤ) + 1)) →
      (μ (W := 𝕎[v])).range ≤ 𝕎[v].selmerGroupA 𝒪_[v] ∅) := by
  have hroot (q : 𝕎[v].f.Factors) (hq : (q : F_[v][X]) = X - C ρ) {m : 𝕎[v].M}
      (hm : m ∈ (μ (W := 𝕎[v])).range) : W.par v q m = 1 :=
    W.par_root_μ v hW hρ hρ' q hq hm
  have hcl (q : 𝕎[v].f.Factors) (hq : (q : F_[v][X]) ≠ X - C ρ) :
      (q : F_[v][X]) ∣ 𝕎[v].fCofactor ρ := 𝕎[v].dvd_fCofactor_of_ne hρ q hq
  by_cases hex : ∃ r, (𝕎[v].fCofactor ρ).eval r = 0
  · -- the cofactor splits
    obtain ⟨r, hr⟩ := hex
    have hfac := 𝕎[v].fCofactor_eq_mul_of_root hr
    have hdvd : X - C r ∣ 𝕎[v].f :=
      (dvd_iff_isRoot.mpr hr).trans ⟨X - C ρ, 𝕎[v].f_eq_mul_of_eval_eq_zero hρ⟩
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : 𝕎[v].f.Factors, (q₁ : F_[v][X]) = X - C r :=
      ⟨⟨X - C r, monic_X_sub_C r, irreducible_X_sub_C r, hdvd⟩, rfl⟩
    have hcl' (q : 𝕎[v].f.Factors) (hq : (q : F_[v][X]) ≠ X - C ρ) :
        q = q₁ ∨ (q : F_[v][X]) = X - C (-(ρ + 𝕎[v].a₂) - r) := by
      have h := hcl q hq
      rw [hfac] at h
      rcases q.prime.dvd_or_dvd h with h | h
      · exact .inl (Subtype.ext ((eq_of_monic_of_associated q.monic (monic_X_sub_C r)
          (q.irreducible.associated_of_dvd (irreducible_X_sub_C r) h)).trans hq₁.symm))
      · exact .inr (eq_of_monic_of_associated q.monic (monic_X_sub_C _)
          (q.irreducible.associated_of_dvd (irreducible_X_sub_C _) h))
    refine ⟨⟨q₁, fun m hm h1 ↦ ?_⟩, fun k hd ↦ ?_⟩
    · rw [W.mem_selmerGroupA_iff_par v]
      intro q
      by_cases hq : (q : F_[v][X]) = X - C ρ
      · exact hroot q hq hm
      rcases hcl' q hq with hq1 | hq2
      · rw [hq1]
        exact h1
      refine W.par_eq_one_of_forall_ne v (range_μ_le_ker_normM hm) q ?_ fun q' hq' ↦ ?_
      · rw [W.inertiaDeg_eq_one_of_linear v q hq2]
        norm_num
      · by_cases h2 : (q' : F_[v][X]) = X - C ρ
        · exact hroot q' h2 hm
        rcases hcl' q' h2 with h3 | h3
        · rw [h3]
          exact h1
        · exact absurd (Subtype.ext (h3.trans hq2.symm)) hq'
    · -- the discriminant is a square, so its valuation cannot be odd
      exfalso
      have h1 : Valued.v 𝕎[v].f.discr = exp (-(2 * (k : ℤ) + 1)) := by
        rw [W.baseChange_discr_f F_[v], ← hd]
        exact v.valuedAdicCompletion_eq_valuation' _
      rw [𝕎[v].discr_f_eq_sq_of_roots hρ hr, map_pow] at h1
      have h2 := congrArg log h1
      rw [log_pow, log_exp, nsmul_eq_mul, Nat.cast_ofNat] at h2
      omega
  · -- the cofactor is irreducible
    have hirr : Irreducible (𝕎[v].fCofactor ρ) := by
      refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ hex ⟨x, hx⟩
      rw [natDegree_fCofactor]
      decide
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : 𝕎[v].f.Factors, (q₀ : F_[v][X]) = 𝕎[v].fCofactor ρ :=
      ⟨⟨𝕎[v].fCofactor ρ, 𝕎[v].monic_fCofactor ρ, hirr,
        ⟨X - C ρ, 𝕎[v].f_eq_mul_of_eval_eq_zero hρ⟩⟩, rfl⟩
    have hcl' (q : 𝕎[v].f.Factors) (hq : (q : F_[v][X]) ≠ X - C ρ) : q = q₀ :=
      Subtype.ext ((eq_of_monic_of_associated q.monic (𝕎[v].monic_fCofactor ρ)
        (q.irreducible.associated_of_dvd hirr (hcl q hq))).trans hq₀.symm)
    have hb : ∀ m ∈ (μ (W := 𝕎[v])).range, W.par v q₀ m = 1 →
        m ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅ := fun m hm h1 ↦ by
      rw [W.mem_selmerGroupA_iff_par v]
      intro q
      by_cases hq : (q : F_[v][X]) = X - C ρ
      · exact hroot q hq hm
      · rw [hcl' q hq]
        exact h1
    refine ⟨⟨q₀, hb⟩, fun k hd m hm ↦ hb m hm ?_⟩
    refine W.par_eq_one_of_forall_ne v (range_μ_le_ker_normM hm) q₀ ?_ fun q' hq' ↦ ?_
    · refine W.not_two_dvd_inertiaDeg v hd q₀ fun q hq ↦ ?_
      have hq2 : (q : F_[v][X]) = X - C ρ := by
        by_contra h
        exact hq (hcl' q h)
      rw [mk_eq_algebraMap_eval hq2]
      exact W.valuation_algebraMap_eq_one' v q _ hρ'
    · have hq2 : (q' : F_[v][X]) = X - C ρ := by
        by_contra h
        exact hq' (hcl' q' h)
      exact hroot q' hq2 hm

/-- **(b) One simple root.** If the coefficients of `W` are `v`-integral and `f` has a root
`ρ ∈ F_v` with `f'(ρ)` a unit, then the unramified classes have index at most `2` in the local
image of the descent map (no condition on the residue characteristic). -/
theorem card_range_μ_le_two_mul_of_simple_root {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq F_[v]] (hW : W.IsIntegralAt (v.valuation F)) {ρ : F_[v]}
    (hρ : 𝕎[v].f.eval ρ = 0) (hρ' : Valued.v ((derivative 𝕎[v].f).eval ρ) = 1) :
    Nat.card ↥(μ (W := 𝕎[v])).range ≤
      2 * Nat.card ↥((μ (W := 𝕎[v])).range ⊓ 𝕎[v].selmerGroupA 𝒪_[v] ∅) := by
  obtain ⟨q₀, hq₀⟩ := (W.key v hW hρ hρ').1
  have hinf : (μ (W := 𝕎[v])).range ⊓ 𝕎[v].selmerGroupA 𝒪_[v] ∅ =
      (μ (W := 𝕎[v])).range ⊓ (W.par v q₀).ker := by
    ext m
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (W.mem_selmerGroupA_iff_par v m).mp h2 q₀⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, hq₀ m h1 h2⟩⟩
  rw [hinf]
  set φ := (W.par v q₀).domRestrict (μ (W := 𝕎[v])).range
  have hT : Nat.card ↥((μ (W := 𝕎[v])).range ⊓ (W.par v q₀).ker) = Nat.card φ.ker := by
    change _ = Nat.card ((W.par v q₀).ker.subgroupOf (μ (W := 𝕎[v])).range)
    rw [← Subgroup.inf_subgroupOf_left]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
  have hr : Nat.card φ.range ≤ 2 := by
    have h := Subgroup.card_le_card_group (H := φ.range)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  calc Nat.card ↥(μ (W := 𝕎[v])).range = Nat.card φ.ker * Nat.card φ.range :=
        (Subgroup.card_ker_mul_card_range φ).symm
    _ ≤ Nat.card φ.ker * 2 := Nat.mul_le_mul_left _ hr
    _ = 2 * Nat.card ↥((μ (W := 𝕎[v])).range ⊓ (W.par v q₀).ker) := by rw [hT, mul_comm]

/-- **(c) One simple root and odd discriminant valuation.** If the coefficients of `W` are
`v`-integral, `f` has a root `ρ ∈ F_v` with `f'(ρ)` a unit, and the valuation of `disc f` is
odd, then the local image of the descent map consists of unramified classes (no condition on
the residue characteristic). -/
theorem range_μ_le_selmerGroupA_empty_of_simple_root {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq F_[v]] (hW : W.IsIntegralAt (v.valuation F)) {ρ : F_[v]}
    (hρ : 𝕎[v].f.eval ρ = 0) (hρ' : Valued.v ((derivative 𝕎[v].f).eval ρ) = 1) {k : ℕ}
    (hd : v.valuation F W.f.discr = WithZero.exp (-(2 * (k : ℤ) + 1))) :
    (μ (W := 𝕎[v])).range ≤ 𝕎[v].selmerGroupA 𝒪_[v] ∅ :=
  (W.key v hW hρ hρ').2 k hd

end NumberField

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.card_range_μ_le_two_mul_of_simple_root
#print axioms WeierstrassCurve.Affine.range_μ_le_selmerGroupA_empty_of_simple_root
