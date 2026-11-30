/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Elkies' rank-28 curve: the local images of the 2-descent map at the bad primes
2, 3, 5, 7, 11, 13, 17, 19 (index of the unramified classes at most 1, 4, 2, 2, 2, 2, 1, 1).
-/
import Mathlib
import EllipticCurves.SelmerGroup
import Elkies28.Defs
import Elkies28.Local.Places
import Elkies28.Local.SimpleRoot

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField WithZero

namespace Elkies28

-- The final theorems take `E.IsElliptic` and `Fact (Nat.Prime p)` as instance arguments on purpose:
-- the instances are declared by other files (Upper.lean), and Prop-valued instances unify.
set_option linter.concreteInstances false

local notation "Qp" p:max => HeightOneSpectrum.adicCompletion ℚ (vp p)
local notation "Zp" p:max => HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)
local notation "Ep" p:max =>
  WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p)))

/-! ### Generic preparations -/

private lemma gZ_eval (a : ℤ) : gZ.eval a = a ^ 3 - 3 * a ^ 2 - 321084198649208425360531331349416684014883684994863304024 * a
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  simp only [gZ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

lemma gZ_derivative_eval (a : ℤ) : (derivative gZ).eval a =
    3 * a ^ 2 - 6 * a - 321084198649208425360531331349416684014883684994863304024 := by
  simp [gZ]
  ring

/-- The discriminant of the cubic g, as an integer. -/
private lemma discr_f_E : E.f.discr =
    ((916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) : ℚ) := by
  rw [E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  norm_num

/-- A cubic has at most three roots. -/
private lemma card_roots_le_three {K : Type*} [Field K] (W : Affine K) :
    Nat.card {x : K // W.f.eval x = 0} ≤ 3 := by
  classical
  have e : {x : K // W.f.eval x = 0} ≃ ↥W.f.roots.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Multiset.mem_toFinset, mem_roots W.f_ne_zero, IsRoot.def]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  calc W.f.roots.toFinset.card ≤ Multiset.card W.f.roots := Multiset.toFinset_card_le _
    _ ≤ W.f.natDegree := W.f.card_roots'
    _ = 3 := W.natDegree_f

section Generic

variable (p : ℕ) [Fact p.Prime]

/-- E has p-integral coefficients for every prime p. -/
lemma isIntegralAt_E : E.IsIntegralAt ((vp p).valuation ℚ) := by
  refine isIntegralAt_of_isCharNeTwoNF ?_ ?_ ?_
  · have h := valuation_intCast_le_one p (-3)
    have e : ((-3 : ℤ) : ℚ) = E.a₂ := by
      rw [show E.a₂ = -3 from rfl]; norm_num
    rw [e] at h
    exact h
  · have h := valuation_intCast_le_one p (-321084198649208425360531331349416684014883684994863304024)
    have e : ((-321084198649208425360531331349416684014883684994863304024 : ℤ) : ℚ) = E.a₄ := by
      rw [show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl]; norm_num
    rw [e] at h
    exact h
  · have h := valuation_intCast_le_one p 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
    have e : ((2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 : ℤ) : ℚ) = E.a₆ := by
      rw [show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]; norm_num
    rw [e] at h
    exact h

lemma valuation_discr_f_E {k : ℕ} {m : ℤ}
    (h : (916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) = (p : ℤ) ^ k * m) (hm : ¬ (p : ℤ) ∣ m) :
    (vp p).valuation ℚ E.f.discr = exp (-(k : ℤ)) := by
  rw [discr_f_E]
  exact valuation_intCast_of_eq_pow_mul p h hm

private lemma valued_intCast (n : ℤ) :
    Valued.v ((n : Zp p) : Qp p) = (vp p).valuation ℚ (n : ℚ) := by
  have h : Valued.v (algebraMap ℚ (Qp p) (n : ℚ)) = (vp p).valuation ℚ (n : ℚ) :=
    (vp p).valuedAdicCompletion_eq_valuation' _
  rw [map_intCast] at h
  exact h

private lemma isUnit_intCast_iff (n : ℤ) : IsUnit (n : Zp p) ↔ ¬ (p : ℤ) ∣ n := by
  have h := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (a := (n : Zp p))
  have h2 : Valued.v ((n : Zp p) : Qp p) = (vp p).valuation ℚ (n : ℚ) := valued_intCast p n
  exact h.trans ((iff_of_eq (congrArg (· = 1) h2)).trans (valuation_intCast_eq_one_iff p n))

private lemma intCast_mem_maximalIdeal_iff (n : ℤ) :
    (n : Zp p) ∈ IsLocalRing.maximalIdeal (Zp p) ↔ (p : ℤ) ∣ n := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_intCast_iff, not_not]

/-- **Hensel**: a simple root of g modulo p lifts to a root ρ of g in the p-adic completion
with g'(ρ) a unit. -/
theorem exists_simple_root (a₀ : ℤ) (h0 : (p : ℤ) ∣ gZ.eval a₀)
    (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    ∃ ρ : Qp p, (Ep p).f.eval ρ = 0 ∧ Valued.v ((derivative (Ep p).f).eval ρ) = 1 := by
  set G : (Zp p)[X] := gZ.map (Int.castRingHom (Zp p)) with hG
  have hGm : G.Monic := gZ_monic.map _
  have hf : (Ep p).f = G.map (algebraMap (Zp p) (Qp p)) := by
    rw [E.baseChange_f (Qp p), f_eq_map, hG, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ ↦ gZ.map φ) (RingHom.ext_int _ _)
  have e0 : G.eval (a₀ : Zp p) = ((gZ.eval a₀ : ℤ) : Zp p) :=
    eval_intCast_map (Int.castRingHom (Zp p)) gZ a₀
  have e1 : (derivative G).eval (a₀ : Zp p) = (((derivative gZ).eval a₀ : ℤ) : Zp p) := by
    rw [hG, derivative_map]
    exact eval_intCast_map (Int.castRingHom (Zp p)) (derivative gZ) a₀
  have hu0 : IsUnit ((derivative G).eval (a₀ : Zp p)) := by
    rw [e1]
    exact (isUnit_intCast_iff p _).mpr h1
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian G hGm (a₀ : Zp p)
    (by rw [e0]; exact (intCast_mem_maximalIdeal_iff p _).mpr h0) hu0
  have hu : IsUnit ((derivative G).eval a) := by
    by_contra hnu
    have hm : (derivative G).eval a ∈ IsLocalRing.maximalIdeal (Zp p) :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have hd : (derivative G).eval a - (derivative G).eval (a₀ : Zp p) ∈
        IsLocalRing.maximalIdeal (Zp p) := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a (a₀ : Zp p) (derivative G)
      rw [hc]
      exact Ideal.mul_mem_right c _ haa
    have h3 := sub_mem hm hd
    rw [sub_sub_cancel] at h3
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h3) hu0
  refine ⟨algebraMap (Zp p) (Qp p) a, ?_, ?_⟩
  · rw [hf, eval_map, eval₂_at_apply, show G.eval a = 0 from ha, map_zero]
  · rw [hf, derivative_map, eval_map, eval₂_at_apply]
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu

/-- Index at most 2 at a prime p where g has a simple root modulo p. -/
theorem card_range_μ_le_two_mul_of_root [E.IsElliptic] [DecidableEq (Qp p)] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    Nat.card ↥(μ (W := Ep p)).range ≤
      2 * Nat.card ↥((μ (W := Ep p)).range ⊓ (Ep p).selmerGroupA (Zp p) ∅) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  exact card_range_μ_le_two_mul_of_simple_root E (isIntegralAt_E p) hρ hρ'

/-- The local image is unramified at a prime p where g has a simple root modulo p and
the p-adic valuation of disc g is odd. -/
theorem range_μ_le_unramified_of_root [E.IsElliptic] [DecidableEq (Qp p)] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) {k : ℕ} {m : ℤ}
    (h : (916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000 : ℤ) = (p : ℤ) ^ (2 * k + 1) * m) (hm : ¬ (p : ℤ) ∣ m) :
    (μ (W := Ep p)).range ≤ (Ep p).selmerGroupA (Zp p) ∅ := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  refine range_μ_le_selmerGroupA_empty_of_simple_root E (isIntegralAt_E p) hρ hρ' (k := k) ?_
  have hk : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
  rw [valuation_discr_f_E p h hm, hk]

end Generic

/-! ### The eight bad primes -/

/-- **p = 2**: the local image is unramified (simple root of g mod 2 at 1, and
v_2(disc g) = 23 is odd). -/
theorem range_μ_le_unramified_two [E.IsElliptic] [DecidableEq (Qp 2)] :
    (μ (W := Ep 2)).range ≤ (Ep 2).selmerGroupA (Zp 2) ∅ :=
  range_μ_le_unramified_of_root 2 1 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 11)
    (m := 109307106737705217581291091057831630380052808295312224043347870597374131356600757126598176991493670078485625144141156052684665245075111459275015783858273784171875)
    (by norm_num) (by norm_num)

/-- **p = 3**: index at most 4, since the local image has at most `#E(ℚ₃)[2] ≤ 4` elements. -/
theorem card_range_μ_le_three [E.IsElliptic] [DecidableEq (Qp 3)] :
    Nat.card ↥(μ (W := Ep 3)).range ≤
      4 * Nat.card ↥((μ (W := Ep 3)).range ⊓ (Ep 3).selmerGroupA (Zp 3) ∅) := by
  have hc : Nat.card ↥(μ (W := Ep 3)).range = Nat.card {x : Qp 3 // (Ep 3).f.eval x = 0} + 1 := by
    rw [E.card_range_μ_adicCompletion_of_two_notMem (v := vp 3) (two_notMem_vp (by norm_num)),
      (Ep 3).card_ker_nsmul_two]
  have h3 := card_roots_le_three (Ep 3)
  have hfin : Finite ↥(μ (W := Ep 3)).range := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  have hfin' : Finite ↥((μ (W := Ep 3)).range ⊓ (Ep 3).selmerGroupA (Zp 3) ∅) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have hpos : 0 < Nat.card ↥((μ (W := Ep 3)).range ⊓ (Ep 3).selmerGroupA (Zp 3) ∅) := Nat.card_pos
  omega

/-- **p = 5**: index at most 2 (simple root of g mod 5 at 2). -/
theorem card_range_μ_le_five [Fact (Nat.Prime 5)] [E.IsElliptic] [DecidableEq (Qp 5)] :
    Nat.card ↥(μ (W := Ep 5)).range ≤
      2 * Nat.card ↥((μ (W := Ep 5)).range ⊓ (Ep 5).selmerGroupA (Zp 5) ∅) :=
  card_range_μ_le_two_mul_of_root 5 2 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

/-- **p = 7**: index at most 2 (simple root of g mod 7 at 3). -/
theorem card_range_μ_le_seven [Fact (Nat.Prime 7)] [E.IsElliptic] [DecidableEq (Qp 7)] :
    Nat.card ↥(μ (W := Ep 7)).range ≤
      2 * Nat.card ↥((μ (W := Ep 7)).range ⊓ (Ep 7).selmerGroupA (Zp 7) ∅) :=
  card_range_μ_le_two_mul_of_root 7 3 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

/-- **p = 11**: index at most 2 (simple root of g mod 11 at 9). -/
theorem card_range_μ_le_eleven [Fact (Nat.Prime 11)] [E.IsElliptic] [DecidableEq (Qp 11)] :
    Nat.card ↥(μ (W := Ep 11)).range ≤
      2 * Nat.card ↥((μ (W := Ep 11)).range ⊓ (Ep 11).selmerGroupA (Zp 11) ∅) :=
  card_range_μ_le_two_mul_of_root 11 9 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

/-- **p = 13**: index at most 2 (simple root of g mod 13 at 7). -/
theorem card_range_μ_le_thirteen [Fact (Nat.Prime 13)] [E.IsElliptic] [DecidableEq (Qp 13)] :
    Nat.card ↥(μ (W := Ep 13)).range ≤
      2 * Nat.card ↥((μ (W := Ep 13)).range ⊓ (Ep 13).selmerGroupA (Zp 13) ∅) :=
  card_range_μ_le_two_mul_of_root 13 7 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

/-- **p = 17**: the local image is unramified (simple root of g mod 17 at 6, and
v_17(disc g) = 5 is odd). -/
theorem range_μ_le_unramified_17 [Fact (Nat.Prime 17)] [E.IsElliptic] [DecidableEq (Qp 17)] :
    (μ (W := Ep 17)).range ≤ (Ep 17).selmerGroupA (Zp 17) ∅ :=
  range_μ_le_unramified_of_root 17 6 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := 645793534163488217365663652590686863014482464141475152151111199279996096290705306265517217787608000502688047436568369063081003475814142260922101031723466752000000)
    (by norm_num) (by norm_num)

/-- **p = 19**: the local image is unramified (simple root of g mod 19 at 4, and
v_19(disc g) = 3 is odd). -/
theorem range_μ_le_unramified_19 [Fact (Nat.Prime 19)] [E.IsElliptic] [DecidableEq (Qp 19)] :
    (μ (W := Ep 19)).range ≤ (Ep 19).selmerGroupA (Zp 19) ∅ :=
  range_μ_le_unramified_of_root 19 4 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := 133683404291699648614106880999628936763253248008240630574109971435500425323083826219308715599396374510824485051631965999824902223670949203698217175185856004096000000)
    (by norm_num) (by norm_num)

end Elkies28

#print axioms Elkies28.range_μ_le_unramified_two
#print axioms Elkies28.card_range_μ_le_three
#print axioms Elkies28.card_range_μ_le_five
#print axioms Elkies28.card_range_μ_le_seven
#print axioms Elkies28.card_range_μ_le_eleven
#print axioms Elkies28.card_range_μ_le_thirteen
#print axioms Elkies28.range_μ_le_unramified_17
#print axioms Elkies28.range_μ_le_unramified_19
