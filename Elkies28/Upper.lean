/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

ADAPTED MATERIAL.  The final assembly in this file imitates EllipticCurves/RankExample.lean of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
Changes made here, November 2026: rewritten for the Elkies curve, with the local index bounds, the
class-group bound and the squarefreeness of the cofactor of the discriminant as hypotheses.
-/
/-
Elkies' rank-28 curve: the upper bound `rank E(ℚ) ≤ 28` from
* the 2-torsion of the class group of the cubic field `K = ℚ[X]/(g)` (`≤ 2^20`),
* the local index bounds at the bad primes `2, 3, 5, 7, 11, 13, 17, 19` (proved in `Elkies28/Local/Bad.lean`),
* squarefreeness of the cofactor `48463 * 20650099 * P45 * P78` of `disc g`,
all as named hypotheses: `2^rank ≤ #Sel₂(E) ≤ 2^6 * 4 * 2^20 = 2^28`.

Built on Michael Stoll's 2-descent library (`EllipticCurves/`, Apache-2.0); the final assembly
imitates `EllipticCurves/RankExample.lean`.
-/
import Mathlib
import EllipticCurves.SelmerGroup
import EllipticCurves.MordellWeil
import Elkies28.Defs
import Elkies28.Descent
import Elkies28.Units
import Elkies28.Local.Places

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

/-- **Mordell-Weil** for `E`. -/
instance instIsAddFGPoint_descent : IsAddFG E.Point := fg_point_of_numberField

instance fact_prime_5_descent : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_7_descent : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_11_descent : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_13_descent : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_17_descent : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_19_descent : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-! ### The places where `disc g` vanishes to order at least `2` -/

/-- `disc g = 2^23 3^6 5^6 7^4 11^2 13^4 17^5 19^3 * (48463 * 20650099 * P45 * P78)`, as the
image of an element of `𝓞 ℚ`. -/
lemma discr_f_E_eq : E.f.discr =
    algebraMap (𝓞 ℚ) ℚ (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3) *
    algebraMap (𝓞 ℚ) ℚ (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413) := by
  rw [E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  simp only [map_mul, map_pow, map_ofNat]
  norm_num

/-- Squarefreeness transfers from `ℤ` to `𝓞 ℚ`. -/
lemma squarefree_cofactor
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ)) :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : 𝓞 ℚ) := by
  have h := hsqf.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toMulEquiv
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_mul, map_ofNat] using h

/-- A finite place of `ℚ` not above `2 · 3 · 5 · 7 · 11 · 13 · 17 · 19 = 9699690` is not in
`E.discBadPrimes`: the coefficients of `g` are integers and `disc g` vanishes to order at most
`1` there, given that the cofactor `48463 * 20650099 * P45 * P78` is squarefree. -/
theorem notMem_discBadPrimes
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (9699690 : 𝓞 ℚ) ∉ v.asIdeal) :
    v ∉ E.discBadPrimes (𝓞 ℚ) := by
  intro hmem
  rw [discBadPrimes] at hmem
  rcases hmem with ((hd | hd) | hd) | hd <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hd
  · apply hd
    have hA : (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 : 𝓞 ℚ) ∉ v.asIdeal := by
      intro hA
      apply hv
      apply v.isPrime.mem_of_pow_mem 23
      have hk : (9699690 : 𝓞 ℚ) ^ 23 = (2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3) *
          (3 ^ 17 * 5 ^ 17 * 7 ^ 19 * 11 ^ 21 * 13 ^ 19 * 17 ^ 18 * 19 ^ 20) := by
        norm_num
      rw [hk]
      exact Ideal.mul_mem_right _ _ hA
    rw [discr_f_E_eq, map_mul (v.valuation ℚ), v.valuation_eq_one_iff_notMem.mpr hA, one_mul]
    exact v.exp_neg_one_le_valuation_algebraMap
      (v.notMem_pow_two_of_squarefree (squarefree_cofactor hsqf))
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₂ = algebraMap (𝓞 ℚ) ℚ (-3) by rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₄ = algebraMap (𝓞 ℚ) ℚ
      (-321084198649208425360531331349416684014883684994863304024) by
        rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₆ = algebraMap (𝓞 ℚ) ℚ
      2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 by
        rw [map_ofNat]; rfl]
    exact v.valuation_le_one _

lemma eq_of_prime_of_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ 9699690) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have h' : p ∣ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 := h
  simp only [Nat.Prime.dvd_mul hp] at h'
  rcases h' with ((((((h | h) | h) | h) | h) | h) | h) | h
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
    omega

/-- The eight bad places `vp 2, vp 3, vp 5, vp 7, vp 11, vp 13, vp 17, vp 19`. -/
noncomputable def badPlace : Fin 8 → HeightOneSpectrum (𝓞 ℚ) :=
  ![vp 2, vp 3, vp 5, vp 7, vp 11, vp 13, vp 17, vp 19]

/-- The bounds `1, 4, 2, 2, 2, 2, 1, 1` for the local indices `[im μ_p : im μ_p ∩ unramified]`. -/
def badIndex : Fin 8 → ℕ := ![1, 4, 2, 2, 2, 2, 1, 1]

lemma prod_badIndex : ∏ i : Fin 8, badIndex i = 2 ^ 6 := by
  simp [Fin.prod_univ_eight, badIndex]

/-- **`E.discBadPrimes (𝓞 ℚ) ⊆ {vp 2, vp 3, vp 5, vp 7, vp 11, vp 13, vp 17, vp 19}`**, given that
the cofactor `48463 * 20650099 * P45 * P78` of `disc g` is squarefree. -/
theorem exists_badPlace_eq_of_mem_discBadPrimes
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∈ E.discBadPrimes (𝓞 ℚ)) :
    ∃ i ∈ (Finset.univ : Finset (Fin 8)), badPlace i = v := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_vp v
  have hdvd : p ∣ 9699690 := by
    by_contra hnd
    refine notMem_discBadPrimes hsqf (vp p) (fun hmem ↦ hnd ?_) hv
    have h := (natCast_mem_vp_iff p 9699690).mp (by rwa [Nat.cast_ofNat])
    exact h
  rcases eq_of_prime_of_dvd hp.out hdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, Finset.mem_univ _, rfl⟩, ⟨1, Finset.mem_univ _, rfl⟩, ⟨2, Finset.mem_univ _, rfl⟩,
    ⟨3, Finset.mem_univ _, rfl⟩, ⟨4, Finset.mem_univ _, rfl⟩, ⟨5, Finset.mem_univ _, rfl⟩,
    ⟨6, Finset.mem_univ _, rfl⟩, ⟨7, Finset.mem_univ _, rfl⟩]

/-! ### The Selmer bound and the rank bound -/

/- Notation as in `Elkies28/Local/Bad.lean`: `Qp p`, `Zp p` are the completion of
`ℚ` at `vp p` and its valuation ring, `Ep p` the base change of `E` to `Qp p`; these are
literally Stoll's `F_[v]`, `𝒪_[v]`, `𝕎[v]` for `W = E`, `v = vp p`. -/
local notation "Qp" p:max => HeightOneSpectrum.adicCompletion ℚ (vp p)
local notation "Zp" p:max => HeightOneSpectrum.adicCompletionIntegers ℚ (vp p)
local notation "Ep" p:max =>
  WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (vp p)))

open scoped Classical in
/-- **The 2-Selmer group of `E` has at most `2^28` elements**, given the class group bound
`#Cl(𝓞 K)[2] ≤ 2^20`, the local index bounds `1, 4, 2, 2, 2, 2, 1, 1` at
`p = 2, 3, 5, 7, 11, 13, 17, 19`, and squarefreeness of the cofactor of `disc g`. -/
theorem card_selmerGroup₂_le
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (h2 : (μ (W := Ep 2)).range ≤ (Ep 2).selmerGroupA (Zp 2) ∅)
    (h3 : Nat.card ↥(μ (W := Ep 3)).range ≤
      4 * Nat.card ↥((μ (W := Ep 3)).range ⊓ (Ep 3).selmerGroupA (Zp 3) ∅))
    (h5 : Nat.card ↥(μ (W := Ep 5)).range ≤
      2 * Nat.card ↥((μ (W := Ep 5)).range ⊓ (Ep 5).selmerGroupA (Zp 5) ∅))
    (h7 : Nat.card ↥(μ (W := Ep 7)).range ≤
      2 * Nat.card ↥((μ (W := Ep 7)).range ⊓ (Ep 7).selmerGroupA (Zp 7) ∅))
    (h11 : Nat.card ↥(μ (W := Ep 11)).range ≤
      2 * Nat.card ↥((μ (W := Ep 11)).range ⊓ (Ep 11).selmerGroupA (Zp 11) ∅))
    (h13 : Nat.card ↥(μ (W := Ep 13)).range ≤
      2 * Nat.card ↥((μ (W := Ep 13)).range ⊓ (Ep 13).selmerGroupA (Zp 13) ∅))
    (h17 : (μ (W := Ep 17)).range ≤ (Ep 17).selmerGroupA (Zp 17) ∅)
    (h19 : (μ (W := Ep 19)).range ≤ (Ep 19).selmerGroupA (Zp 19) ∅) :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 ^ 28 := by
  have key := E.card_selmerGroup₂_le_prod_mul_card_of_family (Finset.univ : Finset (Fin 8))
    badPlace (exists_badPlace_eq_of_mem_discBadPrimes hsqf) badIndex ?_
  · rw [prod_badIndex] at key
    refine key.trans ?_
    calc 2 ^ 6 * Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M)
        ≤ 2 ^ 6 * (4 * 2 ^ 20) :=
          Nat.mul_le_mul_left _ (card_selmerGroupA_empty_inf_ker_le.trans
            (Nat.mul_le_mul_left _ hcl))
      _ = 2 ^ 28 := by norm_num
  · intro i _
    fin_cases i
    · exact card_le_one_mul_card_inf_of_le h2
    · exact h3
    · exact h5
    · exact h7
    · exact h11
    · exact h13
    · exact card_le_one_mul_card_inf_of_le h17
    · exact card_le_one_mul_card_inf_of_le h19

open scoped Classical in
/-- **The rank of Elkies' curve is at most `28`** (in the model `E`), given the class group
bound `#Cl(𝓞 K)[2] ≤ 2^20`, the local index bounds at the eight bad primes, and squarefreeness
of the cofactor of `disc g`: `2^rank ≤ #(E(ℚ)/2E(ℚ)) ≤ #Sel₂(E) ≤ 2^28`. -/
theorem finrank_point_le
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ))
    (h2 : (μ (W := Ep 2)).range ≤ (Ep 2).selmerGroupA (Zp 2) ∅)
    (h3 : Nat.card ↥(μ (W := Ep 3)).range ≤
      4 * Nat.card ↥((μ (W := Ep 3)).range ⊓ (Ep 3).selmerGroupA (Zp 3) ∅))
    (h5 : Nat.card ↥(μ (W := Ep 5)).range ≤
      2 * Nat.card ↥((μ (W := Ep 5)).range ⊓ (Ep 5).selmerGroupA (Zp 5) ∅))
    (h7 : Nat.card ↥(μ (W := Ep 7)).range ≤
      2 * Nat.card ↥((μ (W := Ep 7)).range ⊓ (Ep 7).selmerGroupA (Zp 7) ∅))
    (h11 : Nat.card ↥(μ (W := Ep 11)).range ≤
      2 * Nat.card ↥((μ (W := Ep 11)).range ⊓ (Ep 11).selmerGroupA (Zp 11) ∅))
    (h13 : Nat.card ↥(μ (W := Ep 13)).range ≤
      2 * Nat.card ↥((μ (W := Ep 13)).range ⊓ (Ep 13).selmerGroupA (Zp 13) ∅))
    (h17 : (μ (W := Ep 17)).range ≤ (Ep 17).selmerGroupA (Zp 17) ∅)
    (h19 : (μ (W := Ep 19)).range ≤ (Ep 19).selmerGroupA (Zp 19) ∅) :
    Module.finrank ℤ E.Point ≤ 28 := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfin : Finite (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) :=
    E.finite_selmerGroup₂
  have h := E.pow_rank_le_card_of_range_μ_le (E.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun v : InfinitePlace ℚ ↦ v.Completion))
  have hker : 0 < Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker := by
    rw [card_ker_nsmul_two]
    exact Nat.succ_pos _
  have hpow : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ 28 :=
    (Nat.le_mul_of_pos_right _ hker).trans
      (h.trans (card_selmerGroup₂_le hcl hsqf h2 h3 h5 h7 h11 h13 h17 h19))
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

end Elkies28

#print axioms Elkies28.card_selmerGroup₂_le
#print axioms Elkies28.finrank_point_le
