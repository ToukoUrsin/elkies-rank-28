/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

This file uses EllipticCurves/SelmerGroup.lean and EllipticCurves/MordellWeil.lean of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
The statements and proofs here were written for this project in November 2026.
-/
/-
Elkies' rank-28 curve: the lower bound `28 ≤ rank E(ℚ)`, unconditional.

The 28 points `P_i = (X_i, Y_i)` of Elkies have independent images under the descent map
`μ : E(ℚ) → K^× / K^×2`, `μ(P_i) = X_i - θ`: if `∏_{i ∈ I} μ(P_i) = ∏_{i ∈ J} μ(P_i)` then
`∏_{i ∈ I} (X_i - θ) ∏_{i ∈ J} (X_i - θ)` is a square in `K`, so every product `psi L` of
quadratic characters at good pairs takes a value in `{0, 1}` on it
(`Lower.psi_prod_eq_zero_or_one`); for the dual product `L = Ls i₀` this value is
`(-1)^{[i₀ ∈ I] + [i₀ ∈ J]}` (`Lower.cert`), so `i₀ ∈ I ↔ i₀ ∈ J`.  Hence
`2^28 ≤ #im μ = 2^rank * #E(ℚ)[2] = 2^rank` (`card_range_μ`, `card_ker_nsmul_two`; `g` is
irreducible, so there is no rational 2-torsion).

Built on Michael Stoll's 2-descent library (`EllipticCurves/`, Apache-2.0).
-/
import Mathlib
import EllipticCurves.SelmerGroup
import EllipticCurves.MordellWeil
import Elkies28.Defs
import Elkies28.Model
import Elkies28.Lower.Character
import Elkies28.Lower.Data

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

open Lower

theorem f_eval_int (x : ℤ) : E.f.eval (x : ℚ) = ((gI x : ℤ) : ℚ) := by
  rw [eval_f (W := E), show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  simp only [gI]
  push_cast
  ring

/-- `g` has no rational root. -/
theorem eval_f_ne_zero (x : ℚ) : E.f.eval x ≠ 0 :=
  irreducible_f.not_isRoot_of_natDegree_ne_one (by rw [natDegree_f (W := E)]; norm_num)

theorem equation_pt (i : Fin 28) : E.Equation (xP i : ℚ) (yP i : ℚ) := by
  rw [equation_iff_eval_f_eq_sq (W := E), f_eval_int, ← onCurve i]
  push_cast
  ring

/-- The 28 points of Elkies on `E`. -/
noncomputable def pt (i : Fin 28) : E.Point :=
  .some (xP i : ℚ) (yP i : ℚ) (equation_iff_nonsingular.mp (equation_pt i))

/-- `X_i - θ` as a unit of `K`. -/
noncomputable def ptUnit (i : Fin 28) : Kˣ :=
  (isUnit_mk_sub_X_of_eval_f_ne_zero (W := E) (eval_f_ne_zero (xP i : ℚ))).unit

theorem coe_ptUnit (i : Fin 28) :
    ((ptUnit i : Kˣ) : K) = AdjoinRoot.of E.f (xP i : ℚ) - θ := by
  simp only [ptUnit, IsUnit.unit_spec, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem μ_pt (i : Fin 28) :
    μ (W := E) (Multiplicative.ofAdd (pt i)) = (QuotientGroup.mk (ptUnit i) : E.M) := by
  show E.μX (xP i : ℚ) = _
  exact μX_of_eval_f_ne_zero (W := E) (eval_f_ne_zero _)

/-- **Independence of the 28 classes** `μ(P_i) = X_i - θ` in `K^× / K^×2`. -/
theorem eq_of_prod_μ_eq (I J : Finset (Fin 28))
    (h : ∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)) =
      ∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) : I = J := by
  have h1 : (∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i))) *
      (∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) = 1 := by
    rw [h]
    exact WeierstrassCurve.Affine.M.mul_self _
  simp only [μ_pt] at h1
  rw [← QuotientGroup.mk_prod, ← QuotientGroup.mk_prod, ← QuotientGroup.mk_mul,
    Units.modPow.mk_eq_one_iff_isSquare] at h1
  obtain ⟨S, hSdef⟩ : ∃ S : Multiset ℤ, S = I.val.map xP + J.val.map xP := ⟨_, rfl⟩
  have e : Units.coeHom K ((∏ i ∈ I, ptUnit i) * ∏ i ∈ J, ptUnit i) =
      (S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod := by
    rw [map_mul, map_prod, map_prod, hSdef, Multiset.map_add, Multiset.prod_add,
      Multiset.map_map, Multiset.map_map]
    simp only [Units.coeHom_apply, coe_ptUnit] <;> rfl
  have hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod) := by
    rw [← e]
    exact h1
  have hpsi : ∀ i₀ : Fin 28, (S.map (psi (Ls.getD i₀ []))).prod =
      (if i₀ ∈ I then (-1 : ℤ) else 1) * (if i₀ ∈ J then (-1 : ℤ) else 1) := by
    intro i₀
    have hf : ∀ T : Finset (Fin 28), (T.val.map (psi (Ls.getD i₀ []) ∘ xP)).prod =
        if i₀ ∈ T then (-1 : ℤ) else 1 := by
      intro T
      refine Eq.trans ?_ (Finset.prod_ite_eq' T i₀ (fun _ => (-1 : ℤ)))
      show (T.val.map (psi (Ls.getD i₀ []) ∘ xP)).prod =
        (T.val.map fun x => if x = i₀ then (-1 : ℤ) else 1).prod
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => cert i₀ i)
    rw [hSdef, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, hf, hf]
  ext i₀
  have key := psi_prod_eq_zero_or_one (Ls.getD i₀ []) (Ls_good i₀) S hS
  rw [hpsi i₀] at key
  by_cases hI : i₀ ∈ I <;> by_cases hJ : i₀ ∈ J
  · exact iff_of_true hI hJ
  · rw [if_pos hI, if_neg hJ] at key
    norm_num at key
  · rw [if_neg hI, if_pos hJ] at key
    norm_num at key
  · exact iff_of_false hI hJ

/-- The `2^28` subset products of the `μ(P_i)`, as elements of the image of `μ`. -/
noncomputable def rangeElt (I : Finset (Fin 28)) : (μ (W := E)).range :=
  ⟨∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)),
    prod_mem fun i _ => MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩

theorem rangeElt_injective : Function.Injective rangeElt := fun I J h =>
  eq_of_prod_μ_eq I J (congrArg Subtype.val h)

/-- **Elkies' curve has rank at least 28** (model `E`), unconditionally. -/
theorem twentyeight_le_finrank : 28 ≤ Module.finrank ℤ E.Point := by
  have hcard := card_range_μ (W := E)
  have hempty : IsEmpty {x : ℚ // E.f.eval x = 0} := ⟨fun x => eval_f_ne_zero x.1 x.2⟩
  have h0 : Nat.card {x : ℚ // E.f.eval x = 0} = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
  have hker : Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 1 := by
    have h2 := card_ker_nsmul_two (W := E)
    rw [h0] at h2
    exact h2
  rw [hker, mul_one] at hcard
  have hfin : Finite (μ (W := E)).range :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hle := Nat.card_le_card_of_injective rangeElt rangeElt_injective
  have hfs : Nat.card (Finset (Fin 28)) = 2 ^ 28 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hfs, hcard] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

/-- **Elkies' curve has rank at least 28** (model `elkies28`), unconditionally. -/
theorem twentyeight_le_finrank_elkies28 : 28 ≤ Module.finrank ℤ elkies28.Point := by
  rw [finrank_elkies28_eq]
  exact twentyeight_le_finrank

end Elkies28

#print axioms Elkies28.twentyeight_le_finrank
#print axioms Elkies28.twentyeight_le_finrank_elkies28
