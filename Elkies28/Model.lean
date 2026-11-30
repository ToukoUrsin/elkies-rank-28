/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

This file uses EllipticCurves/VariableChange.lean and EllipticCurves/MordellWeil.lean of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
The statements and proofs here were written for this project in November 2026.
-/
/-
Elkies' rank-28 curve: the two models.

`elkies28` (`a₁ = a₃ = 1`, the definition of formal-conjectures) and `E`
(`Y² = X³ - 3X² + a₄X + a₆`) are related by `X = 4x`, `Y = 4(2y + x + 1)`; this gives an
additive isomorphism of the point groups, equality of the ranks, and Mordell-Weil for both.

Built on Michael Stoll's library (`EllipticCurves/`, Apache-2.0):
`WeierstrassCurve.Affine.Point.equivVariableChange` and `fg_point_of_numberField`.
-/
import Mathlib
import EllipticCurves.SelmerGroup
import EllipticCurves.VariableChange
import EllipticCurves.MordellWeil
import Elkies28.Defs

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

/-- `E` is an elliptic curve: `Δ = 16 disc g ≠ 0`. -/
theorem isElliptic_E_model : E.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.Δ_eq_discr_f, E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  norm_num

instance instIsEllipticE_model : E.IsElliptic := isElliptic_E_model

/-- The change of variables `(x, y) ↦ (4x, 8y + 4x + 4)` from `elkies28` to `E`:
`u = 2`, `r = 0`, `s = 1`, `t = 4`. -/
def modelChange : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 1, 4⟩

theorem modelChange_smul : modelChange • E = elkies28 := by
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, modelChange, E, elkies28, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    norm_num

instance instIsEllipticElkies28_model : elkies28.IsElliptic := by
  rw [← modelChange_smul]
  infer_instance

/-- The isomorphism `elkies28(ℚ) ≃ E(ℚ)`, `(x, y) ↦ (4x, 8y + 4x + 4)`. -/
noncomputable def pointEquiv : elkies28.Point ≃+ E.Point :=
  (Point.equivOfEq modelChange_smul.symm).trans (Point.equivVariableChange E modelChange)

theorem pointEquiv_some {x y : ℚ} (h : elkies28.Nonsingular x y) :
    ∃ h', pointEquiv (.some x y h) = .some (4 * x) (8 * y + 4 * x + 4) h' := by
  have key : ∀ X Y : ℚ, ∀ hXY : E.Nonsingular X Y, X = 4 * x → Y = 8 * y + 4 * x + 4 →
      pointEquiv (.some x y h) = .some X Y hXY →
      ∃ h', pointEquiv (.some x y h) = .some (4 * x) (8 * y + 4 * x + 4) h' := by
    intro X Y hXY hX hY hP
    subst hX hY
    exact ⟨hXY, hP⟩
  have h2 : (modelChange • E).toAffine.Nonsingular x y := by
    rw [modelChange_smul]
    exact h
  have e1 : pointEquiv (.some x y h) =
      Point.equivVariableChange E modelChange (.some x y h2) := by
    rw [pointEquiv, AddEquiv.trans_apply, Point.equivOfEq_some]
  refine key _ _ _ ?_ ?_ (e1.trans (Point.equivVariableChange_some E modelChange h2))
  · show (2 : ℚ) ^ 2 * x + 0 = 4 * x
    ring
  · show (2 : ℚ) ^ 3 * y + (2 : ℚ) ^ 2 * 1 * x + 4 = 8 * y + 4 * x + 4
    ring

/-- The two models have the same Mordell-Weil rank. -/
theorem finrank_elkies28_eq : Module.finrank ℤ elkies28.Point = Module.finrank ℤ E.Point :=
  pointEquiv.toIntLinearEquiv.finrank_eq

/-- **Mordell-Weil** for `E`. -/
instance instIsAddFGPointE_model : IsAddFG E.Point := fg_point_of_numberField

/-- **Mordell-Weil** for `elkies28`. -/
instance instIsAddFGPointElkies28_model : IsAddFG elkies28.Point := fg_point_of_numberField

end Elkies28

#print axioms Elkies28.finrank_elkies28_eq
#print axioms Elkies28.pointEquiv_some
