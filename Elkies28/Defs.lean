/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

COPIED DEFINITION.  The definition `elkies28` (the five coefficients of the Elkies curve) is copied from
`EllipticCurveRank.WeierstrassCurve.elkies28` in FormalConjectures/Wikipedia/EllipticCurveRank.lean of
google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit
d0fda0934a9d758a213534fe0c14936c4386f777, Copyright 2025 The Formal Conjectures Authors, licensed under
the Apache License, Version 2.0.  Changes made here, November 2026: the namespace is `Elkies28` and the
docstring is new.  The rest of the file is this project's.
-/
/-
Elkies' rank-28 curve: shared definitions.
-/
import Mathlib
import EllipticCurves.SelmerGroup

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

/-- The elliptic curve over ℚ of rank at least 28 found by Elkies in 2006
(verbatim the definition `EllipticCurveRank.WeierstrassCurve.elkies28` of formal-conjectures). -/
def elkies28 : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- The model `Y² = X³ - 3X² + a₄ X + a₆` of Elkies' curve with `a₁ = a₃ = 0`,
obtained from `elkies28` by `X = 4x`, `Y = 4(2y + x + 1)`. -/
def E : Affine ℚ where
  a₁ := 0
  a₂ := -3
  a₃ := 0
  a₄ := -321084198649208425360531331349416684014883684994863304024
  a₆ := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

instance : E.IsCharNeTwoNF := ⟨rfl, rfl⟩

/-- The cubic `g = X³ - 3X² + a₄X + a₆` over `ℤ`; `E` is `Y² = g(X)`. -/
noncomputable def gZ : ℤ[X] :=
  X ^ 3 - 3 * X ^ 2 - 321084198649208425360531331349416684014883684994863304024 * X
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

lemma gZ_monic : gZ.Monic := by
  unfold gZ
  monicity!

lemma f_eq_map : E.f = gZ.map (algebraMap ℤ ℚ) := by
  simp only [f, gZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl, map_neg, C_ofNat]
  ring

private lemma no_root_mod_23 : ∀ x : ZMod 23, ¬ (x ^ 3 + 20 * x ^ 2 + 12 * x + 11 = 0) := by
  decide

/-- `g` is irreducible over `ℚ`: it is monic and has no root modulo `23`. -/
lemma irreducible_f : Irreducible E.f := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have key : gZ = (X ^ 3 + 20 * X ^ 2 + 12 * X + 11) +
      23 * (-X ^ 2 - 13960182549965583711327449189105073218038421086733187132 * X
        + 95948832820954591908265699312391569738729584304192501874827153520116701074733199107) := by
    unfold gZ
    ring
  have h23 : (23 : (ZMod 23)[X]) = 0 := by
    have : ((23 : ℕ) : (ZMod 23)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, C_0]
    exact_mod_cast this
  have hmod : gZ.map (Int.castRingHom (ZMod 23)) = X ^ 3 + 20 * X ^ 2 + 12 * X + 11 := by
    rw [key, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h23, zero_mul, add_zero]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
  have hirr : Irreducible (gZ.map (Int.castRingHom (ZMod 23))) := by
    rw [hmod]
    have hdeg : (X ^ 3 + 20 * X ^ 2 + 12 * X + 11 : (ZMod 23)[X]).natDegree = 3 := by
      compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hdeg]; decide
    · simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
      exact no_root_mod_23 x
  rw [f_eq_map]
  exact gZ_monic.irreducible_map_fraction_map_of_irreducible_map (Int.castRingHom (ZMod 23)) hirr

instance instFactIrreducible : Fact (Irreducible E.f) := ⟨irreducible_f⟩

/-- The cubic field `K = ℚ[X]/(g)` (this is `E.A`, the étale algebra of the 2-descent). -/
abbrev K : Type := AdjoinRoot E.f

/-- The root `θ` of `g` in `K`. -/
noncomputable abbrev θ : K := AdjoinRoot.root E.f

end Elkies28
