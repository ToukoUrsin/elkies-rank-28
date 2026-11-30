/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

COPIED STATEMENT.  The statement of `rank_elkies28` is the statement of
`EllipticCurveRank.WeierstrassCurve.rank_elkies28` in FormalConjectures/Wikipedia/EllipticCurveRank.lean of
google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit
d0fda0934a9d758a213534fe0c14936c4386f777, Copyright 2025 The Formal Conjectures Authors, licensed under
the Apache License, Version 2.0, where it has no proof (`sorry`).  Changes made here, November 2026: the
namespace is `Elkies28`, `finrank` is written `Module.finrank`, and the proof is new.
-/
import Elkies28.Upstream
import Elkies28.MainCond
import Elkies28.ClassGroupBound

/-!
# The Elkies curve has rank exactly 28

`Elkies28.rank_elkies28 : Module.finrank ℤ elkies28.Point = 28`, for the curve
`elkies28 : y² + xy + y = x³ - x² + a₄ x + a₆` of Elkies (2006), verbatim the curve and the statement
`EllipticCurveRank.WeierstrassCurve.rank_elkies28` of formal-conjectures.

The proof follows Klagsbrun, Sherman and Weigandt (arXiv:1606.07178): a 2-descent whose only
conditional input is that the class group of the totally real cubic field `K = ℚ[x]/(g)` is generated
by the prime ideals of norm at most `6 log² |d_K| < 601320`. That bound is of the type of Bach's; Bach's published constant for a cubic
field is 12, and Klagsbrun, Sherman and Weigandt used 12. The constant 6 for totally real fields is the
theorem `classGroup_generators_six_of_totallyReal` of `BachClassGroup`, proved there from the four axioms
of `BachClassGroup/Upstream.lean`. These are statements of theorems of AxiomMath/erh-totally-real: one of
them, GRH for the Hecke L-functions used, rests there on three theorems of the literature taken as axioms;
the other three are proved there outright. No other axiom is used.

* `twentyeight_le_finrank` (`Lower.lean`): 28 independent points, unconditional.
* `finrank_point_le_of_classGroup` (`UpperLocal.lean`): `rank ≤ 28` from `#Cl(𝓞 K)[2] ≤ 2^20`, unconditional.
* `card_classGroup_two_torsion_le` (`ClassGroupBound.lean`): `#Cl(𝓞 K)[2] ≤ 2^20`, under the upstream axioms.
-/

namespace Elkies28

/-- **The Elkies curve has rank exactly 28** (under the upstream GRH axioms of `Upstream.lean`). -/
theorem rank_elkies28 : Module.finrank ℤ elkies28.Point = 28 :=
  rank_elkies28_of_classGroup card_classGroup_two_torsion_le

/-- The same statement for the short model `E : y² = g(x)`. -/
theorem rank_E : Module.finrank ℤ E.Point = 28 :=
  finrank_E_eq_of_classGroup card_classGroup_two_torsion_le

end Elkies28

#print axioms Elkies28.rank_elkies28
