/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.Upstream
import Elkies28.UpperLocal
import Elkies28.Primes
import Elkies28.Model
import Elkies28.Lower

/-!
# Elkies' curve has rank exactly 28, given the 2-rank bound for the class group of its cubic field

Everything except the class-group bound `#Cl(𝓞 K)[2] ≤ 2^20` is proved here without any hypothesis and
without the GRH axioms: the lower bound `28 ≤ rank`, the local analysis at the bad primes, the
2-Selmer bound and the change of model.
-/

open NumberField

namespace Elkies28

/-- The 2-descent: if the class group of `K = ℚ[x]/(g)` has at most `2^20` elements of order dividing 2,
then `E(ℚ)` has rank exactly 28 (`E : y² = g(x)` is the short model of the Elkies curve). -/
theorem finrank_E_eq_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ E.Point = 28 :=
  le_antisymm (finrank_point_le_of_classGroup hcl squarefree_cofactor_int) twentyeight_le_finrank

/-- The Elkies curve has rank exactly 28, given `#Cl(𝓞 K)[2] ≤ 2^20`. -/
theorem rank_elkies28_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ elkies28.Point = 28 :=
  finrank_elkies28_eq.trans (finrank_E_eq_of_classGroup hcl)

end Elkies28

#print axioms Elkies28.rank_elkies28_of_classGroup
