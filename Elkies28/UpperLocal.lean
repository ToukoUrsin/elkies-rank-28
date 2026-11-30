/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.Upper
import Elkies28.Local

/-!
# The upper bound `rank E(ℚ) ≤ 28` from the 2-rank of the class group

Combines the global Selmer bound (`Elkies28/Upper.lean`) with the eight local index bounds
(`Elkies28/Local/Bad.lean`).  Remaining inputs: the class-group bound `hcl` and the squarefreeness `hsqf`
of the cofactor of the discriminant.
-/

open NumberField

namespace Elkies28

theorem finrank_point_le_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20)
    (hsqf : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ)) :
    Module.finrank ℤ E.Point ≤ 28 := by
  classical
  exact finrank_point_le hcl hsqf range_μ_le_unramified_two card_range_μ_le_three card_range_μ_le_five
    card_range_μ_le_seven card_range_μ_le_eleven card_range_μ_le_thirteen range_μ_le_unramified_17
    range_μ_le_unramified_19

end Elkies28

#print axioms Elkies28.finrank_point_le_of_classGroup
