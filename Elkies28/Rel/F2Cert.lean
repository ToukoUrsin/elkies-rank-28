/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
The statement expected from the F₂ linear algebra certificate, for the rows of
Elkies28/Rel/Data: if every row is a valid relation (product of the classes of its columns = 1) in a group killed
by 2, then every needed column (the degree-one primes of the prime table Elkies28.PTable and the bad-prime columns)
has trivial class.
-/
import Mathlib
import Elkies28.PTable
import Elkies28.Rel.Data.All

namespace Elkies28.Rel

/-- The conclusion of the F₂ certificate for the relation matrix Data.allChunks. -/
def F2Cert : Prop :=
  ∀ (V : Type) [CommGroup V] (cls : ℕ → V), (∀ x : V, x * x = 1) →
    (∀ ws ∈ Data.allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) →
    (∀ i < PTable.numEntries, cls (colId (PTable.entry i).1 (PTable.entry i).2) = 1) ∧
      ∀ c ∈ badCols, cls c = 1

end Elkies28.Rel
