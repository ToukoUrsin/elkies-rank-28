/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is part of the F₂ elimination certificate, computed by this project from the
relation rows of Elkies28/Rel/Data (column ids and row combinations).  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
import Elkies28.F2.Basic
import Elkies28.PTable.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Elkies28.Rel.F2D
open Elkies28.F2
/-- column id of the i-th entry of the prime table: p * 2^21 + r -/
noncomputable def needF (i : Nat) : Nat :=
  Nat.add (Nat.mul (Elkies28.PTable.entry i).1 2097152) (Elkies28.PTable.entry i).2
end Elkies28.Rel.F2D
