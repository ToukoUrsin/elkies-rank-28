/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PA5 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PA5
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PA5
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PA5.lits).length ≤ 256 * 6 := by decide +kernel

theorem s0 : subB ((List.flatten [P0033, P0034]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0034, P0035]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0035, P0036]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0036, P0037]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0037, P0038]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0038, P0039]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA5.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PA5.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PA5.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 6 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0033, P0034] (all_cons (hrows _ mem_P0033) (all_cons (hrows _ mem_P0034) (all_nil))) _ s0
  · exact valid_of_subR cls [P0034, P0035] (all_cons (hrows _ mem_P0034) (all_cons (hrows _ mem_P0035) (all_nil))) _ s1
  · exact valid_of_subR cls [P0035, P0036] (all_cons (hrows _ mem_P0035) (all_cons (hrows _ mem_P0036) (all_nil))) _ s2
  · exact valid_of_subR cls [P0036, P0037] (all_cons (hrows _ mem_P0036) (all_cons (hrows _ mem_P0037) (all_nil))) _ s3
  · exact valid_of_subR cls [P0037, P0038] (all_cons (hrows _ mem_P0037) (all_cons (hrows _ mem_P0038) (all_nil))) _ s4
  · exact valid_of_subR cls [P0038, P0039] (all_cons (hrows _ mem_P0038) (all_cons (hrows _ mem_P0039) (all_nil))) _ s5

end Elkies28.Rel.Link.PA5
