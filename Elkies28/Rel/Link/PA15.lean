/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PA15 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PA15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PA15
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PA15.lits).length ≤ 256 * 7 := by decide +kernel

theorem s0 : subB ((List.flatten [P0093, P0094]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0094, P0095]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0095, P0096]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0096, P0097]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0097, P0098]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0098, P0099]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem s6 : subB ((List.flatten [P0099]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA15.lits 6)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PA15.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PA15.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 7 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0093, P0094] (all_cons (hrows _ mem_P0093) (all_cons (hrows _ mem_P0094) (all_nil))) _ s0
  · exact valid_of_subR cls [P0094, P0095] (all_cons (hrows _ mem_P0094) (all_cons (hrows _ mem_P0095) (all_nil))) _ s1
  · exact valid_of_subR cls [P0095, P0096] (all_cons (hrows _ mem_P0095) (all_cons (hrows _ mem_P0096) (all_nil))) _ s2
  · exact valid_of_subR cls [P0096, P0097] (all_cons (hrows _ mem_P0096) (all_cons (hrows _ mem_P0097) (all_nil))) _ s3
  · exact valid_of_subR cls [P0097, P0098] (all_cons (hrows _ mem_P0097) (all_cons (hrows _ mem_P0098) (all_nil))) _ s4
  · exact valid_of_subR cls [P0098, P0099] (all_cons (hrows _ mem_P0098) (all_cons (hrows _ mem_P0099) (all_nil))) _ s5
  · exact valid_of_subR cls [P0099] (all_cons (hrows _ mem_P0099) (all_nil)) _ s6

end Elkies28.Rel.Link.PA15
