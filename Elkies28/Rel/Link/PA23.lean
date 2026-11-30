/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PA23 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PA23
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PA23
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PA23.lits).length ≤ 256 * 6 := by decide +kernel

theorem s0 : subB ((List.flatten [P0141, P0142]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0142, P0143]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0143, P0144]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0144, P0145]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0145, P0146]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0146, P0147]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA23.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PA23.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PA23.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 6 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0141, P0142] (all_cons (hrows _ mem_P0141) (all_cons (hrows _ mem_P0142) (all_nil))) _ s0
  · exact valid_of_subR cls [P0142, P0143] (all_cons (hrows _ mem_P0142) (all_cons (hrows _ mem_P0143) (all_nil))) _ s1
  · exact valid_of_subR cls [P0143, P0144] (all_cons (hrows _ mem_P0143) (all_cons (hrows _ mem_P0144) (all_nil))) _ s2
  · exact valid_of_subR cls [P0144, P0145] (all_cons (hrows _ mem_P0144) (all_cons (hrows _ mem_P0145) (all_nil))) _ s3
  · exact valid_of_subR cls [P0145, P0146] (all_cons (hrows _ mem_P0145) (all_cons (hrows _ mem_P0146) (all_nil))) _ s4
  · exact valid_of_subR cls [P0146, P0147] (all_cons (hrows _ mem_P0146) (all_cons (hrows _ mem_P0147) (all_nil))) _ s5

end Elkies28.Rel.Link.PA23
