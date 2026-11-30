/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PB1 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PB1
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PB1
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PB1.lits).length ≤ 256 * 8 := by decide +kernel

theorem s0 : subB ((List.flatten [P0160, P0161]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0161, P0162]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0162, P0163]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0163, P0164]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0164, P0165]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0165, P0166]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem s6 : subB ((List.flatten [P0166, P0167]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 6)).map List.reverse) = true := by
  decide +kernel

theorem s7 : subB ((List.flatten [P0167, P0168]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB1.lits 7)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PB1.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PB1.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 8 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0160, P0161] (all_cons (hrows _ mem_P0160) (all_cons (hrows _ mem_P0161) (all_nil))) _ s0
  · exact valid_of_subR cls [P0161, P0162] (all_cons (hrows _ mem_P0161) (all_cons (hrows _ mem_P0162) (all_nil))) _ s1
  · exact valid_of_subR cls [P0162, P0163] (all_cons (hrows _ mem_P0162) (all_cons (hrows _ mem_P0163) (all_nil))) _ s2
  · exact valid_of_subR cls [P0163, P0164] (all_cons (hrows _ mem_P0163) (all_cons (hrows _ mem_P0164) (all_nil))) _ s3
  · exact valid_of_subR cls [P0164, P0165] (all_cons (hrows _ mem_P0164) (all_cons (hrows _ mem_P0165) (all_nil))) _ s4
  · exact valid_of_subR cls [P0165, P0166] (all_cons (hrows _ mem_P0165) (all_cons (hrows _ mem_P0166) (all_nil))) _ s5
  · exact valid_of_subR cls [P0166, P0167] (all_cons (hrows _ mem_P0166) (all_cons (hrows _ mem_P0167) (all_nil))) _ s6
  · exact valid_of_subR cls [P0167, P0168] (all_cons (hrows _ mem_P0167) (all_cons (hrows _ mem_P0168) (all_nil))) _ s7

end Elkies28.Rel.Link.PB1
