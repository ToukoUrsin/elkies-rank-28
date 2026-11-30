/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PB3 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PB3
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PB3
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PB3.lits).length ≤ 256 * 9 := by decide +kernel

theorem s0 : subB ((List.flatten [P0175, P0176]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0176, P0177]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0177, P0178]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0178, P0179]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0179, P0180]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0180, P0181]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem s6 : subB ((List.flatten [P0181, P0182]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 6)).map List.reverse) = true := by
  decide +kernel

theorem s7 : subB ((List.flatten [P0182, P0183]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 7)).map List.reverse) = true := by
  decide +kernel

theorem s8 : subB ((List.flatten [P0183]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB3.lits 8)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PB3.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PB3.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 9 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0175, P0176] (all_cons (hrows _ mem_P0175) (all_cons (hrows _ mem_P0176) (all_nil))) _ s0
  · exact valid_of_subR cls [P0176, P0177] (all_cons (hrows _ mem_P0176) (all_cons (hrows _ mem_P0177) (all_nil))) _ s1
  · exact valid_of_subR cls [P0177, P0178] (all_cons (hrows _ mem_P0177) (all_cons (hrows _ mem_P0178) (all_nil))) _ s2
  · exact valid_of_subR cls [P0178, P0179] (all_cons (hrows _ mem_P0178) (all_cons (hrows _ mem_P0179) (all_nil))) _ s3
  · exact valid_of_subR cls [P0179, P0180] (all_cons (hrows _ mem_P0179) (all_cons (hrows _ mem_P0180) (all_nil))) _ s4
  · exact valid_of_subR cls [P0180, P0181] (all_cons (hrows _ mem_P0180) (all_cons (hrows _ mem_P0181) (all_nil))) _ s5
  · exact valid_of_subR cls [P0181, P0182] (all_cons (hrows _ mem_P0181) (all_cons (hrows _ mem_P0182) (all_nil))) _ s6
  · exact valid_of_subR cls [P0182, P0183] (all_cons (hrows _ mem_P0182) (all_cons (hrows _ mem_P0183) (all_nil))) _ s7
  · exact valid_of_subR cls [P0183] (all_cons (hrows _ mem_P0183) (all_nil)) _ s8

end Elkies28.Rel.Link.PB3
