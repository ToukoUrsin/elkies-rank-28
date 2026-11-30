/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PB4 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PB4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PB4
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PB4.lits).length ≤ 256 * 9 := by decide +kernel

theorem s0 : subB ((List.flatten [P0183, P0184]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0184, P0185]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0185, P0186]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0186, P0187]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0187, P0188]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0188, P0189]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem s6 : subB ((List.flatten [P0189, P0190]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 6)).map List.reverse) = true := by
  decide +kernel

theorem s7 : subB ((List.flatten [P0190, P0191]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 7)).map List.reverse) = true := by
  decide +kernel

theorem s8 : subB ((List.flatten [P0191]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PB4.lits 8)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PB4.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PB4.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 9 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0183, P0184] (all_cons (hrows _ mem_P0183) (all_cons (hrows _ mem_P0184) (all_nil))) _ s0
  · exact valid_of_subR cls [P0184, P0185] (all_cons (hrows _ mem_P0184) (all_cons (hrows _ mem_P0185) (all_nil))) _ s1
  · exact valid_of_subR cls [P0185, P0186] (all_cons (hrows _ mem_P0185) (all_cons (hrows _ mem_P0186) (all_nil))) _ s2
  · exact valid_of_subR cls [P0186, P0187] (all_cons (hrows _ mem_P0186) (all_cons (hrows _ mem_P0187) (all_nil))) _ s3
  · exact valid_of_subR cls [P0187, P0188] (all_cons (hrows _ mem_P0187) (all_cons (hrows _ mem_P0188) (all_nil))) _ s4
  · exact valid_of_subR cls [P0188, P0189] (all_cons (hrows _ mem_P0188) (all_cons (hrows _ mem_P0189) (all_nil))) _ s5
  · exact valid_of_subR cls [P0189, P0190] (all_cons (hrows _ mem_P0189) (all_cons (hrows _ mem_P0190) (all_nil))) _ s6
  · exact valid_of_subR cls [P0190, P0191] (all_cons (hrows _ mem_P0190) (all_cons (hrows _ mem_P0191) (all_nil))) _ s7
  · exact valid_of_subR cls [P0191] (all_cons (hrows _ mem_P0191) (all_nil)) _ s8

end Elkies28.Rel.Link.PB4
