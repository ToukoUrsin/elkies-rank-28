/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PA0 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PA0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PA0
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PA0.lits).length ≤ 256 * 12 := by decide +kernel

theorem s0 : subB ((List.flatten [P0000]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0001]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0002]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0003]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0004]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0005]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem s6 : subB ((List.flatten [P0006]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 6)).map List.reverse) = true := by
  decide +kernel

theorem s7 : subB ((List.flatten [P0007]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 7)).map List.reverse) = true := by
  decide +kernel

theorem s8 : subB ((List.flatten [P0008]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 8)).map List.reverse) = true := by
  decide +kernel

theorem s9 : subB ((List.flatten [P0009]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 9)).map List.reverse) = true := by
  decide +kernel

theorem s10 : subB ((List.flatten [P0010]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 10)).map List.reverse) = true := by
  decide +kernel

theorem s11 : subB ((List.flatten [P0011]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA0.lits 11)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PA0.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PA0.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 12 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0000] (all_cons (hrows _ mem_P0000) (all_nil)) _ s0
  · exact valid_of_subR cls [P0001] (all_cons (hrows _ mem_P0001) (all_nil)) _ s1
  · exact valid_of_subR cls [P0002] (all_cons (hrows _ mem_P0002) (all_nil)) _ s2
  · exact valid_of_subR cls [P0003] (all_cons (hrows _ mem_P0003) (all_nil)) _ s3
  · exact valid_of_subR cls [P0004] (all_cons (hrows _ mem_P0004) (all_nil)) _ s4
  · exact valid_of_subR cls [P0005] (all_cons (hrows _ mem_P0005) (all_nil)) _ s5
  · exact valid_of_subR cls [P0006] (all_cons (hrows _ mem_P0006) (all_nil)) _ s6
  · exact valid_of_subR cls [P0007] (all_cons (hrows _ mem_P0007) (all_nil)) _ s7
  · exact valid_of_subR cls [P0008] (all_cons (hrows _ mem_P0008) (all_nil)) _ s8
  · exact valid_of_subR cls [P0009] (all_cons (hrows _ mem_P0009) (all_nil)) _ s9
  · exact valid_of_subR cls [P0010] (all_cons (hrows _ mem_P0010) (all_nil)) _ s10
  · exact valid_of_subR cls [P0011] (all_cons (hrows _ mem_P0011) (all_nil)) _ s11

end Elkies28.Rel.Link.PA0
