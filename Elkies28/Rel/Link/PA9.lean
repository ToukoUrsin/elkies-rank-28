/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). The rows of the F₂ certificate chunk PA9 are rows of the relation data. -/
import Mathlib
import Elkies28.Rel.Bridge
import Elkies28.Rel.Data.Mem
import Elkies28.Rel.F2D.PA9
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel.Link.PA9
open Elkies28.Rel Elkies28.Rel.Data

theorem len : (Elkies28.Rel.F2D.PA9.lits).length ≤ 256 * 6 := by decide +kernel

theorem s0 : subB ((List.flatten [P0057, P0058]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 0)).map List.reverse) = true := by
  decide +kernel

theorem s1 : subB ((List.flatten [P0058, P0059]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 1)).map List.reverse) = true := by
  decide +kernel

theorem s2 : subB ((List.flatten [P0059, P0060]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 2)).map List.reverse) = true := by
  decide +kernel

theorem s3 : subB ((List.flatten [P0060, P0061]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 3)).map List.reverse) = true := by
  decide +kernel

theorem s4 : subB ((List.flatten [P0061, P0062]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 4)).map List.reverse) = true := by
  decide +kernel

theorem s5 : subB ((List.flatten [P0062, P0063]).map (rowOf badSpec)) ((Elkies28.F2.rowsOf (sl Elkies28.Rel.F2D.PA9.lits 5)).map List.reverse) = true := by
  decide +kernel

theorem valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r ∈ Elkies28.Rel.F2D.PA9.rows, (r.map cls).prod = 1 := by
  show ∀ r ∈ Elkies28.F2.rowsOf Elkies28.Rel.F2D.PA9.lits, (r.map cls).prod = 1
  refine rows_valid_of_slices cls _ 6 len ?_
  intro j hj
  interval_cases j
  · exact valid_of_subR cls [P0057, P0058] (all_cons (hrows _ mem_P0057) (all_cons (hrows _ mem_P0058) (all_nil))) _ s0
  · exact valid_of_subR cls [P0058, P0059] (all_cons (hrows _ mem_P0058) (all_cons (hrows _ mem_P0059) (all_nil))) _ s1
  · exact valid_of_subR cls [P0059, P0060] (all_cons (hrows _ mem_P0059) (all_cons (hrows _ mem_P0060) (all_nil))) _ s2
  · exact valid_of_subR cls [P0060, P0061] (all_cons (hrows _ mem_P0060) (all_cons (hrows _ mem_P0061) (all_nil))) _ s3
  · exact valid_of_subR cls [P0061, P0062] (all_cons (hrows _ mem_P0061) (all_cons (hrows _ mem_P0062) (all_nil))) _ s4
  · exact valid_of_subR cls [P0062, P0063] (all_cons (hrows _ mem_P0062) (all_cons (hrows _ mem_P0063) (all_nil))) _ s5

end Elkies28.Rel.Link.PA9
