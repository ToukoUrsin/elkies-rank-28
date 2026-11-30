/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand).  The F₂ certificate (Elkies28/Rel/F2D), applied to
the kernel-checked rows of Elkies28/Rel/Data: Rel.f2Cert : Rel.F2Cert. -/
import Mathlib
import Elkies28.Rel.F2D.Final
import Elkies28.Rel.F2Cert
import Elkies28.Rel.F2Store
import Elkies28.Rel.Link.PA0
import Elkies28.Rel.Link.PA1
import Elkies28.Rel.Link.PA2
import Elkies28.Rel.Link.PA3
import Elkies28.Rel.Link.PA4
import Elkies28.Rel.Link.PA5
import Elkies28.Rel.Link.PA6
import Elkies28.Rel.Link.PA7
import Elkies28.Rel.Link.PA8
import Elkies28.Rel.Link.PA9
import Elkies28.Rel.Link.PA10
import Elkies28.Rel.Link.PA11
import Elkies28.Rel.Link.PA12
import Elkies28.Rel.Link.PA13
import Elkies28.Rel.Link.PA14
import Elkies28.Rel.Link.PA15
import Elkies28.Rel.Link.PA16
import Elkies28.Rel.Link.PA17
import Elkies28.Rel.Link.PA18
import Elkies28.Rel.Link.PA19
import Elkies28.Rel.Link.PA20
import Elkies28.Rel.Link.PA21
import Elkies28.Rel.Link.PA22
import Elkies28.Rel.Link.PA23
import Elkies28.Rel.Link.PA24
import Elkies28.Rel.Link.PB0
import Elkies28.Rel.Link.PB1
import Elkies28.Rel.Link.PB2
import Elkies28.Rel.Link.PB3
import Elkies28.Rel.Link.PB4
import Elkies28.Rel.Link.PB5
import Elkies28.Rel.Link.PB6
import Elkies28.Rel.Link.R0
import Elkies28.Rel.Link.R1
import Elkies28.Rel.Link.R2
import Elkies28.Rel.Link.R3
import Elkies28.Rel.Link.R4
import Elkies28.Rel.Link.R5
import Elkies28.Rel.Link.R6
import Elkies28.Rel.Link.R7
import Elkies28.Rel.Link.R8
import Elkies28.Rel.Link.R9
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.Rel

/-- Every row used by the F₂ certificate is a valid relation. -/
theorem f2_allRows_valid {V : Type*} [CommGroup V] (cls : ℕ → V)
    (hrows : ∀ ws ∈ Data.allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) :
    ∀ r, r ∈ Elkies28.Rel.F2D.allRows → Elkies28.F2.RowValid cls r := by
  intro r hr
  unfold Elkies28.Rel.F2D.allRows at hr
  simp only [List.mem_append] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Link.PA0.valid cls hrows r h
  · exact Link.PA1.valid cls hrows r h
  · exact Link.PA2.valid cls hrows r h
  · exact Link.PA3.valid cls hrows r h
  · exact Link.PA4.valid cls hrows r h
  · exact Link.PA5.valid cls hrows r h
  · exact Link.PA6.valid cls hrows r h
  · exact Link.PA7.valid cls hrows r h
  · exact Link.PA8.valid cls hrows r h
  · exact Link.PA9.valid cls hrows r h
  · exact Link.PA10.valid cls hrows r h
  · exact Link.PA11.valid cls hrows r h
  · exact Link.PA12.valid cls hrows r h
  · exact Link.PA13.valid cls hrows r h
  · exact Link.PA14.valid cls hrows r h
  · exact Link.PA15.valid cls hrows r h
  · exact Link.PA16.valid cls hrows r h
  · exact Link.PA17.valid cls hrows r h
  · exact Link.PA18.valid cls hrows r h
  · exact Link.PA19.valid cls hrows r h
  · exact Link.PA20.valid cls hrows r h
  · exact Link.PA21.valid cls hrows r h
  · exact Link.PA22.valid cls hrows r h
  · exact Link.PA23.valid cls hrows r h
  · exact Link.PA24.valid cls hrows r h
  · exact Link.PB0.valid cls hrows r h
  · exact Link.PB1.valid cls hrows r h
  · exact Link.PB2.valid cls hrows r h
  · exact Link.PB3.valid cls hrows r h
  · exact Link.PB4.valid cls hrows r h
  · exact Link.PB5.valid cls hrows r h
  · exact Link.PB6.valid cls hrows r h
  · exact Link.R0.valid cls hrows r h
  · exact Link.R1.valid cls hrows r h
  · exact Link.R2.valid cls hrows r h
  · exact Link.R3.valid cls hrows r h
  · exact Link.R4.valid cls hrows r h
  · exact Link.R5.valid cls hrows r h
  · exact Link.R6.valid cls hrows r h
  · exact Link.R7.valid cls hrows r h
  · exact Link.R8.valid cls hrows r h
  · exact Link.R9.valid cls hrows r h


/-- **The F₂ certificate.** -/
theorem f2Cert : F2Cert := by
  intro V _ cls hV hrows
  have hall := f2_allRows_valid cls hrows
  refine ⟨fun i hi => Elkies28.Rel.F2D.needed_one hV cls hall i hi, ?_⟩
  have hs := Elkies28.Rel.F2D.store_one hV cls hall
  intro c hc
  have hc' : c ∈ [65, 66, 97, 98, 99, 161, 162, 163, 225, 226, 353, 354, 417, 418, 545, 546, 609, 610] := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hs 9265 (by norm_num)
    rw [st_65] at h
    exact h
  · have h := hs 5 (by norm_num)
    rw [st_66] at h
    exact h
  · have h := hs 3 (by norm_num)
    rw [st_97] at h
    exact h
  · have h := hs 4 (by norm_num)
    rw [st_98] at h
    exact h
  · have h := hs 9266 (by norm_num)
    rw [st_99] at h
    exact h
  · have h := hs 9267 (by norm_num)
    rw [st_161] at h
    exact h
  · have h := hs 1 (by norm_num)
    rw [st_162] at h
    exact h
  · have h := hs 2 (by norm_num)
    rw [st_163] at h
    exact h
  · have h := hs 42637 (by norm_num)
    rw [st_225] at h
    exact h
  · have h := hs 49055 (by norm_num)
    rw [st_226] at h
    exact h
  · have h := hs 9268 (by norm_num)
    rw [st_353] at h
    exact h
  · have h := hs 0 (by norm_num)
    rw [st_354] at h
    exact h
  · have h := hs 34810 (by norm_num)
    rw [st_417] at h
    exact h
  · have h := hs 48917 (by norm_num)
    rw [st_418] at h
    exact h
  · have h := hs 9269 (by norm_num)
    rw [st_545] at h
    exact h
  · have h := hs 6 (by norm_num)
    rw [st_546] at h
    exact h
  · have h := hs 9270 (by norm_num)
    rw [st_609] at h
    exact h
  · have h := hs 7 (by norm_num)
    rw [st_610] at h
    exact h

end Elkies28.Rel

#print axioms Elkies28.Rel.f2Cert
