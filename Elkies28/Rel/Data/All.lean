/-
Copyright 2026 Touko Ursin.
The Lean code, the encoding and the proofs in this file are released under the Apache License,
Version 2.0; see the files LICENSE and NOTICE.

GENERATED DATA.  This file is generated glue (indices and membership proofs) between the F₂ elimination
certificate and the relation rows of Elkies28/Rel/Data.  Most of those rows encode
relations taken from the data of Klagsbrun, Sherman and Weigandt (https://github.com/zevklagsbrun/ElkiesCurve),
which states no licence; see the section "Relation data" of README.md and the file NOTICE.
-/
/- Generated file (do not edit by hand). All chunks of packed rows. -/
import Elkies28.Rel.Data.DP00
import Elkies28.Rel.Data.DP01
import Elkies28.Rel.Data.DP02
import Elkies28.Rel.Data.DP03
import Elkies28.Rel.Data.DP04
import Elkies28.Rel.Data.DP05
import Elkies28.Rel.Data.DP06
import Elkies28.Rel.Data.DP07
import Elkies28.Rel.Data.DP08
import Elkies28.Rel.Data.DP09
import Elkies28.Rel.Data.DP10
import Elkies28.Rel.Data.DP11
import Elkies28.Rel.Data.DP12
import Elkies28.Rel.Data.DP13
import Elkies28.Rel.Data.DP14
import Elkies28.Rel.Data.DP15
import Elkies28.Rel.Data.DP16
import Elkies28.Rel.Data.DP17
import Elkies28.Rel.Data.DP18
import Elkies28.Rel.Data.DP19
import Elkies28.Rel.Data.DP20
import Elkies28.Rel.Data.DP21
import Elkies28.Rel.Data.DP22
import Elkies28.Rel.Data.DP23
import Elkies28.Rel.Data.DP24
import Elkies28.Rel.Data.DP25
import Elkies28.Rel.Data.DB00
import Elkies28.Rel.Data.DB01
import Elkies28.Rel.Data.DB02
import Elkies28.Rel.Data.DB03
import Elkies28.Rel.Data.DB04

namespace Elkies28.Rel.Data

/-- All chunks: the P lines of the plan, then the B lines. -/
def allChunks : List (List Nat) :=
  DP00 ++ DP01 ++ DP02 ++ DP03 ++ DP04 ++ DP05 ++ DP06 ++ DP07 ++ DP08 ++ DP09 ++ DP10 ++ DP11 ++ DP12 ++ DP13 ++ DP14 ++ DP15 ++ DP16 ++ DP17 ++ DP18 ++ DP19 ++ DP20 ++ DP21 ++ DP22 ++ DP23 ++ DP24 ++ DP25 ++ DB00 ++ DB01 ++ DB02 ++ DB03 ++ DB04

theorem allChunks_ok : ∀ ws ∈ allChunks, chunkGoodOK exc ws = true ∧ chunkBadOK badSpec ws = true := by
  intro ws h
  simp only [allChunks, List.mem_append] at h
  rcases h with (((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact DP00_ok ws h
  · exact DP01_ok ws h
  · exact DP02_ok ws h
  · exact DP03_ok ws h
  · exact DP04_ok ws h
  · exact DP05_ok ws h
  · exact DP06_ok ws h
  · exact DP07_ok ws h
  · exact DP08_ok ws h
  · exact DP09_ok ws h
  · exact DP10_ok ws h
  · exact DP11_ok ws h
  · exact DP12_ok ws h
  · exact DP13_ok ws h
  · exact DP14_ok ws h
  · exact DP15_ok ws h
  · exact DP16_ok ws h
  · exact DP17_ok ws h
  · exact DP18_ok ws h
  · exact DP19_ok ws h
  · exact DP20_ok ws h
  · exact DP21_ok ws h
  · exact DP22_ok ws h
  · exact DP23_ok ws h
  · exact DP24_ok ws h
  · exact DP25_ok ws h
  · exact DB00_ok ws h
  · exact DB01_ok ws h
  · exact DB02_ok ws h
  · exact DB03_ok ws h
  · exact DB04_ok ws h

theorem mem_allChunks_DP00 {ws : List Nat} (h : ws ∈ DP00) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h))))))))))))))))))))))))))))))

theorem mem_allChunks_DP01 {ws : List Nat} (h : ws ∈ DP01) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))))

theorem mem_allChunks_DP02 {ws : List Nat} (h : ws ∈ DP02) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))))

theorem mem_allChunks_DP03 {ws : List Nat} (h : ws ∈ DP03) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))))

theorem mem_allChunks_DP04 {ws : List Nat} (h : ws ∈ DP04) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))))

theorem mem_allChunks_DP05 {ws : List Nat} (h : ws ∈ DP05) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))))

theorem mem_allChunks_DP06 {ws : List Nat} (h : ws ∈ DP06) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))))

theorem mem_allChunks_DP07 {ws : List Nat} (h : ws ∈ DP07) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))))

theorem mem_allChunks_DP08 {ws : List Nat} (h : ws ∈ DP08) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))))

theorem mem_allChunks_DP09 {ws : List Nat} (h : ws ∈ DP09) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))))

theorem mem_allChunks_DP10 {ws : List Nat} (h : ws ∈ DP10) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))))

theorem mem_allChunks_DP11 {ws : List Nat} (h : ws ∈ DP11) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))))

theorem mem_allChunks_DP12 {ws : List Nat} (h : ws ∈ DP12) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))))

theorem mem_allChunks_DP13 {ws : List Nat} (h : ws ∈ DP13) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))))

theorem mem_allChunks_DP14 {ws : List Nat} (h : ws ∈ DP14) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))))

theorem mem_allChunks_DP15 {ws : List Nat} (h : ws ∈ DP15) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))))

theorem mem_allChunks_DP16 {ws : List Nat} (h : ws ∈ DP16) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))))

theorem mem_allChunks_DP17 {ws : List Nat} (h : ws ∈ DP17) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))))

theorem mem_allChunks_DP18 {ws : List Nat} (h : ws ∈ DP18) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))))

theorem mem_allChunks_DP19 {ws : List Nat} (h : ws ∈ DP19) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))))

theorem mem_allChunks_DP20 {ws : List Nat} (h : ws ∈ DP20) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))))

theorem mem_allChunks_DP21 {ws : List Nat} (h : ws ∈ DP21) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))))

theorem mem_allChunks_DP22 {ws : List Nat} (h : ws ∈ DP22) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))

theorem mem_allChunks_DP23 {ws : List Nat} (h : ws ∈ DP23) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))))

theorem mem_allChunks_DP24 {ws : List Nat} (h : ws ∈ DP24) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))

theorem mem_allChunks_DP25 {ws : List Nat} (h : ws ∈ DP25) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))

theorem mem_allChunks_DB00 {ws : List Nat} (h : ws ∈ DB00) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))

theorem mem_allChunks_DB01 {ws : List Nat} (h : ws ∈ DB01) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem mem_allChunks_DB02 {ws : List Nat} (h : ws ∈ DB02) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_allChunks_DB03 {ws : List Nat} (h : ws ∈ DB03) : ws ∈ allChunks :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_allChunks_DB04 {ws : List Nat} (h : ws ∈ DB04) : ws ∈ allChunks :=
  List.mem_append_right _ h

end Elkies28.Rel.Data
