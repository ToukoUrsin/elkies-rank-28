/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Generated file (do not edit by hand). The list of all chunks.
-/
import Elkies28.PTable.Chunks.C00
import Elkies28.PTable.Chunks.C01
import Elkies28.PTable.Chunks.C02
import Elkies28.PTable.Chunks.C03

namespace Elkies28.PTable

/-- All chunks, in order: they tile the numbers 20 < n ≤ 601320 and the entries 0 ≤ i < numEntries. -/
def chunks : List Chunk := [chunk000, chunk001, chunk002, chunk003, chunk004, chunk005, chunk006, chunk007, chunk008, chunk009, chunk010, chunk011, chunk012, chunk013, chunk014, chunk015, chunk016, chunk017, chunk018, chunk019, chunk020, chunk021, chunk022, chunk023, chunk024, chunk025, chunk026, chunk027, chunk028, chunk029, chunk030, chunk031, chunk032, chunk033, chunk034, chunk035, chunk036, chunk037, chunk038, chunk039, chunk040, chunk041, chunk042, chunk043, chunk044, chunk045, chunk046, chunk047, chunk048, chunk049, chunk050]

theorem chunks_ok : ∀ c ∈ chunks, chunkCheck 3 A4 A6 entry c = true := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk000_ok
  · exact chunk001_ok
  · exact chunk002_ok
  · exact chunk003_ok
  · exact chunk004_ok
  · exact chunk005_ok
  · exact chunk006_ok
  · exact chunk007_ok
  · exact chunk008_ok
  · exact chunk009_ok
  · exact chunk010_ok
  · exact chunk011_ok
  · exact chunk012_ok
  · exact chunk013_ok
  · exact chunk014_ok
  · exact chunk015_ok
  · exact chunk016_ok
  · exact chunk017_ok
  · exact chunk018_ok
  · exact chunk019_ok
  · exact chunk020_ok
  · exact chunk021_ok
  · exact chunk022_ok
  · exact chunk023_ok
  · exact chunk024_ok
  · exact chunk025_ok
  · exact chunk026_ok
  · exact chunk027_ok
  · exact chunk028_ok
  · exact chunk029_ok
  · exact chunk030_ok
  · exact chunk031_ok
  · exact chunk032_ok
  · exact chunk033_ok
  · exact chunk034_ok
  · exact chunk035_ok
  · exact chunk036_ok
  · exact chunk037_ok
  · exact chunk038_ok
  · exact chunk039_ok
  · exact chunk040_ok
  · exact chunk041_ok
  · exact chunk042_ok
  · exact chunk043_ok
  · exact chunk044_ok
  · exact chunk045_ok
  · exact chunk046_ok
  · exact chunk047_ok
  · exact chunk048_ok
  · exact chunk049_ok
  · exact chunk050_ok

end Elkies28.PTable
