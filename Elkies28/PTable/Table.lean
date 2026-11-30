/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
The complete table of roots of g = x^3 - 3x^2 - A4 x + A6 modulo all primes 19 < p ≤ 601319:
kernel-checked chunks (Elkies28/PTable/Chunks/*.lean) glued by the soundness theorem of Soundness.lean.
-/
import Mathlib
import Elkies28.Defs
import Elkies28.PTable.Soundness
import Elkies28.PTable.ChunkList

namespace Elkies28.PTable

/-- The table as a list: all pairs (p, r), sorted by p then r.  Elements are decoded lazily by entry. -/
def entries : List (ℕ × ℕ) := (List.range' 0 numEntries).map entry

theorem entries_length : entries.length = numEntries := by
  unfold entries
  rw [List.length_map, List.length_range']

theorem chain_ok : chainB 20 0 chunks = true := by decide +kernel
theorem endLo_chunks : endLo 20 chunks = 601320 := by decide +kernel
theorem endS_chunks : endS 0 chunks = numEntries := by decide +kernel

/-- The table is exactly the sorted list of all (p, r): p prime, 21 ≤ p < 601321, r < p, g(r) ≡ 0 mod p. -/
theorem tableSpec_entries : TableSpec 3 A4 A6 21 601321 entries := by
  have h := (chain_sound 3 A4 A6 entry chunks 20 0 chain_ok chunks_ok).1
  rw [endLo_chunks, endS_chunks, Nat.sub_zero] at h
  exact h

theorem gZ_eval (x : ℤ) : gZ.eval x = x ^ 3 - 3 * x ^ 2 - (A4 : ℤ) * x + (A6 : ℤ) := by
  simp [gZ, A4, A6]

theorem isRootMod_gZ (p r : ℕ) : IsRootMod 3 A4 A6 p r ↔ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  have h : ((r ^ 3 + A6 : ℕ) : ℤ) - ((3 * r ^ 2 + A4 * r : ℕ) : ℤ)
      = (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - (A4 : ℤ) * (r : ℤ) + (A6 : ℤ) := by
    push_cast
    ring
  unfold IsRootMod
  rw [gZ_eval, ← h]
  exact ⟨fun hr => Nat.modEq_iff_dvd.1 (Eq.symm hr), fun hd => Eq.symm (Nat.modEq_iff_dvd.2 hd)⟩

/-- **Membership in the table** (soundness and completeness in one statement). -/
theorem mem_entries_iff (p r : ℕ) :
    (p, r) ∈ entries ↔ 19 < p ∧ p ≤ 601319 ∧ p.Prime ∧ r < p ∧ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  have h := tableSpec_entries.2 (p, r)
  dsimp only at h
  rw [h, isRootMod_gZ]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hodd := h3.eq_two_or_odd
    exact ⟨by omega, by omega, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hodd := h3.eq_two_or_odd
    exact ⟨by omega, by omega, h3, h4, h5⟩

theorem mem_entries_iff_entry (e : ℕ × ℕ) : e ∈ entries ↔ ∃ i < numEntries, entry i = e := by
  unfold entries
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.mem_range'_1] at hi
    exact ⟨i, by omega, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩, he⟩

/-- **P3 (completeness).** Every root of g modulo a prime 19 < p ≤ 601319 is in the table. -/
theorem table_complete : ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 → ∀ r : ℕ, r < p →
    (p : ℤ) ∣ gZ.eval (r : ℤ) → (p, r) ∈ entries :=
  fun p hp h1 h2 r hr hd => (mem_entries_iff p r).2 ⟨h1, h2, hp, hr, hd⟩

/-- Completeness, accessor form. -/
theorem entry_complete : ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 → ∀ r : ℕ, r < p →
    (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r) :=
  fun p hp h1 h2 r hr hd => (mem_entries_iff_entry _).1 (table_complete p hp h1 h2 r hr hd)

/-- Soundness, accessor form: every table entry is a pair (prime 19 < p ≤ 601319, root r < p of g mod p). -/
theorem entry_sound (i : ℕ) (hi : i < numEntries) :
    (entry i).1.Prime ∧ 19 < (entry i).1 ∧ (entry i).1 ≤ 601319 ∧ (entry i).2 < (entry i).1 ∧
      ((entry i).1 : ℤ) ∣ gZ.eval ((entry i).2 : ℤ) := by
  have hm : entry i ∈ entries := (mem_entries_iff_entry _).2 ⟨i, hi, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := (tableSpec_entries.2 (entry i)).1 hm
  have hodd := h3.eq_two_or_odd
  exact ⟨h3, by omega, by omega, h4, (isRootMod_gZ _ _).1 h5⟩

/-- The table is strictly sorted by p, then r (in particular entry is injective on indices < numEntries). -/
theorem entry_strictMono {i j : ℕ} (hij : i < j) (hj : j < numEntries) : LexLt (entry i) (entry j) := by
  have hp := tableSpec_entries.1
  unfold entries at hp
  rw [List.pairwise_map] at hp
  have h := List.pairwise_iff_getElem.1 hp i j (by rw [List.length_range']; omega)
    (by rw [List.length_range']; omega) hij
  simpa [List.getElem_range'] using h

/-- A prime 19 < p ≤ 601319 without any table entry has no root of g modulo p. -/
theorem no_root_of_not_mem {p : ℕ} (hp : p.Prime) (h1 : 19 < p) (h2 : p ≤ 601319)
    (h : ∀ i < numEntries, (entry i).1 ≠ p) (r : ℕ) (hr : r < p) : ¬ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  intro hd
  obtain ⟨i, hi, he⟩ := entry_complete p hp h1 h2 r hr hd
  exact h i hi (by rw [he])

/-! ### Sanity checks -/

theorem numEntries_eq : numEntries = 49110 := rfl
theorem entry_first : entry 0 = (29, 3) := by decide +kernel
theorem entry_last : entry 49109 = (601319, 230215) := by decide +kernel
/-- The prime 48463 (double root mod p) is in the table with its two distinct roots. -/
theorem entry_48463 : entry 4884 = (48463, 30596) ∧ entry 4885 = (48463, 35737) ∧ entry 4886 = (48473, 4021) := by
  decide +kernel
theorem rootsCheck_23 : rootsCheck 3 A4 A6 23 [] = true := by decide +kernel
theorem rootsCheck_29 : rootsCheck 3 A4 A6 29 [3] = true := by decide +kernel
theorem rootsCheck_29_bad : rootsCheck 3 A4 A6 29 [] = false := by decide +kernel
theorem rootsCheck_41_bad : rootsCheck 3 A4 A6 41 [1] = false := by decide +kernel

end Elkies28.PTable

#print axioms Elkies28.PTable.mem_entries_iff
#print axioms Elkies28.PTable.table_complete
#print axioms Elkies28.PTable.entry_complete
#print axioms Elkies28.PTable.entry_sound
#print axioms Elkies28.PTable.entry_strictMono
