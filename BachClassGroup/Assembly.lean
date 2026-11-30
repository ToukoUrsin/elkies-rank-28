/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Assembly of the main theorem from the interfaces

The main theorem with every intermediate result as a named hypothesis.  `BachClassGroup/Main.lean`
discharges the hypotheses.
-/

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

theorem smallPrimeClasses_mono' {B B' : ℝ} (h : B ≤ B') :
    smallPrimeClasses K B ⊆ smallPrimeClasses K B' := by
  rintro c ⟨P, hP, hN, rfl⟩
  exact ⟨P, hP, hN.trans h, rfl⟩

theorem GeneratedBySmallPrimes.mono' {B B' : ℝ} (h : B ≤ B')
    (hB : GeneratedBySmallPrimes K B) : GeneratedBySmallPrimes K B' := by
  unfold GeneratedBySmallPrimes at hB ⊢
  exact top_le_iff.mp (hB ▸ Subgroup.closure_mono (smallPrimeClasses_mono' K h))

/-- The bound with constant `6`, from the interfaces. -/
theorem generatedBySmallPrimes_six_of_interfaces [NumberField.IsTotallyReal K]
    (hA2 : ExistsCharOfNotGenerated K) (hB2 : SmallDiscrCase K) (hB3 : DegreeOneCase K)
    (hI : BachInequality K) (hC : NoBadChar K) :
    GeneratedBySmallPrimes K (6 * Real.log (absDiscr K) ^ 2) := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with h1 | h2
  · exact hB3 (by omega) _
  · rcases le_or_gt (absDiscr K) 144 with hd | hd
    · exact hB2 h2 hd
    · by_contra hne
      obtain ⟨χ, hχ, hnp, htriv⟩ := hA2 _ hne
      exact hC hI h2 hd χ hχ hnp htriv

/-- The bound with constant `12` (Bach's Theorem 4), from the interfaces. -/
theorem generatedBySmallPrimes_twelve_of_interfaces [NumberField.IsTotallyReal K]
    (hA2 : ExistsCharOfNotGenerated K) (hB2 : SmallDiscrCase K) (hB3 : DegreeOneCase K)
    (hI : BachInequality K) (hC : NoBadChar K) :
    GeneratedBySmallPrimes K (12 * Real.log (absDiscr K) ^ 2) := by
  refine GeneratedBySmallPrimes.mono' K ?_
    (generatedBySmallPrimes_six_of_interfaces K hA2 hB2 hB3 hI hC)
  nlinarith [sq_nonneg (Real.log (absDiscr K))]

end Bach
