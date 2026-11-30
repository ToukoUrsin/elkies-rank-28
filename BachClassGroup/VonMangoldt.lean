/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface T5: elementary facts on the von Mangoldt coefficients

Main result: Bach.vonMangoldtFacts, of type Bach.VonMangoldtFacts K, for every number field K.
-/

noncomputable section

open NumberField DedekindZetaZeroFree
open scoped NumberField Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

/-- The von Mangoldt coefficients of the Dedekind zeta function, as real numbers
(the coefficient of the trivial character is the coercion of this, see
vonMangoldtRay_trivChar). -/
def vonMangoldtReal (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ New.finPlacesAbove K n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then Real.log 𝔮.q else 0

/-- The trivial character is 1 at every finite place. -/
lemma trivChar_apply_finPlace (𝔮 : New.FinPlace K) : trivChar K 𝔮.asIdeal = 1 := by
  show (if 𝔮.asIdeal = ⊥ then (0 : ℂ) else 1) = 1
  split_ifs with hb
  · exact absurd hb 𝔮.ne_bot
  · rfl

lemma vonMangoldtReal_nonneg (n : ℕ) : 0 ≤ vonMangoldtReal K n := by
  unfold vonMangoldtReal
  split_ifs with h
  · exact le_rfl
  · refine Finset.sum_nonneg fun 𝔮 _ => ?_
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

lemma vonMangoldtRay_trivChar (n : ℕ) :
    New.vonMangoldtRay K (trivChar K) n = (vonMangoldtReal K n : ℂ) := by
  unfold New.vonMangoldtRay vonMangoldtReal
  split_ifs with h
  · simp
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun 𝔮 _ => ?_
    split_ifs with hj
    · rw [trivChar_apply_finPlace, one_pow, one_mul]
    · simp

lemma norm_vonMangoldtRay_le (χ : RayClassCharacter K ⊤) (hχ : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    (n : ℕ) : ‖New.vonMangoldtRay K χ n‖ ≤ vonMangoldtReal K n := by
  unfold New.vonMangoldtRay vonMangoldtReal
  split_ifs with h
  · simp
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔮 _ => ?_)
    split_ifs with hj
    · rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
      exact mul_le_of_le_one_left (Real.log_natCast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hχ _))
    · simp

lemma vonMangoldtRay_eq_of_trivialOnSmallPrimes (χ : RayClassCharacter K ⊤) (B : ℝ)
    (h : TrivialOnSmallPrimes K χ B) (n : ℕ) (hn : (n : ℝ) ≤ B) :
    New.vonMangoldtRay K χ n = New.vonMangoldtRay K (trivChar K) n := by
  unfold New.vonMangoldtRay
  split_ifs with h0
  · rfl
  · refine Finset.sum_congr rfl fun 𝔮 _ => ?_
    split_ifs with hj
    · obtain ⟨j, hj0, hjn⟩ := hj
      have hq : (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ B := by
        have hle : 𝔮.q ≤ n := by
          rw [← hjn]
          exact Nat.le_self_pow hj0 _
        exact (Nat.cast_le.mpr hle).trans hn
      rw [h 𝔮.asIdeal 𝔮.isPrime 𝔮.ne_bot hq, trivChar_apply_finPlace]
    · rfl

/-- **Interface T5**: elementary facts on the von Mangoldt coefficients. -/
theorem vonMangoldtFacts : VonMangoldtFacts K := by
  refine ⟨fun n => ?_, fun χ hχ n => ?_, fun χ B h n hn => ?_⟩
  · rw [vonMangoldtRay_trivChar]
    exact ⟨by simpa using vonMangoldtReal_nonneg K n, Complex.ofReal_im _⟩
  · rw [vonMangoldtRay_trivChar, Complex.ofReal_re]
    exact norm_vonMangoldtRay_le K χ hχ n
  · exact vonMangoldtRay_eq_of_trivialOnSmallPrimes K χ B h n hn

end Bach

#print axioms Bach.vonMangoldtFacts
