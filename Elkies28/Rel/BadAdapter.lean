/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
The bad-prime data Rel.BadData (Elkies28/Rel/BadSound.lean) from Elkies28.BadKD:
the primes over 2, 3, 5, 7, 11, 13, 17, 19 are BadKD.P<p>.Q<j> (column id 32 p + j), the multiplicities of a linear
element A + B θ' are those of BadKD.P<p>.mult_Q<j> / TwoPrimes.sum_linear, and (48463) = Q1 Q2^2 is BadKD.P48463.span_p.
-/
import Mathlib
import Elkies28.BadKD
import Elkies28.Rel.BadSound

open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies28.Rel

open Elkies28

theorem padic_not_dvd_succ {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : N ≠ 0) :
    ¬ (p : ℤ) ^ (padicValInt p N + 1) ∣ N := by
  rw [padicValInt_dvd_iff]
  rintro (h | h)
  · exact hN h
  · omega

theorem Nlin_ne_zero {A B : ℤ} (hβ : (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0) : BadKD.Nlin A B ≠ 0 := by
  rw [← BadKD.norm_linear]
  exact (Algebra.norm_ne_zero_iff (R := ℤ)).mpr hβ

/-- TwoP from BadKD's TwoPrimes (f1 = e1 = 1) and the multiplicity of Q1. -/
noncomputable def twoP_of {p : ℕ} [Fact p.Prime] {Q1 Q2 : Ideal (𝓞 K)} {f2 e2 k : ℕ} {R : ℤ}
    (d : BadKD.TwoPrimes p Q1 Q2 1 f2 1 e2)
    (hm : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R →
      multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j) : TwoP p R k e2 f2 where
  Q1 := Q1
  Q2 := Q2
  ne := d.ne
  span_eq := by
    have h := d.span_eq
    rw [pow_one] at h
    exact h
  complete := fun _ hP h => d.eq_of_mem hP h
  count1 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ)]
    exact hm A B n hn h1 h2
  count2 := by
    intro inst A B hβ
    have hN := Nlin_ne_zero hβ
    have hs := d.sum_linear A B (padicValInt_dvd (p := p) (BadKD.Nlin A B)) (padic_not_dvd_succ hN)
    rw [one_mul] at hs
    rw [BadKD.norm_linear,
      BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ),
      BadKD.count_normalizedFactors_eq_multiplicity d.prime2 d.ne_bot2 (BadKD.span_singleton_ne_bot hβ)]
    exact hs.symm

/-- ThreeP from BadKD's ThreePrimes and the multiplicities of Q1, Q2, Q3. -/
noncomputable def threeP_of {p : ℕ} [Fact p.Prime] {Q1 Q2 Q3 : Ideal (𝓞 K)} {k : ℕ} {R1 R2 R3 : ℤ}
    (d : BadKD.ThreePrimes p Q1 Q2 Q3)
    (hm1 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R1 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R1 →
      multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j)
    (hm2 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R2 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R2 →
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j)
    (hm3 : ∀ (A B : ℤ) (j : ℕ), j < k → (p : ℤ) ^ j ∣ A + B * R3 → ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R3 →
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j) : ThreeP p R1 R2 R3 k where
  Q0 := Q1
  Q1 := Q2
  Q2 := Q3
  ne01 := d.ne12
  ne02 := d.ne13
  ne12 := d.ne23
  span_eq := d.span_eq
  complete := fun _ hP h => d.eq_of_mem hP h
  count0 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime1 d.ne_bot1 (BadKD.span_singleton_ne_bot hβ)]
    exact hm1 A B n hn h1 h2
  count1 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime2 d.ne_bot2 (BadKD.span_singleton_ne_bot hβ)]
    exact hm2 A B n hn h1 h2
  count2 := by
    intro inst A B n hβ hn h1 h2
    rw [BadKD.count_normalizedFactors_eq_multiplicity d.prime3 d.ne_bot3 (BadKD.span_singleton_ne_bot hβ)]
    exact hm3 A B n hn h1 h2

/-- **The bad-prime data**, from Elkies28.BadKD. -/
noncomputable def badData : BadData where
  t2 := by
    haveI := BadKD.P2.fact
    refine twoP_of (R := (R2 : ℤ)) (k := 65) BadKD.P2.dec ?_
    intro A B j hj h1 h2
    have e : ((R2 : ℕ) : ℤ) = BadKD.P2.Rk := by norm_num [R2, BadKD.P2.Rk]
    rw [e] at h1 h2
    exact BadKD.P2.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t3 := by
    haveI := BadKD.P3.fact
    refine threeP_of (R1 := (R30 : ℤ)) (R2 := (R31 : ℤ)) (R3 := (R32 : ℤ)) (k := 41) BadKD.P3.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R30 : ℕ) : ℤ) = BadKD.P3.Rk1 := by norm_num [R30, BadKD.P3.Rk1]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R31 : ℕ) : ℤ) = BadKD.P3.Rk2 := by norm_num [R31, BadKD.P3.Rk2]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R32 : ℕ) : ℤ) = BadKD.P3.Rk3 := by norm_num [R32, BadKD.P3.Rk3]
      rw [e] at h1 h2
      exact BadKD.P3.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t5 := by
    haveI := BadKD.P5.fact
    refine threeP_of (R1 := (R50 : ℤ)) (R2 := (R51 : ℤ)) (R3 := (R52 : ℤ)) (k := 28) BadKD.P5.dec ?_ ?_ ?_
    · intro A B j hj h1 h2
      have e : ((R50 : ℕ) : ℤ) = BadKD.P5.Rk1 := by norm_num [R50, BadKD.P5.Rk1]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R51 : ℕ) : ℤ) = BadKD.P5.Rk2 := by norm_num [R51, BadKD.P5.Rk2]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q2 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro A B j hj h1 h2
      have e : ((R52 : ℕ) : ℤ) = BadKD.P5.Rk3 := by norm_num [R52, BadKD.P5.Rk3]
      rw [e] at h1 h2
      exact BadKD.P5.mult_Q3 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t7 := by
    haveI := BadKD.P7.fact
    refine twoP_of (R := (R7 : ℤ)) (k := 23) BadKD.P7.dec ?_
    intro A B j hj h1 h2
    have e : ((R7 : ℕ) : ℤ) = BadKD.P7.Rk := by norm_num [R7, BadKD.P7.Rk]
    rw [e] at h1 h2
    exact BadKD.P7.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t11 := by
    haveI := BadKD.P11.fact
    refine twoP_of (R := (R11 : ℤ)) (k := 19) BadKD.P11.dec ?_
    intro A B j hj h1 h2
    have e : ((R11 : ℕ) : ℤ) = BadKD.P11.Rk := by norm_num [R11, BadKD.P11.Rk]
    rw [e] at h1 h2
    exact BadKD.P11.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t13 := by
    haveI := BadKD.P13.fact
    refine twoP_of (R := (R13 : ℤ)) (k := 18) BadKD.P13.dec ?_
    intro A B j hj h1 h2
    have e : ((R13 : ℕ) : ℤ) = BadKD.P13.Rk := by norm_num [R13, BadKD.P13.Rk]
    rw [e] at h1 h2
    exact BadKD.P13.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t17 := by
    haveI := BadKD.P17.fact
    refine twoP_of (R := (R17 : ℤ)) (k := 16) BadKD.P17.dec ?_
    intro A B j hj h1 h2
    have e : ((R17 : ℕ) : ℤ) = BadKD.P17.Rk := by norm_num [R17, BadKD.P17.Rk]
    rw [e] at h1 h2
    exact BadKD.P17.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  t19 := by
    haveI := BadKD.P19.fact
    refine twoP_of (R := (R19 : ℤ)) (k := 16) BadKD.P19.dec ?_
    intro A B j hj h1 h2
    have e : ((R19 : ℕ) : ℤ) = BadKD.P19.Rk := by norm_num [R19, BadKD.P19.Rk]
    rw [e] at h1 h2
    exact BadKD.P19.mult_Q1 A B hj (by exact_mod_cast h1) (by exact_mod_cast h2)
  sq48463 := by
    haveI := BadKD.P48463.fact
    exact ⟨BadKD.P48463.Q2, BadKD.P48463.dec.ne_bot2, BadKD.P48463.span_p⟩

end Elkies28.Rel

#print axioms Elkies28.Rel.badData
