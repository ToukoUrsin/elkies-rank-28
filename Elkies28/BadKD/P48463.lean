/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 48463 (shape R: Q1 unramified of degree 1, Q2 ramified of degree 1)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P48463

noncomputable section

theorem fact : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 48463^5 (and 48463^5 > 2^64), congruent to 35737 modulo 48463. -/
def Rk : ℤ := 4794069230073979969371

/-- The unramified prime above 48463. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((48463 : ℕ) : 𝓞 K), θ' - ((35737 : ℤ) : 𝓞 K)}

/-- The ramified prime above 48463. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((48463 : ℕ) : 𝓞 K), θ' - ((30596 : ℤ) : 𝓞 K)}

theorem g_R0 : ((48463 : ℕ) : ℤ) ∣ gI 35737 := by norm_num [gI]

theorem g_R0' : ¬ ((48463 : ℕ) : ℤ) ^ 2 ∣ gI 35737 := by norm_num [gI]

theorem gd_R0 : ¬ ((48463 : ℕ) : ℤ) ∣ gI' 35737 := by norm_num [gI']

theorem Rk_cong : ((48463 : ℕ) : ℤ) ∣ Rk - 35737 := by norm_num [Rk]

theorem g_Rk : ((48463 : ℕ) : ℤ) ^ 5 ∣ gI Rk := by norm_num [gI, Rk]

theorem ident : (θ' - ((35737 : ℤ) : 𝓞 K)) * (θ' - ((30596 : ℤ) : 𝓞 K)) ^ 2 = ((48463 : ℕ) : 𝓞 K) * (el (-45536247340898326845018077375810864068290696276249844453946471471714442234805878) 19876041432590332337692548832062605534523079087591734 (-1152416289024000)) := by
  to_K
  linear_combination ((1 : K)) * θ_rel

theorem norm_pi : ¬ ((48463 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((30596 : ℤ) : 𝓞 K)) := by
  rw [norm_sub, dvd_neg]
  norm_num [gI]

/-- 48463 = Q1 * Q2² with Q1, Q2 distinct primes of norm 48463. -/
theorem dec : TwoPrimes 48463 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 48463 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 48463 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((48463 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 48463. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((48463 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 48463-adic valuation of A + B * Rk, if it is < 5. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 5) (h1 : (48463 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 48463) (R0 := 35737) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 48463-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (48463 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 5) (h1 : (48463 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (48463 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ n) (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ n) (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P48463
