/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 11 (shape A: Q1 of degree 1, Q2 of degree 2, unramified)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P11

noncomputable section

theorem fact : Fact (Nat.Prime 11) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 11^19 (and 11^19 > 2^64), congruent to 20 modulo 11. -/
def Rk : ℤ := 4655775633160384797

/-- The prime of degree 1 above 11. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((11 : ℕ) : 𝓞 K), θ' - ((20 : ℤ) : 𝓞 K)}

/-- The prime of degree 2 above 11. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((11 : ℕ) : 𝓞 K), hθ 20}

theorem g_R0 : ((11 : ℕ) : ℤ) ∣ gI 20 := by norm_num [gI]

theorem g_R0' : ¬ ((11 : ℕ) : ℤ) ^ 2 ∣ gI 20 := by norm_num [gI]

theorem gd_R0 : ¬ ((11 : ℕ) : ℤ) ∣ gI' 20 := by norm_num [gI']

theorem Rk_cong : ((11 : ℕ) : ℤ) ∣ Rk - 20 := by norm_num [Rk]

theorem g_Rk : ((11 : ℕ) : ℤ) ^ 19 ∣ gI Rk := by norm_num [gI, Rk]

/-- Certificate that Q2 is prime: x² + 7 x + 5 ∈ Q2 for x = el 0 0 1, irreducible mod 11. -/
theorem cert : (el 0 0 1) ^ 2 + ((7 : ℤ) : 𝓞 K) * (el 0 0 1) + ((5 : ℤ) : 𝓞 K) =
    ((11 : ℕ) : 𝓞 K) * (el 334367144679084288070404091578398164580367230031667521297497022991660661715964388351 (-1812747506744910990137253139343757318070872258564734062) 50657861889811588513421328717143288081733) + hθ 20 * (el 7 5 0) := by
  to_K
  linear_combination ((-553359709669936631889037240507/332015825801961875718144000000 : K) + (1/332015825801961875718144000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 11, n ^ 2 + ((7 : ℤ) : ZMod 11) * n + ((5 : ℤ) : ZMod 11) ≠ 0 := by
  decide

/-- 11 = Q1 * Q2 with Q1, Q2 distinct primes of norms 11, 11². -/
theorem dec : TwoPrimes 11 Q1 Q2 1 2 1 1 := twoPrimes_A g_R0 g_R0' cert irr

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 11 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 11 ^ 2 := dec.norm2

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((11 : ℕ) : 𝓞 K)} = Q1 * Q2 := by
  have h := dec.span_eq
  rwa [pow_one, pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 11. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((11 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 11-adic valuation of A + B * Rk, if it is < 19. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 19) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 11) (R0 := 20) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 11-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (11 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 19) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (11 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ n) (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ n) (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast2 h1 h2
  rwa [one_mul] at h

end

end Elkies28.BadKD.P11
