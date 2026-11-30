/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 13 (shape A: Q1 of degree 1, Q2 of degree 2, unramified)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P13

noncomputable section

theorem fact : Fact (Nat.Prime 13) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 13^18 (and 13^18 > 2^64), congruent to 7 modulo 13. -/
def Rk : ℤ := 83837371153057441511

/-- The prime of degree 1 above 13. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), θ' - ((7 : ℤ) : 𝓞 K)}

/-- The prime of degree 2 above 13. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), hθ 7}

theorem g_R0 : ((13 : ℕ) : ℤ) ∣ gI 7 := by norm_num [gI]

theorem g_R0' : ¬ ((13 : ℕ) : ℤ) ^ 2 ∣ gI 7 := by norm_num [gI]

theorem gd_R0 : ¬ ((13 : ℕ) : ℤ) ∣ gI' 7 := by norm_num [gI']

theorem Rk_cong : ((13 : ℕ) : ℤ) ∣ Rk - 7 := by norm_num [Rk]

theorem g_Rk : ((13 : ℕ) : ℤ) ^ 18 ∣ gI Rk := by norm_num [gI, Rk]

/-- Certificate that Q2 is prime: x² + 3 x + 1 ∈ Q2 for x = el 0 0 1, irreducible mod 13. -/
theorem cert : (el 0 0 1) ^ 2 + ((3 : ℤ) : 𝓞 K) * (el 0 0 1) + ((1 : ℤ) : 𝓞 K) =
    ((13 : ℕ) : 𝓞 K) * (el 88124943066614135049351439285704040440351746468301603291211789147879 (-1533863274938001607039214194829333115290008854643372668) 42864344675994421049818049001246779564543) + hθ 7 * (el 2 0 0) := by
  to_K
  linear_combination ((-172358797240507/332015825801961875718144000000 : K) + (1/332015825801961875718144000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 13, n ^ 2 + ((3 : ℤ) : ZMod 13) * n + ((1 : ℤ) : ZMod 13) ≠ 0 := by
  decide

/-- 13 = Q1 * Q2 with Q1, Q2 distinct primes of norms 13, 13². -/
theorem dec : TwoPrimes 13 Q1 Q2 1 2 1 1 := twoPrimes_A g_R0 g_R0' cert irr

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 13 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 13 ^ 2 := dec.norm2

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((13 : ℕ) : 𝓞 K)} = Q1 * Q2 := by
  have h := dec.span_eq
  rwa [pow_one, pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 13. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((13 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 13-adic valuation of A + B * Rk, if it is < 18. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 18) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 13) (R0 := 7) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 13-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (13 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 18) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (13 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ n) (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ n) (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast2 h1 h2
  rwa [one_mul] at h

end

end Elkies28.BadKD.P13
