/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 2 (shape R: Q1 unramified of degree 1, Q2 ramified of degree 1)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P2

noncomputable section

theorem fact : Fact (Nat.Prime 2) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 2^65 (and 2^65 > 2^64), congruent to 1 modulo 2. -/
def Rk : ℤ := 15649476776909805755

/-- The unramified prime above 2. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), θ' - ((1 : ℤ) : 𝓞 K)}

/-- The ramified prime above 2; its second generator is (θ' - 932)(θ' - 1211)/1024. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), el (-142097158853) 252478706889 562703266125}

theorem g_R0 : ((2 : ℕ) : ℤ) ∣ gI 1 := by norm_num [gI]

theorem g_R0' : ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ gI 1 := by norm_num [gI]

theorem gd_R0 : ¬ ((2 : ℕ) : ℤ) ∣ gI' 1 := by norm_num [gI']

theorem Rk_cong : ((2 : ℕ) : ℤ) ∣ Rk - 1 := by norm_num [Rk]

theorem g_Rk : ((2 : ℕ) : ℤ) ^ 65 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((1024 : ℤ) : 𝓞 K) * (el (-142097158853) 252478706889 562703266125) = (θ' - ((932 : ℤ) : 𝓞 K)) * (θ' - ((1211 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem ident : (θ' - ((1 : ℤ) : 𝓞 K)) * (el (-142097158853) 252478706889 562703266125) ^ 2 = ((2 : ℕ) : 𝓞 K) * (el (-337875387308974594301022688192928638594823235968901466517718702115824763316497628696149532795034767567600462879042943027112966441848939) 147478670056635113843303728283985049228283080993776480973390167488725744463754603906630214024763509176581532 (-606341111822438067755491063173919755171825281206702464737056672291990748965867598407224217500)) := by
  to_K
  linear_combination ((321084198649208425360531331349416684014883684994870145211/1048576 : K) + (-1071/262144 : K) * θ + (1/1048576 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-142097158853) 252478706889 562703266125) :=
  not_sq_dvd_norm_of_mul 30 pi_mul (by norm_num) (by norm_num [gI])

/-- 2 = Q1 * Q2² with Q1, Q2 distinct primes of norm 2. -/
theorem dec : TwoPrimes 2 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 2 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 2 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((2 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 2. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((2 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 2-adic valuation of A + B * Rk, if it is < 65. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 65) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 2) (R0 := 1) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 2-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (2 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 65) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (2 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ n) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ n) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P2
