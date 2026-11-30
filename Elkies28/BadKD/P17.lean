/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 17 (shape R: Q1 unramified of degree 1, Q2 ramified of degree 1)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P17

noncomputable section

theorem fact : Fact (Nat.Prime 17) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 17^16 (and 17^16 > 2^64), congruent to 6 modulo 17. -/
def Rk : ℤ := 24937201059539394084

/-- The unramified prime above 17. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), θ' - ((6 : ℤ) : 𝓞 K)}

/-- The ramified prime above 17; its second generator is (θ' - 142)(θ' - 2965)/289. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), el (-503486129322) 894595833396 1993799808000}

theorem g_R0 : ((17 : ℕ) : ℤ) ∣ gI 6 := by norm_num [gI]

theorem g_R0' : ¬ ((17 : ℕ) : ℤ) ^ 2 ∣ gI 6 := by norm_num [gI]

theorem gd_R0 : ¬ ((17 : ℕ) : ℤ) ∣ gI' 6 := by norm_num [gI']

theorem Rk_cong : ((17 : ℕ) : ℤ) ∣ Rk - 6 := by norm_num [Rk]

theorem g_Rk : ((17 : ℕ) : ℤ) ^ 16 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((289 : ℤ) : 𝓞 K) * (el (-503486129322) 894595833396 1993799808000) = (θ' - ((142 : ℤ) : 𝓞 K)) * (θ' - ((2965 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem ident : (θ' - ((6 : ℤ) : 𝓞 K)) * (el (-503486129322) 894595833396 1993799808000) ^ 2 = ((17 : ℕ) : 𝓞 K) * (el (-499047470446524324905661860729056996786585366666264102375745228319455718484164770941245776097997730064197438219086607653484494648987284) 217828406569543582393658032587495282355541763432242877458370006651606053360210938872833678842386652573308492 (-895575734275106323150545408265912483768621067527519624765600580707064537876954402979664896000)) := by
  to_K
  linear_combination ((321084198649208425360531331349416684014883684994873818166/83521 : K) + (-6217/83521 : K) * θ + (1/83521 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((17 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-503486129322) 894595833396 1993799808000) :=
  not_sq_dvd_norm_of_mul 6 pi_mul (by norm_num) (by norm_num [gI])

/-- 17 = Q1 * Q2² with Q1, Q2 distinct primes of norm 17. -/
theorem dec : TwoPrimes 17 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 17 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 17 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((17 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 17. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((17 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 17-adic valuation of A + B * Rk, if it is < 16. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 17) (R0 := 6) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 17-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (17 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 16) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (17 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ n) (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ n) (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P17
