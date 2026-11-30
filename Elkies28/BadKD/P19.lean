/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 19 (shape R: Q1 unramified of degree 1, Q2 ramified of degree 1)

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P19

noncomputable section

theorem fact : Fact (Nat.Prime 19) := ⟨by norm_num⟩

attribute [local instance] fact

/-- A root of g modulo 19^16 (and 19^16 > 2^64), congruent to 4 modulo 19. -/
def Rk : ℤ := 157150132915535378396

/-- The unramified prime above 19. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((19 : ℕ) : 𝓞 K), θ' - ((4 : ℤ) : 𝓞 K)}

/-- The ramified prime above 19; its second generator is (θ' - 4)(θ' - 161)/19. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((19 : ℕ) : 𝓞 K), el (-7658289041658) 13607273466330 30326744448000}

theorem g_R0 : ((19 : ℕ) : ℤ) ∣ gI 4 := by norm_num [gI]

theorem g_R0' : ¬ ((19 : ℕ) : ℤ) ^ 2 ∣ gI 4 := by norm_num [gI]

theorem gd_R0 : ¬ ((19 : ℕ) : ℤ) ∣ gI' 4 := by norm_num [gI']

theorem Rk_cong : ((19 : ℕ) : ℤ) ∣ Rk - 4 := by norm_num [Rk]

theorem g_Rk : ((19 : ℕ) : ℤ) ^ 16 ∣ gI Rk := by norm_num [gI, Rk]

theorem pi_mul : ((19 : ℤ) : 𝓞 K) * (el (-7658289041658) 13607273466330 30326744448000) = (θ' - ((4 : ℤ) : 𝓞 K)) * (θ' - ((161 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem ident : (θ' - ((4 : ℤ) : 𝓞 K)) * (el (-7658289041658) 13607273466330 30326744448000) ^ 2 = ((19 : ℕ) : 𝓞 K) * (el (-103306027736665795070356951828134812696662886566356411049575747514576606366526328307065548376337912463432281149154032456239603056557421188) 45091877513721015055651271935777813123546995666758345935342285858064991325716603332613246204023004790801720068 (-185389922049956209165995460383076737869759626913688486763817794576626215710709341372456355328000)) := by
  to_K
  linear_combination ((321084198649208425360531331349416684014883684994863332864/361 : K) + (-331/361 : K) * θ + (1/361 : K) * θ ^ 2) * θ_rel

theorem norm_pi : ¬ ((19 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (el (-7658289041658) 13607273466330 30326744448000) :=
  not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI])

/-- 19 = Q1 * Q2² with Q1, Q2 distinct primes of norm 19. -/
theorem dec : TwoPrimes 19 Q1 Q2 1 1 1 2 := twoPrimes_R g_R0' gd_R0 norm_pi ident

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem absNorm_Q1 : Ideal.absNorm Q1 = 19 := by
  have h := dec.norm1
  rwa [pow_one] at h

theorem absNorm_Q2 : Ideal.absNorm Q2 = 19 := by
  have h := dec.norm2
  rwa [pow_one] at h

theorem Q1_ne_Q2 : Q1 ≠ Q2 := dec.ne

theorem span_p : Ideal.span {((19 : ℕ) : 𝓞 K)} = Q1 * Q2 ^ 2 := by
  have h := dec.span_eq
  rwa [pow_one] at h

/-- Q1 and Q2 are the only primes of 𝓞 K containing 19. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((19 : ℕ) : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 :=
  dec.eq_of_mem hP h

/-- Multiplicity of Q1 in A + B θ': the 19-adic valuation of A + B * Rk, if it is < 16. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (19 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 19) (R0 := 4) absNorm_Q1 gd_R0 g_R0' Rk_cong g_Rk A B hj h1 h2

/-- Norm-sum formula: n is the 19-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (19 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n := by
  have h := dec.sum_linear A B h1 h2
  rwa [one_mul, one_mul] at h

theorem mult_Q2 (A B : ℤ) {j n : ℕ} (hj : j < 16) (h1 : (19 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * Rk) (h3 : (19 : ℤ) ^ n ∣ Nlin A B)
    (h4 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
  have a := mult_Q1 A B hj h1 h2
  have b := mult_sum A B h3 h4
  omega

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ n) (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h := dec.multiplicity_intCast1 h1 h2
  rwa [one_mul] at h

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ n) (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = 2 * v := dec.multiplicity_intCast2 h1 h2

end

end Elkies28.BadKD.P19
