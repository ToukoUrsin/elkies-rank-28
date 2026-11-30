/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 5 (three unramified primes of degree 1; 5 divides the index of ℤ[θ'])

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P5

noncomputable section

theorem fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩

attribute [local instance] fact

/-- Rk1 ≡ 2 mod 5 is a root of g modulo 5^28; Rk2 ≡ 373, Rk3 ≡ 1123 mod 5^4 are roots of g
modulo 5^31. Here 5^28 > 2^64. -/
def Rk1 : ℤ := 8941145729883271632

def Rk2 : ℤ := 6485751300080262248

def Rk3 : ℤ := 21826005954655606748

/-- The three primes above 5. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), θ' - ((2 : ℤ) : 𝓞 K)}

/-- Second generator (θ' - 7)(θ' - 373)/125. -/
def Q2 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), el (-1164059934318) 2068305566877 4609665156096}

/-- Second generator (θ' - 7)(θ' - 1123)/125. -/
def Q3 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), el (-1164059934282) 2068305566859 4609665156096}

theorem pi2_mem : el (-1164059934318) 2068305566877 4609665156096 ∈ Q2 := right_mem_span_pair _ _

theorem pi3_mem : el (-1164059934282) 2068305566859 4609665156096 ∈ Q3 := right_mem_span_pair _ _

theorem g_R0' : ¬ ((5 : ℕ) : ℤ) ^ 2 ∣ gI 2 := by norm_num [gI]

theorem gd_R0 : ¬ ((5 : ℕ) : ℤ) ∣ gI' 2 := by norm_num [gI']

theorem pi2_mul : ((125 : ℤ) : 𝓞 K) * (el (-1164059934318) 2068305566877 4609665156096) = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - ((373 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem pi3_mul : ((125 : ℤ) : 𝓞 K) * (el (-1164059934282) 2068305566859 4609665156096) = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - ((1123 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem pi_sub : el (-1164059934318) 2068305566877 4609665156096 - (el (-1164059934282) 2068305566859 4609665156096) = ((6 : ℤ) : 𝓞 K) * (θ' - ((7 : ℤ) : 𝓞 K)) := by
  to_K
  ring

theorem ident : (θ' - ((2 : ℤ) : 𝓞 K)) * (el (-1164059934318) 2068305566877 4609665156096) * (el (-1164059934282) 2068305566859 4609665156096) = ((5 : ℕ) : 𝓞 K) * (el (-9069773366346120811361002657141461507666057458670585914094782448439743640434640068217028877592078848792938836727640182579220940361939004) 3958850404692639261013914649682087034459420083280259858109713883785097362275837683798291615539558957184479650 (-16276345284360315374970407433099142151690545513724351403556019543665446765269593924043778051072)) := by
  to_K
  linear_combination ((321084198649208425360531331349416684014883684994863742389/15625 : K) + (-1509/15625 : K) * θ + (1/15625 : K) * θ ^ 2) * θ_rel

theorem span_pair_le {a b : 𝓞 K} {I : Ideal (𝓞 K)} (ha : a ∈ I) (hb : b ∈ I) :
    Ideal.span {a, b} ≤ I := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

/-- If 5 and θ' - 7 lie in a prime Q then Q1 ≤ Q. -/
theorem Q1_le {Q : Ideal (𝓞 K)} (h5 : ((5 : ℕ) : 𝓞 K) ∈ Q) (h7 : θ' - ((7 : ℤ) : 𝓞 K) ∈ Q) : Q1 ≤ Q := by
  have e : θ' - ((2 : ℤ) : 𝓞 K) = (θ' - ((7 : ℤ) : 𝓞 K)) + ((5 : ℕ) : 𝓞 K) := by
    push_cast; ring
  exact span_pair_le h5 (by rw [e]; exact Q.add_mem h7 h5)

/-- 5 = Q1 * Q2 * Q3 with distinct primes of norm 5. -/
theorem dec : ThreePrimes 5 Q1 Q2 Q3 := by
  obtain ⟨e1, e2, e3, hs⟩ := shapeT finrank_K
    (show ¬ ((5 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((2 : ℤ) : 𝓞 K)) by
      rw [norm_sub, dvd_neg]; exact g_R0')
    (not_sq_dvd_norm_of_mul 9 pi2_mul (by norm_num) (by norm_num [gI]))
    (not_sq_dvd_norm_of_mul 9 pi3_mul (by norm_num) (by norm_num [gI])) ident
  have e1' : Ideal.absNorm Q1 = 5 := e1
  have e2' : Ideal.absNorm Q2 = 5 := e2
  have e3' : Ideal.absNorm Q3 = 5 := e3
  have hs' : Ideal.span {((5 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := hs
  have hsq : ((5 : ℕ) : 𝓞 K) ∉ Q1 ^ 2 := natCast_notMem_P1_sq (p := 5) (R0 := 2) e1' gd_R0 g_R0'
  have h12 : Q1 ≠ Q2 := by
    intro heq
    apply hsq
    have hle : Ideal.span {((5 : ℕ) : 𝓞 K)} ≤ Q1 ^ 2 := by
      rw [hs', ← heq, sq]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self _)
  have h13 : Q1 ≠ Q3 := by
    intro heq
    apply hsq
    have hle : Ideal.span {((5 : ℕ) : 𝓞 K)} ≤ Q1 ^ 2 := by
      rw [hs', ← heq, mul_right_comm Q1 Q2 Q1, sq]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self _)
  have h23 : Q2 ≠ Q3 := by
    intro heq
    have hQ2 : Q2.IsPrime := isPrime_of_absNorm e2'
    have h5 : ((5 : ℕ) : 𝓞 K) ∈ Q2 := natCast_mem_of_absNorm e2'
    have hd : el (-1164059934318) 2068305566877 4609665156096 - (el (-1164059934282) 2068305566859 4609665156096) ∈ Q2 :=
      Q2.sub_mem pi2_mem (by rw [heq]; exact pi3_mem)
    rw [pi_sub] at hd
    rcases hQ2.mem_or_mem hd with h6 | h7
    · exact absurd ((intCast_mem_iff h5 hQ2.ne_top _).mp h6) (by norm_num)
    · exact h12 (eq_of_le_of_absNorm_dvd (ne_bot_of_absNorm e2') (Q1_le h5 h7)
        (by simp only [e1', e2', dvd_refl]))
  exact
    { norm1 := e1'
      norm2 := e2'
      norm3 := e3'
      ne12 := h12
      ne13 := h13
      ne23 := h23
      span_eq := hs' }

/-- If R ≢ 2 mod 5, R ≢ Rb mod 5^4 and 5^(k+3) ∣ g(R), then θ' - R ∈ Qa^k, where Qb is the
prime with generator πb = (θ' - 7)(θ' - Rb)/125. -/
theorem sub_mem_pow {Qa Qb : Ideal (𝓞 K)} (h : ThreePrimes 5 Qa Qb Q1) {πb : 𝓞 K} {Rb : ℤ}
    (hπb : πb ∈ Qb) (eb : ((125 : ℤ) : 𝓞 K) * πb = (θ' - ((7 : ℤ) : 𝓞 K)) * (θ' - (Rb : 𝓞 K)))
    {R : ℤ} {k : ℕ} (hR1 : ¬ ((5 : ℕ) : ℤ) ∣ R - 2) (hRb : ¬ ((5 : ℕ) : ℤ) ^ (3 + 1) ∣ Rb - R)
    (hk : ((5 : ℕ) : ℤ) ^ (k + 3) ∣ gI R) : θ' - (R : 𝓞 K) ∈ Qa ^ k := by
  have h5b : ((5 : ℕ) : 𝓞 K) ∈ Qb := natCast_mem_of_absNorm h.norm2
  have hPb : Prime Qb := Ideal.prime_of_isPrime h.ne_bot2 h.prime2
  have h7 : θ' - ((7 : ℤ) : 𝓞 K) ∉ Qb := by
    intro hm
    exact h.ne23 (eq_of_le_of_absNorm_dvd h.ne_bot2 (Q1_le h5b hm)
      (by simp only [h.norm3, h.norm2, dvd_refl])).symm
  have hRb4 : θ' - (Rb : 𝓞 K) ∈ Qb ^ (3 + 1) := by
    refine mem_pow_of_mul_mem hPb (b := θ' - ((7 : ℤ) : 𝓞 K)) ?_ h7
    rw [mul_comm (θ' - (Rb : 𝓞 K)), ← eb, pow_succ]
    refine Ideal.mul_mem_mul ?_ hπb
    have e : ((125 : ℤ) : 𝓞 K) = ((5 : ℕ) : 𝓞 K) ^ 3 := by norm_num
    rw [e]
    exact Ideal.pow_mem_pow h5b 3
  have hb4 : θ' - (R : 𝓞 K) ∉ Qb ^ (3 + 1) := by
    intro hm
    have hm' : ((Rb - R : ℤ) : 𝓞 K) ∈ Qb ^ (3 + 1) := by
      have e : ((Rb - R : ℤ) : 𝓞 K) = (θ' - (R : 𝓞 K)) - (θ' - (Rb : 𝓞 K)) := by
        push_cast; ring
      rw [e]
      exact (Qb ^ (3 + 1)).sub_mem hm hRb4
    exact hRb ((intCast_mem_pow_iff h.norm2 h.rot.natCast_notMem_sq1 (3 + 1) _).mp hm')
  have h1 : θ' - (R : 𝓞 K) ∉ Q1 ^ (0 + 1) := by
    rw [zero_add, pow_one]
    intro hm
    have hm' : ((R - 2 : ℤ) : 𝓞 K) ∈ Q1 := by
      have e : ((R - 2 : ℤ) : 𝓞 K) = (θ' - ((2 : ℤ) : 𝓞 K)) - (θ' - (R : 𝓞 K)) := by
        push_cast; ring
      rw [e]
      exact Q1.sub_mem (right_mem_span_pair _ _) hm
    exact hR1 ((intCast_mem_iff (natCast_mem_of_absNorm h.norm3) h.prime3.ne_top _).mp hm')
  have hx0 : θ' - (R : 𝓞 K) ≠ 0 := fun h0 => h1 (by rw [h0]; exact zero_mem _)
  exact h.mem_pow1 (n := k + 3) (c2 := 3) (c3 := 0) hx0
    (by rw [norm_sub, dvd_neg]; exact hk) hb4 h1 (by omega)

/-- Multiplicity of Q1 in A + B θ': the 5-adic valuation of A + B * Rk1, if it is < 28. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 5) (R0 := 2) dec.norm1 gd_R0 g_R0' (R := Rk1) (k := 28)
    (by norm_num [Rk1]) (by norm_num [gI, Rk1]) A B hj h1 h2

/-- Multiplicity of Q2 in A + B θ': the 5-adic valuation of A + B * Rk2, if it is < 28. -/
theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot pi3_mem pi3_mul (R := Rk2) (k := 28) (by norm_num [Rk2]) (by norm_num [Rk2])
      (by norm_num [gI, Rk2])) A B hj h1 h2

/-- Multiplicity of Q3 in A + B θ': the 5-adic valuation of A + B * Rk3, if it is < 28. -/
theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 28) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot.rot.swap23 pi2_mem pi2_mul (R := Rk3) (k := 28) (by norm_num [Rk3])
      (by norm_num [Rk3]) (by norm_num [gI, Rk3])) A B hj h1 h2

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem Q3_isPrime : Q3.IsPrime := dec.prime3

theorem absNorm_Q1 : Ideal.absNorm Q1 = 5 := dec.norm1

theorem absNorm_Q2 : Ideal.absNorm Q2 = 5 := dec.norm2

theorem absNorm_Q3 : Ideal.absNorm Q3 = 5 := dec.norm3

theorem span_p : Ideal.span {((5 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := dec.span_eq

/-- Q1, Q2, Q3 are the only primes of 𝓞 K containing 5. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((5 : ℕ) : 𝓞 K) ∈ P) :
    P = Q1 ∨ P = Q2 ∨ P = Q3 :=
  dec.eq_of_mem hP h

/-- Norm-sum formula: n is the 5-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (5 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (5 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  dec.sum_linear A B h1 h2

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.multiplicity_intCast1 h1 h2

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.multiplicity_intCast1 h1 h2

theorem mult_int_Q3 {n : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ n) (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q3 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.rot.multiplicity_intCast1 h1 h2

end

end Elkies28.BadKD.P5
