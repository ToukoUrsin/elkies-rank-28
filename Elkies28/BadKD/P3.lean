/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Basic

/-!
# The primes of 𝓞 K above 3 (three unramified primes of degree 1; 3 divides the index of ℤ[θ'])

The data in this file was computed with PARI/GP; every fact is re-proved here.
-/

open NumberField

namespace Elkies28.BadKD.P3

noncomputable section

theorem fact : Fact (Nat.Prime 3) := ⟨by norm_num⟩

attribute [local instance] fact

/-- Rk_i ≡ 1 + 3 r_i mod 9 is a root of g modulo 3^43; here 3^41 > 2^64. -/
def Rk1 : ℤ := 3 * 4435539870885260490 + 1

def Rk2 : ℤ := 3 * 11866029849100044550 + 1

def Rk3 : ℤ := 3 * 8013761198128552562 + 1

theorem Rk1_eq : Rk1 = 13306619612655781471 := by norm_num [Rk1]

theorem Rk2_eq : Rk2 = 35598089547300133651 := by norm_num [Rk2]

theorem Rk3_eq : Rk3 = 24041283594385657687 := by norm_num [Rk3]

/-- The three primes above 3: (3, ω₂' - r) for r = 3, 4, 2, where ω₂' = (θ' - 1)/3. -/
def Q1 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((3 : ℤ) : 𝓞 K)}

def Q2 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((4 : ℤ) : 𝓞 K)}

def Q3 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), ω₂' - ((2 : ℤ) : 𝓞 K)}

theorem mem1 : ω₂' - ((3 : ℤ) : 𝓞 K) ∈ Q1 := right_mem_span_pair _ _

theorem mem2 : ω₂' - ((4 : ℤ) : 𝓞 K) ∈ Q2 := right_mem_span_pair _ _

theorem mem3 : ω₂' - ((2 : ℤ) : 𝓞 K) ∈ Q3 := right_mem_span_pair _ _

theorem three_mul_sub (r : ℤ) :
    ((3 : ℤ) : 𝓞 K) * (ω₂' - (r : 𝓞 K)) = θ' - ((3 * r + 1 : ℤ) : 𝓞 K) := by
  rw [mul_sub, three_mul_ω₂']
  push_cast
  ring

theorem norm_pi (r : ℤ) (h : ¬ ((3 : ℕ) : ℤ) ^ (3 + 2) ∣ gI (3 * r + 1)) :
    ¬ ((3 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (ω₂' - (r : 𝓞 K)) := by
  have h' := norm_of_mul_eq (three_mul_sub r)
  rw [norm_sub] at h'
  exact not_dvd_of_mul_eq (m := 3) h' (by norm_num) (by rw [dvd_neg]; exact h)

theorem ident : (ω₂' - ((3 : ℤ) : 𝓞 K)) * (ω₂' - ((4 : ℤ) : 𝓞 K)) * (ω₂' - ((2 : ℤ) : 𝓞 K)) = ((3 : ℕ) : 𝓞 K) * (el (-27244730307184637208519889924245949448661382884393780392242072184540697666934838180) 11892007357378089828167827087015432741291902153744465090 (-192069381504000)) := by
  to_K
  linear_combination ((1/27 : K)) * θ_rel

/-- 3 = Q1 * Q2 * Q3 with distinct primes of norm 3. -/
theorem dec : ThreePrimes 3 Q1 Q2 Q3 := by
  obtain ⟨e1, e2, e3, hs⟩ := shapeT finrank_K (norm_pi 3 (by norm_num [gI]))
    (norm_pi 4 (by norm_num [gI])) (norm_pi 2 (by norm_num [gI])) ident
  have e1' : Ideal.absNorm Q1 = 3 := e1
  have e2' : Ideal.absNorm Q2 = 3 := e2
  have e3' : Ideal.absNorm Q3 = 3 := e3
  exact
    { norm1 := e1'
      norm2 := e2'
      norm3 := e3'
      ne12 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e1') (ne_top_of_absNorm e1') mem1 mem2
        (c := 1) (by push_cast; ring) (by norm_num)
      ne13 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e1') (ne_top_of_absNorm e1') mem1 mem3
        (c := -1) (by push_cast; ring) (by norm_num)
      ne23 := ne_of_sub_eq_intCast (natCast_mem_of_absNorm e2') (ne_top_of_absNorm e2') mem2 mem3
        (c := -2) (by push_cast; ring) (by norm_num)
      span_eq := hs }

/-- θ' - (3r+1) = 3 (ω₂' - r) is not in Q² when Q = (3, ω₂' - rj) with r ≢ rj mod 3. -/
theorem sub_notMem_sq {Q Q' Q'' : Ideal (𝓞 K)} (h : ThreePrimes 3 Q Q' Q'') {rj r : ℤ}
    (hmem : ω₂' - (rj : 𝓞 K) ∈ Q) (hr : ¬ ((3 : ℕ) : ℤ) ∣ r - rj) :
    θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ∉ Q ^ (1 + 1) := by
  intro hx
  have hprime : Prime Q := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have h3 : ((3 : ℕ) : 𝓞 K) ∈ Q := natCast_mem_of_absNorm h.norm1
  have hnot : ω₂' - (r : 𝓞 K) ∉ Q := by
    intro hm
    have hm' : ((r - rj : ℤ) : 𝓞 K) ∈ Q := by
      have e2 : ((r - rj : ℤ) : 𝓞 K) = (ω₂' - (rj : 𝓞 K)) - (ω₂' - (r : 𝓞 K)) := by
        push_cast; ring
      rw [e2]
      exact Q.sub_mem hmem hm
    exact hr ((intCast_mem_iff h3 h.prime1.ne_top _).mp hm')
  rw [← three_mul_sub r] at hx
  have h3' : ((3 : ℤ) : 𝓞 K) ∈ Q ^ (1 + 1) := mem_pow_of_mul_mem hprime hx hnot
  have e : ((3 : ℤ) : 𝓞 K) = ((3 : ℕ) : 𝓞 K) := by norm_num
  rw [e] at h3'
  exact h.natCast_notMem_sq1 h3'

/-- If r ≡ r_a mod 3 (i.e. r ≢ r_b, r_c) and 3^(k+2) ∣ g(3r+1) then θ' - (3r+1) ∈ Qa^k. -/
theorem sub_mem_pow {Qa Qb Qc : Ideal (𝓞 K)} (h : ThreePrimes 3 Qa Qb Qc) {rb rc r : ℤ} {k : ℕ}
    (hb : ω₂' - (rb : 𝓞 K) ∈ Qb) (hc : ω₂' - (rc : 𝓞 K) ∈ Qc)
    (hrb : ¬ ((3 : ℕ) : ℤ) ∣ r - rb) (hrc : ¬ ((3 : ℕ) : ℤ) ∣ r - rc)
    (hk : ((3 : ℕ) : ℤ) ^ (k + 2) ∣ gI (3 * r + 1)) :
    θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ∈ Qa ^ k := by
  have hx2 := sub_notMem_sq h.rot hb hrb
  have hx3 := sub_notMem_sq h.rot.rot hc hrc
  have hx0 : θ' - ((3 * r + 1 : ℤ) : 𝓞 K) ≠ 0 := fun h0 => hx2 (by rw [h0]; exact zero_mem _)
  exact h.mem_pow1 (n := k + 2) (c2 := 1) (c3 := 1) hx0
    (by rw [norm_sub, dvd_neg]; exact hk) hx2 hx3 (by omega)

/-- Multiplicity of Q1 in A + B θ': the 3-adic valuation of A + B * Rk1, if it is < 41. -/
theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow dec (r := 4435539870885260490) (k := 41) mem2 mem3 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

/-- Multiplicity of Q2 in A + B θ': the 3-adic valuation of A + B * Rk2, if it is < 41. -/
theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot (r := 11866029849100044550) (k := 41) mem3 mem1 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

/-- Multiplicity of Q3 in A + B θ': the 3-adic valuation of A + B * Rk3, if it is < 41. -/
theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 41) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow dec.rot.rot (r := 8013761198128552562) (k := 41) mem1 mem2 (by norm_num) (by norm_num)
      (by norm_num [gI])) A B hj h1 h2

theorem Q1_isPrime : Q1.IsPrime := dec.prime1

theorem Q2_isPrime : Q2.IsPrime := dec.prime2

theorem Q3_isPrime : Q3.IsPrime := dec.prime3

theorem absNorm_Q1 : Ideal.absNorm Q1 = 3 := dec.norm1

theorem absNorm_Q2 : Ideal.absNorm Q2 = 3 := dec.norm2

theorem absNorm_Q3 : Ideal.absNorm Q3 = 3 := dec.norm3

theorem span_p : Ideal.span {((3 : ℕ) : 𝓞 K)} = Q1 * Q2 * Q3 := dec.span_eq

/-- Q1, Q2, Q3 are the only primes of 𝓞 K containing 3. -/
theorem eq_of_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h : ((3 : ℕ) : 𝓞 K) ∈ P) :
    P = Q1 ∨ P = Q2 ∨ P = Q3 :=
  dec.eq_of_mem hP h

/-- Norm-sum formula: n is the 3-adic valuation of the norm Nlin A B. -/
theorem mult_sum (A B : ℤ) {n : ℕ} (h1 : (3 : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (3 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  dec.sum_linear A B h1 h2

/-- Rational integers. -/
theorem mult_int_Q1 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.multiplicity_intCast1 h1 h2

theorem mult_int_Q2 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.multiplicity_intCast1 h1 h2

theorem mult_int_Q3 {n : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ n) (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q3 (Ideal.span {(n : 𝓞 K)}) = v :=
  dec.rot.rot.multiplicity_intCast1 h1 h2

end

end Elkies28.BadKD.P3
