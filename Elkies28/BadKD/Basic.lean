/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.Field
import Elkies28.BadKD.Generic

/-!
# Bad primes of K by explicit ideals: K-specific tools

* ω₂' ω₃' : 𝓞 K and el a b c = a + b ω₂' + c ω₃' (coordinates in the integral basis 1, ω₂, ω₃);
* gI R = g(R), gI' R = g'(R), hθ R = (g(θ') - g(R)) / (θ' - R), Nlin A B = N(A + B θ');
* P1 p R = (p, θ' - R) and its properties when R is a simple root of g mod p;
* twoPrimes_A, twoPrimes_R: the decomposition of p in shapes A and R from explicit data.
-/

open NumberField

set_option linter.unusedSectionVars false

namespace Elkies28.BadKD

noncomputable section

/-- (θ - 1)/3 in the ring of integers. -/
def ω₂' : 𝓞 K := ⟨ω₂, isIntegral_ω₂⟩

/-- (θ² - 86179398620255 θ + 231686890412236)/576208144512000 in the ring of integers. -/
def ω₃' : 𝓞 K := ⟨ω₃, isIntegral_ω₃⟩

@[simp] theorem algebraMap_ω₂' : algebraMap (𝓞 K) K ω₂' = ω₂ := rfl

@[simp] theorem algebraMap_ω₃' : algebraMap (𝓞 K) K ω₃' = ω₃ := rfl

/-- The element a + b ω₂' + c ω₃' of 𝓞 K. -/
def el (a b c : ℤ) : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * ω₂' + (c : 𝓞 K) * ω₃'

/-- g(R) for the cubic g = X³ - 3X² - a4' X + a6 defining K. -/
def gI (R : ℤ) : ℤ := R ^ 3 - 3 * R ^ 2 - 321084198649208425360531331349416684014883684994863304024 * R + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

/-- g'(R). -/
def gI' (R : ℤ) : ℤ := 3 * R ^ 2 - 6 * R - 321084198649208425360531331349416684014883684994863304024

/-- The norm form N(A + B θ'). -/
def Nlin (A B : ℤ) : ℤ := A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2 - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3

/-- The cofactor of θ' - R:  (θ' - R) * hθ R = -g(R). -/
def hθ (R : ℤ) : 𝓞 K :=
  θ' ^ 2 + ((R : 𝓞 K) - 3) * θ' + ((R : 𝓞 K) ^ 2 - 3 * (R : 𝓞 K) - 321084198649208425360531331349416684014883684994863304024)

theorem θ'_rel : θ' ^ 3 - 3 * θ' ^ 2 - 321084198649208425360531331349416684014883684994863304024 * θ' + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 = 0 := by
  apply RingOfIntegers.coe_injective
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, algebraMap_θ']
  exact θ_rel

/-- Move an identity in 𝓞 K between polynomial expressions in θ', ω₂', ω₃', el, hθ and integer
casts to K; close it afterwards with linear_combination (q) * θ_rel. -/
macro "to_K" : tactic => `(tactic| (
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast))

theorem three_mul_ω₂' : ((3 : ℤ) : 𝓞 K) * ω₂' = θ' - ((1 : ℤ) : 𝓞 K) := by
  to_K
  ring

theorem sub_mul_hθ (R : ℤ) : (θ' - (R : 𝓞 K)) * hθ R = -((gI R : ℤ) : 𝓞 K) := by
  rw [hθ, gI]
  push_cast
  linear_combination θ'_rel

theorem hθ_eq (R : ℤ) :
    hθ R = ((gI' R : ℤ) : 𝓞 K) + (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) - 3) := by
  rw [hθ, gI']
  push_cast
  ring

theorem norm_sub (R : ℤ) : Algebra.norm ℤ (θ' - (R : 𝓞 K)) = -gI R := by
  have h := norm_θ' (-R) 1
  have e : ((-R : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ' = θ' - (R : 𝓞 K) := by push_cast; ring
  rw [e] at h
  rw [h, gI]
  ring

theorem norm_linear (A B : ℤ) : Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') = Nlin A B := by
  rw [norm_θ', Nlin]

theorem norm_intCast (d : ℤ) : Algebra.norm ℤ ((d : ℤ) : 𝓞 K) = d ^ 3 := by
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) d, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_K]

theorem norm_of_mul_eq {d : ℤ} {π x : 𝓞 K} (h : (d : 𝓞 K) * π = x) :
    d ^ 3 * Algebra.norm ℤ π = Algebra.norm ℤ x := by
  rw [← h, map_mul, norm_intCast]

/-- If d π = (θ' - a)(θ' - b) and p^(m+2) does not divide g(a) g(b) while p^m divides d³,
then p² does not divide N(π). -/
theorem not_sq_dvd_norm_of_mul {p : ℕ} {d a b : ℤ} {π : 𝓞 K} (m : ℕ)
    (h : (d : 𝓞 K) * π = (θ' - (a : 𝓞 K)) * (θ' - (b : 𝓞 K))) (hd : (p : ℤ) ^ m ∣ d ^ 3)
    (hM : ¬ (p : ℤ) ^ (m + 2) ∣ gI a * gI b) : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π := by
  have h' := norm_of_mul_eq h
  rw [map_mul, norm_sub, norm_sub, neg_mul_neg] at h'
  exact not_dvd_of_mul_eq h' hd hM

theorem norm_hθ {R : ℤ} (hR : gI R ≠ 0) : Algebra.norm ℤ (hθ R) = gI R ^ 2 := by
  have h := congrArg (Algebra.norm ℤ) (sub_mul_hθ R)
  rw [map_mul, norm_sub, ← Int.cast_neg, norm_intCast] at h
  have hne : -gI R ≠ 0 := neg_ne_zero.mpr hR
  apply mul_left_cancel₀ hne
  rw [h]
  ring

/-- The ideal (p, θ' - R). -/
def P1 (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ' - (R : 𝓞 K)}

/-- The ideal (p, hθ R). -/
def P2A (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), hθ R}

theorem natCast_mem_P1 (p : ℕ) (R : ℤ) : (p : 𝓞 K) ∈ P1 p R := left_mem_span_pair _ _

theorem self_mem_P1 (p : ℕ) (R : ℤ) : θ' - (R : 𝓞 K) ∈ P1 p R := right_mem_span_pair _ _

theorem natCast_mem_P2A (p : ℕ) (R : ℤ) : (p : 𝓞 K) ∈ P2A p R := left_mem_span_pair _ _

theorem hθ_mem_P2A (p : ℕ) (R : ℤ) : hθ R ∈ P2A p R := right_mem_span_pair _ _

theorem sub_mem_P1 {p : ℕ} {R0 R : ℤ} (hR : (p : ℤ) ∣ R - R0) : θ' - (R : 𝓞 K) ∈ P1 p R0 := by
  obtain ⟨c, hc⟩ := hR
  have h2 : R = R0 + p * c := by linarith
  subst h2
  have e : θ' - ((R0 + (p : ℤ) * c : ℤ) : 𝓞 K) =
      (θ' - (R0 : 𝓞 K)) - (p : 𝓞 K) * (c : 𝓞 K) := by
    push_cast; ring
  rw [e]
  exact (P1 p R0).sub_mem (self_mem_P1 p R0) ((P1 p R0).mul_mem_right _ (natCast_mem_P1 p R0))

section SimpleRoot

variable {p : ℕ} [hp : Fact p.Prime] {R0 : ℤ}

theorem hθ_notMem_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) : hθ R ∉ P1 p R0 := by
  intro hmem
  have h1 : ((gI' R : ℤ) : 𝓞 K) ∈ P1 p R0 := by
    have e : ((gI' R : ℤ) : 𝓞 K) = hθ R - (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) - 3) := by
      rw [hθ_eq R]; ring
    rw [e]
    exact (P1 p R0).sub_mem hmem ((P1 p R0).mul_mem_right _ (sub_mem_P1 hR))
  have h2 : (p : ℤ) ∣ gI' R :=
    (intCast_mem_iff (natCast_mem_P1 p R0) (ne_top_of_absNorm hQ) _).mp h1
  apply hd
  obtain ⟨c, hc⟩ := hR
  have e : gI' R0 = gI' R - (p : ℤ) * (c * (3 * (R + R0) - 6)) := by
    simp only [gI']
    linear_combination (-(3 * (R + R0) - 6)) * hc
  rw [e]
  exact dvd_sub h2 (Dvd.intro _ rfl)

/-- Hensel in ideal form: if R ≡ R0 mod p and p^k ∣ g(R) then θ' - R ∈ (p, θ' - R0)^k. -/
theorem sub_mem_P1_pow (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) {k : ℕ} (hk : (p : ℤ) ^ k ∣ gI R) :
    θ' - (R : 𝓞 K) ∈ P1 p R0 ^ k := by
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  refine mem_pow_of_mul_mem hP (b := hθ R) ?_ (hθ_notMem_P1 hQ hd hR)
  rw [sub_mul_hθ]
  obtain ⟨c, hc⟩ := hk
  rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact neg_mem ((P1 p R0 ^ k).mul_mem_right _ (Ideal.pow_mem_pow (natCast_mem_P1 p R0) k))

theorem natCast_notMem_P1_sq (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) : (p : 𝓞 K) ∉ P1 p R0 ^ 2 := by
  intro hmem
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have h1 : (p : ℤ) ∣ gI R0 := by
    have h := Ideal.absNorm_dvd_norm_of_mem (self_mem_P1 p R0)
    rw [hQ, norm_sub, dvd_neg] at h
    exact h
  obtain ⟨c, hc⟩ := h1
  have hmem2 : θ' - (R0 : 𝓞 K) ∈ P1 p R0 ^ 2 := by
    refine mem_pow_of_mul_mem hP (b := hθ R0) ?_ (hθ_notMem_P1 hQ hd (by rw [sub_self]; exact dvd_zero _))
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]
    exact neg_mem ((P1 p R0 ^ 2).mul_mem_right _ hmem)
  have h := Ideal.absNorm_dvd_norm_of_mem hmem2
  rw [map_pow, hQ, norm_sub, dvd_neg] at h
  exact h2 (by exact_mod_cast h)

/-- Multiplicity of (p, θ' - R0) in a linear element, read off from a root R of g mod p^k. -/
theorem multiplicity_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {R : ℤ} {k : ℕ} (hR : (p : ℤ) ∣ R - R0)
    (hk : (p : ℤ) ^ k ∣ gI R) (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2' : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity (P1 p R0) (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear hQ (natCast_notMem_P1_sq hQ hd h2) (sub_mem_P1_pow hQ hd hR hk) A B hj h1 h2'

/-- Shape A: p = Q1 * Q2 with Q1 = (p, θ' - R0) of degree 1 and Q2 = (p, hθ R0) of degree 2. -/
theorem twoPrimes_A (h1 : (p : ℤ) ∣ gI R0) (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {x u v : 𝓞 K} {s t : ℤ}
    (hx : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) = (p : 𝓞 K) * u + hθ R0 * v)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) :
    TwoPrimes p (P1 p R0) (P2A p R0) 1 2 1 1 := by
  have hg0 : gI R0 ≠ 0 := fun h0 => h2 (by rw [h0]; exact dvd_zero _)
  obtain ⟨c, hc⟩ := h1
  have hpc : ¬ (p : ℤ) ∣ c := fun ⟨e, he⟩ => h2 ⟨e, by rw [hc, he]; ring⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hN2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ (hθ R0) := by
    rw [norm_hθ hg0, hc]
    intro h
    have h' : (p : ℤ) ^ 2 * (p : ℤ) ∣ (p : ℤ) ^ 2 * c ^ 2 := by
      have e : ((p : ℤ) * c) ^ 2 = (p : ℤ) ^ 2 * c ^ 2 := by ring
      rw [← e, ← pow_succ]
      exact h
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hpi.ne_zero)).mp h'
    exact hpc (hpi.dvd_of_dvd_pow h'')
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by
    rw [norm_sub, dvd_neg]; exact h2
  have hid : (θ' - (R0 : 𝓞 K)) * hθ R0 = (p : 𝓞 K) * (-(c : 𝓞 K)) := by
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]; ring
  obtain ⟨e1, e2, hs⟩ := shapeA finrank_K hN1 hN2 hid
  have e1' : Ideal.absNorm (P1 p R0) = p := e1
  have e2' : Ideal.absNorm (P2A p R0) = p ^ 2 := e2
  have hs' : Ideal.span {(p : 𝓞 K)} = P1 p R0 * P2A p R0 := hs
  have hmem : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) ∈ P2A p R0 := by
    rw [hx]
    exact (P2A p R0).add_mem ((P2A p R0).mul_mem_right _ (natCast_mem_P2A p R0))
      ((P2A p R0).mul_mem_right _ (hθ_mem_P2A p R0))
  refine
    { prime1 := isPrime_of_absNorm e1'
      prime2 := isPrime_of_absNorm_sq e2' x s t hmem hirr
      norm1 := by rw [pow_one]; exact e1'
      norm2 := e2'
      ne := ?_
      span_eq := by rw [pow_one, pow_one]; exact hs' }
  intro heq
  have h := congrArg Ideal.absNorm heq
  rw [e1', e2'] at h
  have h2le := hp.out.two_le
  nlinarith

/-- Shape R: p = Q1 * Q2² with Q1 = (p, θ' - R0), Q2 = (p, π), from (θ' - R0) π² = p w. -/
theorem twoPrimes_R {π w : 𝓞 K} (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (hπ : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π)
    (hid : (θ' - (R0 : 𝓞 K)) * π ^ 2 = (p : 𝓞 K) * w) :
    TwoPrimes p (P1 p R0) (Ideal.span {(p : 𝓞 K), π}) 1 1 1 2 := by
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by
    rw [norm_sub, dvd_neg]; exact h2
  obtain ⟨e1, e2, hs⟩ := shapeR finrank_K hN1 hπ hid
  have e1' : Ideal.absNorm (P1 p R0) = p := e1
  have hs' : Ideal.span {(p : 𝓞 K)} = P1 p R0 * Ideal.span {(p : 𝓞 K), π} ^ 2 := hs
  have hsq := natCast_notMem_P1_sq e1' hd h2
  refine
    { prime1 := isPrime_of_absNorm e1'
      prime2 := isPrime_of_absNorm e2
      norm1 := by rw [pow_one]; exact e1'
      norm2 := by rw [pow_one]; exact e2
      ne := ?_
      span_eq := by rw [pow_one]; exact hs' }
  intro heq
  apply hsq
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P1 p R0 ^ 2 := by
    rw [hs', ← heq]
    exact Ideal.mul_le_right
  exact hle (Ideal.mem_span_singleton_self _)

end SimpleRoot

/-- Norm-sum formula for linear elements (two primes over p). -/
theorem TwoPrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 e1 e2 : ℕ}
    (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    f1 * multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      f2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

/-- Norm-sum formula for linear elements (three primes over p). -/
theorem ThreePrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 Q3 : Ideal (𝓞 K)}
    (h : ThreePrimes p Q1 Q2 Q3) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

end

end Elkies28.BadKD
