/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.GoodPrimes
import Elkies28.BadKD.Basic

/-!
# Bad primes: bridge to the local class interface of GoodPrimes.lean

For a prime p decomposed as in TwoPrimes / ThreePrimes, the local class localClass p I of a
nonzero ideal I is the product of the classes of the primes over p raised to the multiplicities
computed in the files P2 ... P48463.
-/

open NumberField UniqueFactorizationMonoid

namespace Elkies28.BadKD

section

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

theorem TwoPrimes.localClass_eq {Q1 Q2 : Ideal (𝓞 F)} {f1 f2 e1 e2 : ℕ}
    (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I * idealClass Q2 ^ multiplicity Q2 I := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P → P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    have hprime := prime_of_normalized_factor P hP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime hprime) hpP with rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact h.natCast_mem1
    · exact h.natCast_mem2
  rw [localClass_eq_prod_pow_count I {Q1, Q2} ht ht', Finset.prod_pair h.ne,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI]

theorem ThreePrimes.localClass_eq {Q1 Q2 Q3 : Ideal (𝓞 F)} (h : ThreePrimes p Q1 Q2 Q3)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I *
      (idealClass Q2 ^ multiplicity Q2 I * idealClass Q3 ^ multiplicity Q3 I) := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P →
      P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    have hprime := prime_of_normalized_factor P hP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime hprime) hpP with rfl | rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact natCast_mem_of_absNorm h.norm1
    · exact natCast_mem_of_absNorm h.norm2
    · exact natCast_mem_of_absNorm h.norm3
  have hnot : Q1 ∉ ({Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · exact h.ne12 h1
    · exact h.ne13 h1
  rw [localClass_eq_prod_pow_count I {Q1, Q2, Q3} ht ht', Finset.prod_insert hnot,
    Finset.prod_pair h.ne23,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI,
    count_normalizedFactors_eq_multiplicity h.prime3 h.ne_bot3 hI]

end

/-- A + B θ' ≠ 0 as soon as its norm Nlin A B is nonzero. -/
theorem linear_ne_zero {A B : ℤ} (h : Nlin A B ≠ 0) : (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 := by
  intro h0
  apply h
  rw [← norm_linear, h0, Algebra.norm_zero]

theorem span_linear_ne_bot {A B : ℤ} (h : Nlin A B ≠ 0) :
    Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'} ≠ ⊥ :=
  span_singleton_ne_bot (linear_ne_zero h)

end Elkies28.BadKD
