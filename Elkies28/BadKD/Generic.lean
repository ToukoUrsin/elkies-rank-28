/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# Prime ideals over a rational prime in a cubic number field, by norm counting

Generic tools (any number field, cubic where stated) for the "explicit two-generator ideal" route:
* absNorm (span {p, π}) divides gcd (p^3, N π);
* shapes T / R / A: one ring identity plus norm counting gives the factorisation of span {p};
* TwoPrimes / ThreePrimes: packaged decompositions with completeness, multiplicities of integers,
  the norm-sum formula and the valuation lemma for linear elements.
No sorry, no axioms beyond the three standard ones.
-/

open NumberField UniqueFactorizationMonoid

set_option linter.unusedSectionVars false

namespace Elkies28.BadKD

variable {K : Type*} [Field K] [NumberField K]

/-! ### Elementary helpers -/

theorem eq_and_eq_of_dvd_of_mul_dvd {a b A B : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : a ∣ A)
    (hb : b ∣ B) (h : A * B ∣ a * b) : a = A ∧ b = B := by
  have ha' : a ≤ A := Nat.le_of_dvd hA ha
  have hb' : b ≤ B := Nat.le_of_dvd hB hb
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hA
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hB
  have hab : A * B ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha0 hb0) h
  constructor
  · by_contra hne
    have hlt : a < A := lt_of_le_of_ne ha' hne
    have h1 : a * b < A * b := mul_lt_mul_of_pos_right hlt hb0
    have h2 : A * b ≤ A * B := Nat.mul_le_mul_left A hb'
    exact absurd hab (not_le.mpr (lt_of_lt_of_le h1 h2))
  · by_contra hne
    have hlt : b < B := lt_of_le_of_ne hb' hne
    have h1 : a * b < a * B := mul_lt_mul_of_pos_left hlt ha0
    have h2 : a * B ≤ A * B := Nat.mul_le_mul_right B ha'
    exact absurd hab (not_le.mpr (lt_of_lt_of_le h1 h2))

theorem ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : I ≠ 0 := by
  rw [Ideal.zero_eq_bot]; exact h

theorem span_singleton_ne_bot {x : 𝓞 K} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact hx

theorem left_mem_span_pair (a b : 𝓞 K) : a ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem right_mem_span_pair (a b : 𝓞 K) : b ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem span_pair_mul_span_pair_le (c a b : 𝓞 K) :
    Ideal.span {c, a} * Ideal.span {c, b} ≤ Ideal.span {c, a * b} := by
  have hc := left_mem_span_pair c (a * b)
  have hab := right_mem_span_pair c (a * b)
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro x (rfl | rfl | rfl | rfl)
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_right _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact hab

theorem span_pair_le_span_of_dvd {c x : 𝓞 K} (h : c ∣ x) :
    Ideal.span {c, x} ≤ Ideal.span {c} := by
  rw [Ideal.span_le]
  rintro y (hy | hy)
  · rw [hy]; exact Ideal.mem_span_singleton_self _
  · rw [Set.mem_singleton_iff.mp hy]; exact Ideal.mem_span_singleton.mpr h

theorem eq_of_le_of_absNorm_dvd {I J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (h : I ≤ J)
    (hd : Ideal.absNorm I ∣ Ideal.absNorm J) : I = J := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr h
  have hJ0 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [map_mul] at hd
  have hL : Ideal.absNorm L = 1 := by
    have h' : Ideal.absNorm J * Ideal.absNorm L ∣ Ideal.absNorm J * 1 := by rwa [mul_one]
    exact Nat.dvd_one.mp ((mul_dvd_mul_iff_left hJ0).mp h')
  rw [Ideal.absNorm_eq_one_iff.mp hL, Ideal.mul_top]

theorem eq_of_isPrime_of_le {P Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hP : P.IsPrime)
    (h : Q ≤ P) : P = Q :=
  ((hQ.isMaximal hQ0).eq_of_le hP.ne_top h).symm

theorem le_of_pow_le {I P : Ideal (𝓞 K)} (hP : P.IsPrime) {n : ℕ} (h : I ^ n ≤ P) : I ≤ P :=
  fun _ hx => hP.mem_of_pow_mem n (h (Ideal.pow_mem_pow hx n))

theorem mem_pow_of_mul_mem {Q : Ideal (𝓞 K)} (hQ : Prime Q) {a b : 𝓞 K} {k : ℕ}
    (h : a * b ∈ Q ^ k) (hb : b ∉ Q) : a ∈ Q ^ k := by
  rw [← Ideal.dvd_span_singleton] at h ⊢
  rw [← Ideal.span_singleton_mul_span_singleton] at h
  exact hQ.pow_dvd_of_dvd_mul_right k (fun hd => hb (Ideal.dvd_span_singleton.mp hd)) h

/-- Bridge to the count convention used by ClassGroupTools. -/
theorem count_normalizedFactors_eq_multiplicity [DecidableEq (Ideal (𝓞 K))] {Q I : Ideal (𝓞 K)}
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    (normalizedFactors I).count Q = multiplicity Q I := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  have h := emultiplicity_eq_count_normalizedFactors hP.irreducible (ne_zero_of_ne_bot hI)
  rw [normalize_eq,
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot hI)).emultiplicity_eq_multiplicity] at h
  exact_mod_cast h.symm

theorem exists_eq_pow_mul {Q I : Ideal (𝓞 K)} (hQ : Prime Q) (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (J : Ideal (𝓞 K)), I = Q ^ a * J ∧ ¬ Q ∣ J ∧ multiplicity Q I = a := by
  obtain ⟨J, hJ, hJ'⟩ :=
    (FiniteMultiplicity.of_prime_left hQ (ne_zero_of_ne_bot hI)).exists_eq_pow_mul_and_not_dvd
  exact ⟨_, J, hJ, hJ', rfl⟩

theorem multiplicity_pow_mul_of_ne {Q Q' J : Ideal (𝓞 K)} (hQ' : Q'.IsPrime) (hQ'0 : Q' ≠ ⊥)
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hne : Q' ≠ Q) (a : ℕ) (hJ : J ≠ ⊥) :
    multiplicity Q' (Q ^ a * J) = multiplicity Q' J := by
  have hP' : Prime Q' := Ideal.prime_of_isPrime hQ'0 hQ'
  have hnd : ¬ Q' ∣ Q ^ a := fun h =>
    hne ((hQ.isMaximal hQ0).eq_of_le hQ'.ne_top (Ideal.dvd_iff_le.mp (hP'.dvd_of_dvd_pow h))).symm
  have hne0 : Q ^ a * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (ne_zero_of_ne_bot hQ0)) (ne_zero_of_ne_bot hJ)
  rw [multiplicity_mul hP' (FiniteMultiplicity.of_prime_left hP' hne0),
    multiplicity_eq_zero_of_not_dvd hnd, zero_add]

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### p-parts of integers -/

theorem le_exp_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m) (hm : ¬ p ∣ m)
    (h1 : (p : ℤ) ^ n ∣ N) : n ≤ s := by
  have h1' : p ^ n ∣ N.natAbs := Int.natCast_dvd.mp (by exact_mod_cast h1)
  rw [hN] at h1'
  have hcop : Nat.Coprime (p ^ n) m :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (hcop.dvd_of_dvd_mul_right h1')

theorem exp_le_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ N) : s ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  apply h2
  have h : p ^ (n + 1) ∣ N.natAbs := by
    rw [hN]; exact Dvd.dvd.mul_right (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) m
  exact_mod_cast Int.natCast_dvd.mpr h

theorem not_dvd_of_mul_eq {q D N M : ℤ} {m f : ℕ} (h : D * N = M) (hD : q ^ m ∣ D)
    (hM : ¬ q ^ (m + f) ∣ M) : ¬ q ^ f ∣ N := by
  intro hN
  apply hM
  rw [← h, pow_add]
  exact mul_dvd_mul hD hN

/-! ### Ideals of prime-power norm -/

theorem ne_bot_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hQ : Ideal.absNorm Q = p ^ f) :
    Q ≠ ⊥ := by
  rintro rfl
  rw [Ideal.absNorm_bot] at hQ
  exact (pow_ne_zero f hp.out.ne_zero) hQ.symm

theorem ne_top_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hf : f ≠ 0)
    (hQ : Ideal.absNorm Q = p ^ f) : Q ≠ ⊤ := by
  rintro rfl
  rw [Ideal.absNorm_top] at hQ
  have h1 : 1 < p ^ f := Nat.one_lt_pow hf hp.out.one_lt
  omega

theorem ne_bot_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊥ :=
  ne_bot_of_absNorm_eq_pow (f := 1) (by rw [hQ, pow_one])

theorem ne_top_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊤ :=
  ne_top_of_absNorm_eq_pow (f := 1) one_ne_zero (by rw [hQ, pow_one])

theorem isPrime_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q.IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [hQ]; exact hp.out.prime.irreducible)

theorem natCast_mem_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : (p : 𝓞 K) ∈ Q := by
  have h := Ideal.absNorm_mem Q
  rwa [hQ] at h

theorem natCast_mem_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hQ : Q.IsPrime)
    (hN : Ideal.absNorm Q = p ^ f) : (p : 𝓞 K) ∈ Q := by
  have h := Ideal.absNorm_mem Q
  rw [hN, Nat.cast_pow] at h
  exact hQ.mem_of_pow_mem f h

theorem intCast_mem_iff {Q : Ideal (𝓞 K)} (hpQ : (p : 𝓞 K) ∈ Q) (hQ : Q ≠ ⊤) (n : ℤ) :
    (n : 𝓞 K) ∈ Q ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hnd
    have hcop : IsCoprime (p : ℤ) n :=
      (Nat.prime_iff_prime_int.mp hp.out).irreducible.coprime_iff_not_dvd.mpr hnd
    obtain ⟨a, b, hab⟩ := hcop
    apply hQ
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * p + b * n : ℤ) : 𝓞 K) = 1 := by rw [hab, Int.cast_one]
    rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hn)
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast]
    exact Q.mul_mem_right _ hpQ

theorem exists_int_sub_mem {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) (x : 𝓞 K) :
    ∃ n : ℤ, x - (n : 𝓞 K) ∈ Q := by
  have hcard : Nat.card (𝓞 K ⧸ Q) = p := by rw [← Ideal.absNorm_eq_natCard]; exact hQ
  have h1 : (Ideal.Quotient.mk Q) 1 ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one]
    exact ne_top_of_absNorm hQ
  have hmem : (Ideal.Quotient.mk Q) x ∈ AddSubgroup.zmultiples ((Ideal.Quotient.mk Q) 1) :=
    mem_zmultiples_of_prime_card hcard h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  refine ⟨n, ?_⟩
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hn]
  simp

/-- If p divides the norm of a nonzero ideal J, some maximal ideal above J contains p. -/
theorem exists_maximal_of_dvd_absNorm {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (h : p ∣ Ideal.absNorm J) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ J ≤ P ∧ (p : 𝓞 K) ∈ P := by
  by_contra hcon
  have htop : J ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hcon ⟨P, hP, le_sup_left.trans hle,
      hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
  have hfin : Finite (𝓞 K ⧸ J) :=
    (Ideal.absNorm_ne_zero_iff J).mp (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_eq_natCard] at h
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p h
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpy : (p : 𝓞 K) * y ∈ J := by
    have h0 := addOrderOf_nsmul_eq_zero ((Ideal.Quotient.mk J) y)
    rw [hx] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul]
    exact h0
  have hy : y ∉ J := by
    intro hy
    have h0 : (Ideal.Quotient.mk J) y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [h0, addOrderOf_zero] at hx
    exact hp.out.ne_one hx.symm
  have h1 : (1 : 𝓞 K) ∈ J ⊔ Ideal.span {(p : 𝓞 K)} := by rw [htop]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  apply hy
  have e : y = a * y + c * ((p : 𝓞 K) * y) := by linear_combination (-y) * hab
  rw [e]
  exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_left _ hpy)

/-! ### Norm counting -/

theorem absNorm_span_pair_dvd (h3 : Module.finrank ℚ K = 3) {π : 𝓞 K} (f : ℕ)
    (hN : ¬ (p : ℤ) ^ (f + 1) ∣ Algebra.norm ℤ π) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) ∣ p ^ f := by
  have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) ∣ p ^ 3 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (left_mem_span_pair (p : 𝓞 K) π)))
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3] at h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp h1
  rw [hk]
  apply pow_dvd_pow
  by_contra hlt
  rw [not_le] at hlt
  apply hN
  have h2 : (Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) : ℤ) ∣ Algebra.norm ℤ π :=
    Ideal.absNorm_dvd_norm_of_mem (right_mem_span_pair _ _)
  rw [hk] at h2
  push_cast at h2
  exact (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hlt)).trans h2

theorem eq_of_mul_le_span (h3 : Module.finrank ℚ K = 3) {I1 I2 : Ideal (𝓞 K)} {a b : ℕ}
    (hab : a + b = 3) (h1 : Ideal.absNorm I1 ∣ p ^ a) (h2 : Ideal.absNorm I2 ∣ p ^ b)
    (hle : I1 * I2 ≤ Ideal.span {(p : 𝓞 K)}) :
    Ideal.absNorm I1 = p ^ a ∧ Ideal.absNorm I2 = p ^ b ∧
      Ideal.span {(p : 𝓞 K)} = I1 * I2 := by
  have hpos : 0 < p := hp.out.pos
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ a * p ^ b := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3, ← pow_add, hab]
  have hd : p ^ a * p ^ b ∣ Ideal.absNorm I1 * Ideal.absNorm I2 := by
    rw [← hN, ← map_mul]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨e1, e2⟩ := eq_and_eq_of_dvd_of_mul_dvd (pow_pos hpos a) (pow_pos hpos b) h1 h2 hd
  have hbot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ :=
    span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hdvd : Ideal.absNorm (I1 * I2) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Eq.dvd (by rw [map_mul, e1, e2, hN])
  exact ⟨e1, e2, (eq_of_le_of_absNorm_dvd hbot hle hdvd).symm⟩

/-- Shape T: three primes of degree one. -/
theorem shapeT (h3 : Module.finrank ℚ K = 3) {π1 π2 π3 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (h3' : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π3) (hid : π1 * π2 * π3 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π3}) = p ∧
    Ideal.span {(p : 𝓞 K)} =
      Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3} := by
  have d1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h1
  have d2 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h2
  have d3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π3}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h3'
  rw [pow_one] at d2 d3
  have d23 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3}) ∣ p ^ 2 := by
    rw [map_mul, pow_two]; exact mul_dvd_mul d2 d3
  have hle : Ideal.span {(p : 𝓞 K), π1} *
      (Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3}) ≤ Ideal.span {(p : 𝓞 K)} :=
    ((Ideal.mul_mono le_rfl (span_pair_mul_span_pair_le _ π2 π3)).trans
      (span_pair_mul_span_pair_le _ π1 (π2 * π3))).trans
      (span_pair_le_span_of_dvd ⟨w, by rw [← hid]; ring⟩)
  obtain ⟨e1, e23, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl d1 d23 hle
  rw [pow_one] at e1
  rw [map_mul] at e23
  obtain ⟨e2, e3⟩ := eq_and_eq_of_dvd_of_mul_dvd hp.out.pos hp.out.pos d2 d3
    (Eq.dvd (by rw [e23, pow_two]))
  exact ⟨e1, e2, e3, by rw [mul_assoc]; exact hs⟩

/-- Shape R: a degree one prime times the square of a degree one prime. -/
theorem shapeR (h3 : Module.finrank ℚ K = 3) {π1 π2 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 ^ 2 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ∧
    Ideal.span {(p : 𝓞 K)} = Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} ^ 2 := by
  obtain ⟨e1, e2, -, hs⟩ := shapeT h3 h1 h2 h2 (w := w) (by rw [← hid]; ring)
  exact ⟨e1, e2, by rw [pow_two, ← mul_assoc]; exact hs⟩

/-- Shape A: a degree one prime times a degree two prime. -/
theorem shapeA (h3 : Module.finrank ℚ K = 3) {π1 π2 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ^ 2 ∧
    Ideal.span {(p : 𝓞 K)} = Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} := by
  have d1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h1
  have d2 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) ∣ p ^ 2 := absNorm_span_pair_dvd h3 2 h2
  have hle : Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} ≤ Ideal.span {(p : 𝓞 K)} :=
    (span_pair_mul_span_pair_le _ π1 π2).trans (span_pair_le_span_of_dvd ⟨w, hid⟩)
  obtain ⟨e1, e2, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl d1 d2 hle
  rw [pow_one] at e1
  exact ⟨e1, e2, hs⟩

/-- An ideal of norm p^2 is prime as soon as some x satisfies a quadratic congruence modulo it
that has no root modulo p. -/
theorem isPrime_of_absNorm_sq {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p ^ 2)
    (x : 𝓞 K) (s t : ℤ) (hx : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) ∈ Q)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) : Q.IsPrime := by
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm_eq_pow two_ne_zero hQ
  have hQbot : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hQ
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal Q hQtop
  have hMd : Ideal.absNorm M ∣ p ^ 2 := by
    rw [← hQ]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp hMd
  have hk2 : k = 2 := by
    by_contra hne
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero] at hk'
      exact hM.ne_top (Ideal.absNorm_eq_one_iff.mp hk')
    · rw [pow_one] at hk'
      obtain ⟨n, hn⟩ := exists_int_sub_mem hk' x
      have hmem : ((n ^ 2 + s * n + t : ℤ) : 𝓞 K) ∈ M := by
        have e : ((n ^ 2 + s * n + t : ℤ) : 𝓞 K) =
            (x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K)) - (x - (n : 𝓞 K)) * (x + (n : 𝓞 K) + (s : 𝓞 K)) := by
          push_cast; ring
        rw [e]
        exact M.sub_mem (hle hx) (M.mul_mem_right _ hn)
      have hdvd := (intCast_mem_iff (natCast_mem_of_absNorm hk') hM.ne_top _).mp hmem
      have h0 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hdvd
      push_cast at h0
      exact hirr (n : ZMod p) h0
  subst hk2
  have hMbot : M ≠ ⊥ := fun h0 => hQbot (le_bot_iff.mp (h0 ▸ hle))
  have hQM : Q = M := eq_of_le_of_absNorm_dvd hMbot hle (Eq.dvd (by rw [hQ, hk']))
  rw [hQM]
  exact hM.isPrime

/-! ### Multiplicities -/

theorem multiplicity_span_natCast {Q J : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) {e : ℕ}
    (hspan : Ideal.span {(p : 𝓞 K)} = Q ^ e * J) (hJ : ¬ J ≤ Q) :
    multiplicity Q (Ideal.span {(p : 𝓞 K)}) = e := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  rw [hspan]
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) (fun h => hJ ?_)
  rw [pow_succ] at h
  exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left (pow_ne_zero e hP.ne_zero)).mp h)

theorem multiplicity_intCast {Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hpQ : (p : 𝓞 K) ∈ Q) {e : ℕ} (he : multiplicity Q (Ideal.span {(p : 𝓞 K)}) = e) {n : ℤ}
    {v : ℕ} (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q (Ideal.span {(n : 𝓞 K)}) = e * v := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  obtain ⟨m, rfl⟩ := h1
  have hm : ¬ (p : ℤ) ∣ m := fun ⟨c, hc⟩ => h2 ⟨c, by rw [hc]; ring⟩
  have hmQ : ¬ Q ∣ Ideal.span {(m : 𝓞 K)} := fun h =>
    hm ((intCast_mem_iff hpQ hQ.ne_top m).mp (Ideal.dvd_span_singleton.mp h))
  have hm0 : (m : 𝓞 K) ≠ 0 := by
    intro h0
    have hm' : m = 0 := by exact_mod_cast h0
    exact hm (hm' ▸ dvd_zero _)
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have e0 : (((p : ℤ) ^ v * m : ℤ) : 𝓞 K) = (p : 𝓞 K) ^ v * (m : 𝓞 K) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hne : Ideal.span {(p : 𝓞 K)} ^ v * Ideal.span {(m : 𝓞 K)} ≠ 0 :=
    mul_ne_zero (pow_ne_zero v (ne_zero_of_ne_bot (span_singleton_ne_bot hp0)))
      (ne_zero_of_ne_bot (span_singleton_ne_bot hm0))
  rw [e0, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    multiplicity_mul hP (FiniteMultiplicity.of_prime_left hP hne), multiplicity_pow hP, he,
    multiplicity_eq_zero_of_not_dvd hmQ, add_zero, Nat.mul_comm v e]

/-- Integers in powers of an unramified degree one prime. -/
theorem intCast_mem_pow_iff {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 K) ∉ Q ^ 2) (j : ℕ) (n : ℤ) :
    (n : 𝓞 K) ∈ Q ^ j ↔ (p : ℤ) ^ j ∣ n := by
  have hQp : Prime Q := Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have hpQ : (p : 𝓞 K) ∈ Q := natCast_mem_of_absNorm hQ
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm hQ
  constructor
  · induction j generalizing n with
    | zero => intro _; simp
    | succ j ih =>
      intro hn
      have hnQ : (n : 𝓞 K) ∈ Q := Ideal.pow_le_self (Nat.succ_ne_zero j) hn
      obtain ⟨m, rfl⟩ := (intCast_mem_iff hpQ hQtop n).mp hnQ
      have hm : (m : 𝓞 K) ∈ Q ^ j := by
        rw [Int.cast_mul, Int.cast_natCast] at hn
        obtain ⟨J, hJ⟩ : Q ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_span_singleton.mpr hpQ
        have hJQ : ¬ Q ∣ J := by
          rintro ⟨L, rfl⟩
          apply hp2
          rw [← Ideal.dvd_span_singleton, hJ, pow_two, ← mul_assoc]
          exact Dvd.intro _ rfl
        rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hJ,
          pow_succ', mul_assoc] at hn
        have h' := (mul_dvd_mul_iff_left hQp.ne_zero).mp hn
        exact Ideal.dvd_span_singleton.mp (hQp.pow_dvd_of_dvd_mul_left j hJQ h')
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih m hm)
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact (Q ^ j).mul_mem_right _ (Ideal.pow_mem_pow hpQ j)

/-- Valuation lemma for linear elements at an unramified degree one prime:
if t - R ∈ Q^k and p^j exactly divides A + B R with j < k, then Q^j exactly divides A + B t. -/
theorem multiplicity_linear {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 K) ∉ Q ^ 2) {t : 𝓞 K} {R : ℤ} {k : ℕ} (ht : t - (R : 𝓞 K) ∈ Q ^ k)
    (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2 : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity Q (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * t}) = j := by
  have e : (A : 𝓞 K) + (B : 𝓞 K) * t = ((A + B * R : ℤ) : 𝓞 K) + (B : 𝓞 K) * (t - (R : 𝓞 K)) := by
    push_cast; ring
  have ht1 : t - (R : 𝓞 K) ∈ Q ^ (j + 1) := Ideal.pow_le_pow_right (Nat.succ_le_of_lt hj) ht
  have ht0 : t - (R : 𝓞 K) ∈ Q ^ j := Ideal.pow_le_pow_right (Nat.le_succ j) ht1
  have hmem : (A : 𝓞 K) + (B : 𝓞 K) * t ∈ Q ^ j := by
    rw [e]
    exact (Q ^ j).add_mem ((intCast_mem_pow_iff hQ hp2 j _).mpr h1) ((Q ^ j).mul_mem_left _ ht0)
  have hnot : (A : 𝓞 K) + (B : 𝓞 K) * t ∉ Q ^ (j + 1) := by
    intro hm
    apply h2
    rw [← intCast_mem_pow_iff hQ hp2 (j + 1)]
    have e' : ((A + B * R : ℤ) : 𝓞 K) =
        ((A : 𝓞 K) + (B : 𝓞 K) * t) - (B : 𝓞 K) * (t - (R : 𝓞 K)) := by
      push_cast; ring
    rw [e']
    exact (Q ^ (j + 1)).sub_mem hm ((Q ^ (j + 1)).mul_mem_left _ ht1)
  exact multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hmem)
    (fun h => hnot (Ideal.dvd_span_singleton.mp h))

/-- Two ideals are different if they contain elements differing by an integer prime to p. -/
theorem ne_of_sub_eq_intCast {Q Q' : Ideal (𝓞 K)} (hpQ : (p : 𝓞 K) ∈ Q) (hQ : Q ≠ ⊤)
    {x y : 𝓞 K} (hx : x ∈ Q) (hy : y ∈ Q') {c : ℤ} (h : x - y = (c : 𝓞 K))
    (hc : ¬ (p : ℤ) ∣ c) : Q ≠ Q' := by
  rintro rfl
  apply hc
  rw [← intCast_mem_iff hpQ hQ, ← h]
  exact Q.sub_mem hx hy

/-! ### The norm-sum formula -/

theorem peel {Q I : Ideal (𝓞 K)} {f : ℕ} (hQ : Q.IsPrime) (hN : Ideal.absNorm Q = p ^ f)
    (hI : I ≠ ⊥) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ ¬ J ≤ Q ∧ J ∣ I ∧
      Ideal.absNorm I = p ^ (f * multiplicity Q I) * Ideal.absNorm J ∧
      ∀ Q' : Ideal (𝓞 K), Q'.IsPrime → Q' ≠ ⊥ → Q' ≠ Q →
        multiplicity Q' J = multiplicity Q' I := by
  have hQ0 : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  obtain ⟨a, J, rfl, hJ', ha⟩ := exists_eq_pow_mul hP hI
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hI (Ideal.mul_bot _)
  refine ⟨J, hJ0, fun h => hJ' (Ideal.dvd_iff_le.mpr h), Dvd.intro_left _ rfl, ?_, ?_⟩
  · rw [ha, map_mul, map_pow, hN, ← pow_mul]
  · intro Q' hQ' hQ'0 hne
    exact (multiplicity_pow_mul_of_ne hQ' hQ'0 hQ hQ0 hne a hJ0).symm

theorem absNorm_eq_two {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 : ℕ} (hQ1 : Q1.IsPrime) (hQ2 : Q2.IsPrime)
    (hN1 : Ideal.absNorm Q1 = p ^ f1) (hN2 : Ideal.absNorm Q2 = p ^ f2) (hne : Q1 ≠ Q2)
    (hall : ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧
      Ideal.absNorm I = p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  obtain ⟨J1, hJ1, hJ1Q, hJ1I, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, hJ2, hJ2Q, hJ2I, hn2, hm2⟩ := peel hQ2 hN2 hJ1
  refine ⟨Ideal.absNorm J2, ?_, ?_⟩
  · intro hdvd
    obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hJ2 hdvd
    have h21 : J1 ≤ J2 := Ideal.dvd_iff_le.mp hJ2I
    rcases hall P hP.isPrime hpP with h | h
    · exact hJ1Q (h ▸ (h21.trans hle))
    · exact hJ2Q (h ▸ hle)
  · rw [hn1, hn2, hm1 Q2 hQ2 hb2 (Ne.symm hne)]
    ring

theorem absNorm_eq_three {Q1 Q2 Q3 : Ideal (𝓞 K)} {f1 f2 f3 : ℕ} (hQ1 : Q1.IsPrime)
    (hQ2 : Q2.IsPrime) (hQ3 : Q3.IsPrime) (hN1 : Ideal.absNorm Q1 = p ^ f1)
    (hN2 : Ideal.absNorm Q2 = p ^ f2) (hN3 : Ideal.absNorm Q3 = p ^ f3) (h12 : Q1 ≠ Q2)
    (h13 : Q1 ≠ Q3) (h23 : Q2 ≠ Q3)
    (hall : ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2 ∨ P = Q3)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Ideal.absNorm I =
      p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I + f3 * multiplicity Q3 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  have hb3 : Q3 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN3
  obtain ⟨J1, hJ1, hJ1Q, hJ1I, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, hJ2, hJ2Q, hJ2I, hn2, hm2⟩ := peel hQ2 hN2 hJ1
  obtain ⟨J3, hJ3, hJ3Q, hJ3I, hn3, hm3⟩ := peel hQ3 hN3 hJ2
  refine ⟨Ideal.absNorm J3, ?_, ?_⟩
  · intro hdvd
    obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hJ3 hdvd
    have h32 : J2 ≤ J3 := Ideal.dvd_iff_le.mp hJ3I
    have h21 : J1 ≤ J2 := Ideal.dvd_iff_le.mp hJ2I
    rcases hall P hP.isPrime hpP with h | h | h
    · exact hJ1Q (h ▸ (h21.trans (h32.trans hle)))
    · exact hJ2Q (h ▸ (h32.trans hle))
    · exact hJ3Q (h ▸ hle)
  · rw [hn1, hn2, hn3, hm2 Q3 hQ3 hb3 (Ne.symm h23), hm1 Q3 hQ3 hb3 (Ne.symm h13),
      hm1 Q2 hQ2 hb2 (Ne.symm h12)]
    ring

/-! ### Packaged decompositions -/

/-- span {p} = Q1^e1 * Q2^e2 with Q1 ≠ Q2 prime of norms p^f1, p^f2. -/
structure TwoPrimes (p : ℕ) (Q1 Q2 : Ideal (𝓞 K)) (f1 f2 e1 e2 : ℕ) : Prop where
  prime1 : Q1.IsPrime
  prime2 : Q2.IsPrime
  norm1 : Ideal.absNorm Q1 = p ^ f1
  norm2 : Ideal.absNorm Q2 = p ^ f2
  ne : Q1 ≠ Q2
  span_eq : Ideal.span {(p : 𝓞 K)} = Q1 ^ e1 * Q2 ^ e2

namespace TwoPrimes

variable {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 e1 e2 : ℕ}

theorem ne_bot1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q1 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm1

theorem ne_bot2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm2

theorem natCast_mem1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 K) ∈ Q1 :=
  natCast_mem_of_absNorm_eq_pow h.prime1 h.norm1

theorem natCast_mem2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 K) ∈ Q2 :=
  natCast_mem_of_absNorm_eq_pow h.prime2 h.norm2

/-- Completeness: every prime ideal containing p is Q1 or Q2. -/
theorem eq_of_mem (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 := by
  have hle : Q1 ^ e1 * Q2 ^ e2 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP (le_of_pow_le hP h'))
  · exact Or.inr (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP (le_of_pow_le hP h'))

theorem multiplicity_p1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) :
    multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) = e1 :=
  multiplicity_span_natCast h.prime1 h.ne_bot1 h.span_eq (fun hle =>
    h.ne (eq_of_isPrime_of_le h.prime2 h.ne_bot2 h.prime1 (le_of_pow_le h.prime1 hle)))

theorem multiplicity_p2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) :
    multiplicity Q2 (Ideal.span {(p : 𝓞 K)}) = e2 :=
  multiplicity_span_natCast h.prime2 h.ne_bot2 (h.span_eq.trans (mul_comm _ _)) (fun hle =>
    h.ne (eq_of_isPrime_of_le h.prime1 h.ne_bot1 h.prime2 (le_of_pow_le h.prime2 hle)).symm)

/-- Multiplicity of a rational integer at Q1. -/
theorem multiplicity_intCast1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = e1 * v :=
  multiplicity_intCast h.prime1 h.ne_bot1 h.natCast_mem1 h.multiplicity_p1 h1 h2

/-- Multiplicity of a rational integer at Q2. -/
theorem multiplicity_intCast2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = e2 * v :=
  multiplicity_intCast h.prime2 h.ne_bot2 h.natCast_mem2 h.multiplicity_p2 h1 h2

theorem natCast_notMem_sq1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) (he : e1 = 1) :
    (p : 𝓞 K) ∉ Q1 ^ 2 := by
  intro hmem
  have h1 := h.multiplicity_p1
  have hP : Prime Q1 := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have hle : 2 ≤ multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) :=
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot
      (span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)))).le_multiplicity_of_pow_dvd
      (Ideal.dvd_span_singleton.mpr hmem)
  omega

/-- Norm-sum formula: f1 * mult Q1 + f2 * mult Q2 is the p-adic valuation of the norm. -/
theorem sum (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {x : 𝓞 K} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    f1 * multiplicity Q1 (Ideal.span {x}) + f2 * multiplicity Q2 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_two h.prime1 h.prime2 h.norm1 h.norm2 h.ne
    (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  exact le_antisymm (exp_le_of_natAbs hI h2) (le_exp_of_natAbs hI hm h1)

end TwoPrimes

/-- span {p} = Q1 * Q2 * Q3 with three different primes of norm p. -/
structure ThreePrimes (p : ℕ) (Q1 Q2 Q3 : Ideal (𝓞 K)) : Prop where
  norm1 : Ideal.absNorm Q1 = p
  norm2 : Ideal.absNorm Q2 = p
  norm3 : Ideal.absNorm Q3 = p
  ne12 : Q1 ≠ Q2
  ne13 : Q1 ≠ Q3
  ne23 : Q2 ≠ Q3
  span_eq : Ideal.span {(p : 𝓞 K)} = Q1 * Q2 * Q3

namespace ThreePrimes

variable {Q1 Q2 Q3 : Ideal (𝓞 K)}

theorem rot (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q2 Q3 Q1 :=
  ⟨h.norm2, h.norm3, h.norm1, h.ne23, h.ne12.symm, h.ne13.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q1 (Q2 * Q3)]⟩

theorem swap23 (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q1 Q3 Q2 :=
  ⟨h.norm1, h.norm3, h.norm2, h.ne13, h.ne12, h.ne23.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q2 Q3, ← mul_assoc]⟩

theorem prime1 (h : ThreePrimes p Q1 Q2 Q3) : Q1.IsPrime := isPrime_of_absNorm h.norm1
theorem prime2 (h : ThreePrimes p Q1 Q2 Q3) : Q2.IsPrime := isPrime_of_absNorm h.norm2
theorem prime3 (h : ThreePrimes p Q1 Q2 Q3) : Q3.IsPrime := isPrime_of_absNorm h.norm3
theorem ne_bot1 (h : ThreePrimes p Q1 Q2 Q3) : Q1 ≠ ⊥ := ne_bot_of_absNorm h.norm1
theorem ne_bot2 (h : ThreePrimes p Q1 Q2 Q3) : Q2 ≠ ⊥ := ne_bot_of_absNorm h.norm2
theorem ne_bot3 (h : ThreePrimes p Q1 Q2 Q3) : Q3 ≠ ⊥ := ne_bot_of_absNorm h.norm3

/-- Completeness: every prime ideal containing p is Q1, Q2 or Q3. -/
theorem eq_of_mem (h : ThreePrimes p Q1 Q2 Q3) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 ∨ P = Q3 := by
  have hle : Q1 * Q2 * Q3 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · rcases hP.mul_le.mp h' with h'' | h''
    · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP h'')
    · exact Or.inr (Or.inl (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP h''))
  · exact Or.inr (Or.inr (eq_of_isPrime_of_le h.prime3 h.ne_bot3 hP h'))

theorem multiplicity_p1 (h : ThreePrimes p Q1 Q2 Q3) :
    multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) = 1 := by
  refine multiplicity_span_natCast (J := Q2 * Q3) h.prime1 h.ne_bot1
    (by rw [h.span_eq, pow_one, mul_assoc]) (fun hle => ?_)
  rcases h.prime1.mul_le.mp hle with h' | h'
  · exact h.ne12 (eq_of_isPrime_of_le h.prime2 h.ne_bot2 h.prime1 h')
  · exact h.ne13 (eq_of_isPrime_of_le h.prime3 h.ne_bot3 h.prime1 h')

theorem natCast_notMem_sq1 (h : ThreePrimes p Q1 Q2 Q3) : (p : 𝓞 K) ∉ Q1 ^ 2 := by
  intro hmem
  have h1 := h.multiplicity_p1
  have hP : Prime Q1 := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have hle : 2 ≤ multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) :=
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot
      (span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)))).le_multiplicity_of_pow_dvd
      (Ideal.dvd_span_singleton.mpr hmem)
  omega

/-- Multiplicity of a rational integer at Q1 (use rot / swap23 for the others). -/
theorem multiplicity_intCast1 (h : ThreePrimes p Q1 Q2 Q3) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h' := multiplicity_intCast h.prime1 h.ne_bot1 (natCast_mem_of_absNorm h.norm1)
    h.multiplicity_p1 h1 h2
  rwa [one_mul] at h'

/-- Norm-sum formula for three primes of degree one. -/
theorem sum (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 K} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    multiplicity Q1 (Ideal.span {x}) + multiplicity Q2 (Ideal.span {x}) +
      multiplicity Q3 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have ha := exp_le_of_natAbs hI h2
  have hb := le_exp_of_natAbs hI hm h1
  omega

/-- If p^n divides the norm of x and x is in at most the c2-th, c3-th powers of Q2, Q3,
then x is in the (n - c2 - c3)-th power of Q1. -/
theorem mem_pow1 (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 K} (hx : x ≠ 0) {n c2 c3 k : ℕ}
    (hn : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : x ∉ Q2 ^ (c2 + 1)) (h3 : x ∉ Q3 ^ (c3 + 1))
    (hk : k + c2 + c3 ≤ n) : x ∈ Q1 ^ k := by
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have hle := le_exp_of_natAbs hI hm hn
  have hm2 : multiplicity Q2 (Ideal.span {x}) ≤ c2 := by
    by_contra hlt
    rw [not_le] at hlt
    exact h2 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  have hm3 : multiplicity Q3 (Ideal.span {x}) ≤ c3 := by
    by_contra hlt
    rw [not_le] at hlt
    exact h3 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  have hk1 : k ≤ multiplicity Q1 (Ideal.span {x}) := by omega
  exact Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity hk1)

end ThreePrimes

end Prime

end Elkies28.BadKD
