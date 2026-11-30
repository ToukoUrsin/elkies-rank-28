/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Elkies' rank-28 curve.

Prime ideals of the ring of integers of a number field F over a rational prime p at which Z[α] is
maximal (hypothesis: p does not divide NumberField.RingOfIntegers.exponent α):
* primeAbove α p r = (p, α - r), the prime of residue degree one attached to a root r of the
  minimal polynomial of α modulo p;
* classification of the primes over p (cubic case), class group corollary;
* multiplicities of these primes in the principal ideals (A + B α);
* the "local class" interface localClass p I (product of the classes of the prime factors of I
  lying over p), with ∏_p localClass p I = idealClass I.
At the end: the instantiation for Elkies' cubic field K and θ'.
-/
import Mathlib
import Elkies28.ClassGroupTools
import Elkies28.Field

open UniqueFactorizationMonoid
open scoped NumberField Polynomial nonZeroDivisors

namespace Elkies28

/-! ### A partition lemma for products over multisets -/

/-- If every element of the multiset is related (by R) to exactly one index of the finset s, then
the product over the multiset splits as a product over s of the products over the R-fibres. -/
theorem prod_filter_map_prod_eq {β ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι)
    (R : ι → β → Prop) [∀ i, DecidablePred (R i)] (f : β → M) (T : Multiset β)
    (h : ∀ a ∈ T, ∃ i ∈ s, R i a ∧ ∀ j ∈ s, R j a → j = i) :
    ∏ i ∈ s, ((T.filter (R i)).map f).prod = (T.map f).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    obtain ⟨i0, hi0, hRi0, huniq⟩ := h a (Multiset.mem_cons_self a T)
    have ih' := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hstep : ∀ i ∈ s, (((a ::ₘ T).filter (R i)).map f).prod =
        (if i = i0 then f a else 1) * ((T.filter (R i)).map f).prod := by
      intro i hi
      by_cases hR : R i a
      · rw [Multiset.filter_cons_of_pos T hR, Multiset.map_cons, Multiset.prod_cons,
          if_pos (huniq i hi hR)]
      · have hne : i ≠ i0 := fun e => hR (by rw [e]; exact hRi0)
        rw [Multiset.filter_cons_of_neg T hR, if_neg hne, one_mul]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ih', Finset.prod_ite_eq' s i0,
      if_pos hi0, Multiset.map_cons, Multiset.prod_cons]

section Generic

variable {F : Type*} [Field F] [NumberField F]

/-! ### Integers in a proper ideal containing p -/

theorem intCast_mem_iff_of_natCast_mem {R : Type*} [CommRing R] {p : ℕ} [hpp : Fact p.Prime]
    {P : Ideal R} (hP : P ≠ ⊤) (hpP : (p : R) ∈ P) (m : ℤ) : (m : R) ∈ P ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra h
    obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr h
    apply hP
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * (p : ℤ) + b * m : ℤ) : R) ∈ P := by
      push_cast
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hm)
    rw [hab] at h1
    simpa using h1
  · rintro ⟨k, rfl⟩
    push_cast
    exact P.mul_mem_right _ hpP

theorem ne_bot_of_natCast_mem {p : ℕ} (hp0 : p ≠ 0) {P : Ideal (𝓞 F)} (hP : (p : 𝓞 F) ∈ P) :
    P ≠ ⊥ := by
  rintro rfl
  exact hp0 (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp hP))

theorem liesOver_of_natCast_mem {p : ℕ} [hpp : Fact p.Prime] (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hP : (p : 𝓞 F) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  constructor
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hprime : (Ideal.under ℤ P).IsPrime := inferInstance
  refine hmax.eq_of_le hprime.ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have h1 : algebraMap ℤ (𝓞 F) (p : ℤ) ∈ P := by simpa using hP
  exact h1

theorem natCast_mem_of_under_eq {p : ℕ} {Q : Ideal (𝓞 F)}
    (h : Ideal.under ℤ Q = Ideal.span {(p : ℤ)}) : (p : 𝓞 F) ∈ Q := by
  have h1 : (p : ℤ) ∈ Ideal.under ℤ Q := by rw [h]; exact Ideal.mem_span_singleton_self _
  have h2 : algebraMap ℤ (𝓞 F) (p : ℤ) ∈ Q := h1
  simpa using h2

/-- Every nonzero prime ideal contains a rational prime, which divides its norm. -/
theorem exists_prime_natCast_mem (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ P ∧ p ∣ Ideal.absNorm P := by
  have : NeZero P := ⟨hP⟩
  exact ⟨_, Nat.absNorm_under_prime P, Int.absNorm_under_mem P, Int.absNorm_under_dvd_absNorm P⟩

theorem dvd_absNorm_of_natCast_mem {q : ℕ} (hq : q.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP0 : P ≠ ⊥) (h : (q : 𝓞 F) ∈ P) : q ∣ Ideal.absNorm P := by
  have : NeZero P := ⟨hP0⟩
  have h1 : ((q : ℤ) : 𝓞 F) ∈ P := by simpa using h
  rw [Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at h1
  have h2 : Ideal.absNorm (Ideal.under ℤ P) = q :=
    (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime P) hq).mp h1
  rw [← h2]
  exact Int.absNorm_under_dvd_absNorm P

theorem absNorm_span_natCast_of_finrank {n : ℕ} (hn : Module.finrank ℚ F = n) (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 F)}) = m ^ n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hn]

/-! ### The ideals (p, α - r) -/

/-- The ideal (p, α - r) of the ring of integers. -/
def primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), α - (r : 𝓞 F)}

theorem natCast_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : (p : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem sub_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : α - (r : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem primeAbove_ne_bot (α : 𝓞 F) {p : ℕ} (hp0 : p ≠ 0) (r : ℤ) : primeAbove α p r ≠ ⊥ :=
  ne_bot_of_natCast_mem hp0 (natCast_mem_primeAbove α p r)

theorem primeAbove_le_iff {α : 𝓞 F} {p : ℕ} {r : ℤ} {I : Ideal (𝓞 F)} :
    primeAbove α p r ≤ I ↔ (p : 𝓞 F) ∈ I ∧ α - (r : 𝓞 F) ∈ I := by
  constructor
  · intro h
    exact ⟨h (natCast_mem_primeAbove α p r), h (sub_mem_primeAbove α p r)⟩
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    intro x hx
    rcases hx with rfl | hx
    · exact h1
    · rw [Set.mem_singleton_iff.mp hx]
      exact h2

theorem primeAbove_le_of_dvd (α : 𝓞 F) {p : ℕ} {r r' : ℤ} (h : (p : ℤ) ∣ r - r') :
    primeAbove α p r ≤ primeAbove α p r' := by
  rw [primeAbove_le_iff]
  refine ⟨natCast_mem_primeAbove α p r', ?_⟩
  obtain ⟨k, hk⟩ := h
  have hr : r = r' + p * k := by linarith
  have e : α - (r : 𝓞 F) = (α - (r' : 𝓞 F)) - (p : 𝓞 F) * (k : 𝓞 F) := by
    rw [hr]
    push_cast
    ring
  rw [e]
  exact (primeAbove α p r').sub_mem (sub_mem_primeAbove α p r')
    (Ideal.mul_mem_right _ _ (natCast_mem_primeAbove α p r'))

/-- (p, α - r) depends only on r modulo p. -/
theorem primeAbove_congr (α : 𝓞 F) {p : ℕ} {r r' : ℤ} (h : (p : ℤ) ∣ r - r') :
    primeAbove α p r = primeAbove α p r' :=
  le_antisymm (primeAbove_le_of_dvd α h)
    (primeAbove_le_of_dvd α (by rw [← neg_sub]; exact (dvd_neg).mpr h))

variable {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]

/-! ### Kummer-Dedekind for linear factors -/

theorem map_X_sub_C_intCast (p : ℕ) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (r : ZMod p) := by
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]

theorem map_X_sub_C_dvd_map_iff (p : ℕ) (g : ℤ[X]) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∣
      g.map (Int.castRingHom (ZMod p)) ↔ (p : ℤ) ∣ g.eval r := by
  rw [map_X_sub_C_intCast, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
    Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem map_X_sub_C_mem_monicFactorsMod {r : ℤ} (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod α p := by
  rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff]
  refine ⟨?_, ?_, (map_X_sub_C_dvd_map_iff p _ r).mpr hr⟩
  · rw [map_X_sub_C_intCast]
    exact Polynomial.irreducible_X_sub_C _
  · rw [map_X_sub_C_intCast]
    exact Polynomial.monic_X_sub_C _

theorem primeAbove_eq_symm_apply (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩ : Ideal (𝓞 F)) := by
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp
    (map_X_sub_C_mem_monicFactorsMod hr)]
  simp [primeAbove]

theorem primeAbove_mem_primesOver (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
  rw [primeAbove_eq_symm_apply hp hr]
  exact ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩).2

/-- **B1.** For a root r of the minimal polynomial modulo p, the ideal (p, α - r) is prime. -/
theorem primeAbove_isPrime (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsPrime :=
  (primeAbove_mem_primesOver hp hr).1

theorem primeAbove_liesOver (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).LiesOver (Ideal.span {(p : ℤ)}) :=
  (primeAbove_mem_primesOver hp hr).2

theorem primeAbove_isMaximal (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsMaximal :=
  (primeAbove_isPrime hp hr).isMaximal (primeAbove_ne_bot α hpp.out.ne_zero r)

/-- **B1.** The norm of (p, α - r) is p. -/
theorem absNorm_primeAbove (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : Ideal.absNorm (primeAbove α p r) = p := by
  have := primeAbove_isPrime hp hr
  have := primeAbove_liesOver hp hr
  have h3 : p ^ (primeAbove α p r).inertiaDeg ℤ = Ideal.absNorm (primeAbove α p r) :=
    Ideal.pow_inertiaDeg p _
  have h4 : (primeAbove α p r).inertiaDeg ℤ = 1 := by
    rw [primeAbove_eq_symm_apply hp hr,
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hp
        (map_X_sub_C_mem_monicFactorsMod hr),
      map_X_sub_C_intCast, Polynomial.natDegree_X_sub_C]
  rw [← h3, h4, pow_one]

theorem intCast_mem_primeAbove_iff (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) (m : ℤ) :
    (m : 𝓞 F) ∈ primeAbove α p r ↔ (p : ℤ) ∣ m :=
  intCast_mem_iff_of_natCast_mem (primeAbove_isPrime hp hr).ne_top (natCast_mem_primeAbove α p r) m

/-- **B1.** Injectivity modulo p. -/
theorem primeAbove_inj (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r r' : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) (h : primeAbove α p r = primeAbove α p r') :
    (p : ℤ) ∣ r - r' := by
  refine (intCast_mem_primeAbove_iff hp hr _).mp ?_
  have h1 : α - (r' : 𝓞 F) ∈ primeAbove α p r := by
    rw [h]
    exact sub_mem_primeAbove α p r'
  have h2 := (primeAbove α p r).sub_mem h1 (sub_mem_primeAbove α p r)
  have e : ((r - r' : ℤ) : 𝓞 F) = (α - (r' : 𝓞 F)) - (α - (r : 𝓞 F)) := by
    push_cast
    ring
  rw [e]
  exact h2

theorem primeAbove_eq_iff (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r r' : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r = primeAbove α p r' ↔ (p : ℤ) ∣ r - r' :=
  ⟨primeAbove_inj hp hr, primeAbove_congr α⟩

/-! ### Classification of the primes over p -/

/-- **B2 (any degree).** A prime over p is some (p, α - r) with r a root modulo p, 0 ≤ r < p, or its
norm is divisible by p^2. -/
theorem eq_primeAbove_or_sq_dvd_absNorm (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (P : Ideal (𝓞 F)) [hPprime : P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
      p ^ 2 ∣ Ideal.absNorm P := by
  have hlies := liesOver_of_natCast_mem P hP
  obtain ⟨P', hP'⟩ : ∃ P' : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), (P' : Ideal (𝓞 F)) = P :=
    ⟨⟨P, hPprime, hlies⟩, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp P' :=
    ⟨_, rfl⟩
  have hdeg : (P' : Ideal (𝓞 F)).inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree := by
    rw [hQe]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp P'
  have hnorm : p ^ (Q : (ZMod p)[X]).natDegree = Ideal.absNorm P := by
    rw [← hdeg, ← hP']
    exact Ideal.pow_inertiaDeg p (P' : Ideal (𝓞 F))
  have hirr := NumberField.RingOfIntegers.irreducible_monicFactorsMod Q
  have hmonic := NumberField.RingOfIntegers.monic_monicFactorsMod Q
  have hdvd := NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly Q
  by_cases h1 : (Q : (ZMod p)[X]).natDegree = 1
  · obtain ⟨a, ha⟩ : ∃ a : ZMod p, (Q : (ZMod p)[X]) = Polynomial.X - Polynomial.C a :=
      ⟨-(Q : (ZMod p)[X]).coeff 0, by
        rw [Polynomial.C_neg, sub_neg_eq_add]
        exact hmonic.eq_X_add_C h1⟩
    have hQ' : (Q : (ZMod p)[X]) =
        (Polynomial.X - Polynomial.C ((a.val : ℕ) : ℤ) : ℤ[X]).map (Int.castRingHom (ZMod p)) := by
      rw [map_X_sub_C_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact ha
    have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval ((a.val : ℕ) : ℤ) :=
      (map_X_sub_C_dvd_map_iff p _ _).mp (by rw [← hQ']; exact hdvd)
    refine Or.inl ⟨((a.val : ℕ) : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt a,
      hroot, ?_⟩
    have key : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨_, map_X_sub_C_mem_monicFactorsMod hroot⟩ = P' := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (hQ'.symm.trans (congrArg Subtype.val hQe))
    rw [primeAbove_eq_symm_apply hp hroot, key, hP']
  · right
    have hpos : 0 < (Q : (ZMod p)[X]).natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
    rw [← hnorm]
    exact pow_dvd_pow p (by omega)

/-- **B2 (cubic fields).** Classification of the primes over p. -/
theorem prime_over_classification (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
    (Ideal.absNorm P = p ^ 2 ∧ ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧
      P * primeAbove α p r = Ideal.span {(p : 𝓞 F)}) ∨
    (Ideal.absNorm P = p ^ 3 ∧ P = Ideal.span {(p : 𝓞 F)}) := by
  rcases eq_primeAbove_or_sq_dvd_absNorm hp P hP with h | h2
  · exact Or.inl h
  right
  have hpp' := hpp.out
  have hNp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 3 := absNorm_span_natCast_of_finrank h3 p
  have hle : Ideal.span {(p : 𝓞 F)} ≤ P := (Ideal.span_singleton_le_iff_mem (I := P)).mpr hP
  have hdvdN : Ideal.absNorm P ∣ p ^ 3 := by
    rw [← hNp]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow hpp').mp hdvdN
  have hk2 : 2 ≤ k := by
    rw [hk] at h2
    exact (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp h2
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {(p : 𝓞 F)} := Ideal.dvd_iff_le.mpr hle
  have hmul : Ideal.absNorm P * Ideal.absNorm J = p ^ 3 := by
    have := congrArg Ideal.absNorm hJ
    rw [hNp, map_mul] at this
    exact this.symm
  have hk' : k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl
  · left
    refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = p := by
      rw [hk] at hmul
      have h4 : p ^ 2 * Ideal.absNorm J = p ^ 2 * p := by
        rw [hmul]
        ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 2) h4
    have hJprime : J.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [hJn]; exact (Nat.prime_iff.mp hpp').irreducible)
    have hpJ : (p : 𝓞 F) ∈ J :=
      (Ideal.span_singleton_le_iff_mem (I := J)).mp
        (Ideal.dvd_iff_le.mp ⟨P, hJ.trans (mul_comm _ _)⟩)
    rcases eq_primeAbove_or_sq_dvd_absNorm hp J hpJ with ⟨r, hr0, hrp, hroot, hJr⟩ | hJ2
    · exact ⟨r, hr0, hrp, hroot, by rw [← hJr, ← hJ]⟩
    · exfalso
      rw [hJn] at hJ2
      have h5 : p ^ 2 ∣ p ^ 1 := by rwa [pow_one]
      have h6 := (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp h5
      omega
  · right
    refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = 1 := by
      rw [hk] at hmul
      have h4 : p ^ 3 * Ideal.absNorm J = p ^ 3 * 1 := by rw [hmul, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 3) h4
    rw [Ideal.absNorm_eq_one_iff] at hJn
    rw [hJ, hJn, Ideal.mul_top]

/-- **B2, class group corollary.** If the classes of all (p, α - r), r a root modulo p, lie in the
subgroup H, then so does the class of every prime over p. -/
theorem idealClass_mem_of_forall_primeAbove_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (H : Subgroup (ClassGroup (𝓞 F)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ (minpoly ℤ α).eval r →
      idealClass (primeAbove α p r) ∈ H)
    (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) : idealClass P ∈ H := by
  have hp0 : p ≠ 0 := hpp.out.ne_zero
  have hPbot : P ≠ ⊥ := ne_bot_of_natCast_mem hp0 hP
  rcases prime_over_classification hp h3 P hP with
    ⟨r, hr0, hrp, hroot, hPr⟩ | ⟨-, r, hr0, hrp, hroot, hmul⟩ | ⟨-, hPp⟩
  · rw [hPr]
    exact hH r hr0 hrp hroot
  · have h1 : idealClass P * idealClass (primeAbove α p r) = 1 := by
      rw [← idealClass_mul hPbot (primeAbove_ne_bot α hp0 r), hmul, idealClass_span_singleton]
    rw [eq_inv_of_mul_eq_one_left h1]
    exact H.inv_mem (hH r hr0 hrp hroot)
  · rw [hPp, idealClass_span_singleton]
    exact H.one_mem

/-! ### Linear elements A + B α -/

/-- **B3.** A prime over p containing A + B α (p not dividing B) is (p, α - r) for r ≡ -A/B, and r
is then a root modulo p. -/
theorem eq_primeAbove_of_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ}
    (hB : ¬ (p : ℤ) ∣ B) (hr : (p : ℤ) ∣ A + B * r) (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hpP : (p : 𝓞 F) ∈ P) (hβ : (A : 𝓞 F) + B * α ∈ P) :
    P = primeAbove α p r ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r := by
  have hne : P ≠ ⊤ := hPprime.ne_top
  have h1 : (B : 𝓞 F) * (α - (r : 𝓞 F)) ∈ P := by
    have h2 : ((A + B * r : ℤ) : 𝓞 F) ∈ P := (intCast_mem_iff_of_natCast_mem hne hpP _).mpr hr
    have e : (B : 𝓞 F) * (α - (r : 𝓞 F)) = ((A : 𝓞 F) + B * α) - ((A + B * r : ℤ) : 𝓞 F) := by
      push_cast
      ring
    rw [e]
    exact P.sub_mem hβ h2
  have hBP : (B : 𝓞 F) ∉ P := fun h => hB ((intCast_mem_iff_of_natCast_mem hne hpP B).mp h)
  have h3 : α - (r : 𝓞 F) ∈ P := (hPprime.mem_or_mem h1).resolve_left hBP
  have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r := by
    refine (intCast_mem_iff_of_natCast_mem hne hpP _).mp ?_
    have hd : α - (r : 𝓞 F) ∣ ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval α -
        ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval (r : 𝓞 F) :=
      Polynomial.sub_dvd_eval_sub _ _ _
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, zero_sub,
      Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, dvd_neg] at hd
    obtain ⟨c, hc⟩ := hd
    rw [hc]
    exact P.mul_mem_right _ h3
  exact ⟨((primeAbove_isMaximal hp hroot).eq_of_le hne (primeAbove_le_iff.mpr ⟨hpP, h3⟩)).symm, hroot⟩

/-- If 𝔭 has norm p and is the only prime over p dividing I, its multiplicity in I is the p-adic
valuation of the norm of I. -/
theorem count_eq_multiplicity_absNorm_of_unique [DecidableEq (Ideal (𝓞 F))] {I 𝔭 : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (h𝔭 : Ideal.absNorm 𝔭 = p)
    (huniq : ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P → I ≤ P → P = 𝔭) :
    (normalizedFactors I).count 𝔭 = multiplicity p (Ideal.absNorm I) := by
  have hpp' := hpp.out
  have h𝔭bot : 𝔭 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at h𝔭
    exact hpp'.ne_zero h𝔭.symm
  have h𝔭top : 𝔭 ≠ ⊤ := by
    rintro rfl
    rw [Ideal.absNorm_top] at h𝔭
    exact hpp'.one_lt.ne h𝔭
  have hprod : 𝔭 ^ (normalizedFactors I).count 𝔭 *
      ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod = I := by
    rw [← Multiset.prod_replicate, ← Multiset.filter_eq', ← Multiset.prod_add,
      Multiset.filter_add_not (p := fun P => P = 𝔭), Ideal.prod_normalizedFactors_eq_self hI]
  have hJ : ¬ p ∣ Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod := by
    intro hdvd
    obtain ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp' _ hdvd
    have hQprime : Q.IsPrime := hQmax.isPrime
    have hpQ : (p : 𝓞 F) ∈ Q := natCast_mem_of_under_eq hQunder
    have hIQ : I ≤ Q := Ideal.le_of_dvd (hQdvd.trans (Dvd.intro_left _ hprod))
    have hQ𝔭 : Q = 𝔭 := huniq Q hQprime hpQ hIQ
    rw [hQ𝔭] at hQdvd hQprime
    obtain ⟨P', hP'mem, hP'dvd⟩ :=
      (Ideal.prime_of_isPrime h𝔭bot hQprime).exists_mem_multiset_dvd hQdvd
    rw [Multiset.mem_filter] at hP'mem
    obtain ⟨hP'nf, hP'ne⟩ := hP'mem
    have hP'prime := prime_of_normalized_factor P' hP'nf
    have hP'max : P'.IsMaximal := (Ideal.isPrime_of_prime hP'prime).isMaximal hP'prime.ne_zero
    exact hP'ne (hP'max.eq_of_le h𝔭top (Ideal.le_of_dvd hP'dvd))
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_mul, map_pow, h𝔭] at hnorm
  have hJ0 : Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod ≠ 0 :=
    fun h0 => hJ (by rw [h0]; exact dvd_zero p)
  rw [← hnorm, Nat.multiplicity_mul (pow_ne_zero _ hpp'.ne_zero) hJ0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hJ, add_zero]

/-- **B3.** The multiplicity of (p, α - r), r ≡ -A/B, in (A + B α) is the p-adic valuation of the
norm. (No hypothesis that r is a root modulo p: otherwise both sides are 0.) -/
theorem count_primeAbove_span_linear [DecidableEq (Ideal (𝓞 F))]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    (normalizedFactors (Ideal.span {(A : 𝓞 F) + B * α})).count (primeAbove α p r) =
      padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  have hI : Ideal.span {(A : 𝓞 F) + B * α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hβ
  have hval : padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) =
      multiplicity p (Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α})) := by
    rw [Ideal.absNorm_span_singleton]
    rfl
  rw [hval]
  by_cases hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r
  · refine count_eq_multiplicity_absNorm_of_unique hI (absNorm_primeAbove hp hroot) ?_
    intro P hP hpP hle
    have := hP
    exact (eq_primeAbove_of_mem hp hB hr P hpP
      ((Ideal.span_singleton_le_iff_mem (I := P)).mp hle)).1
  · have h0 : ¬ p ∣ Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α}) := by
      intro hdvd
      obtain ⟨Q, hQmax, hQunder, hQdvd⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp.out _ hdvd
      have := hQmax.isPrime
      exact hroot (eq_primeAbove_of_mem hp hB hr Q (natCast_mem_of_under_eq hQunder)
        ((Ideal.span_singleton_le_iff_mem (I := Q)).mp (Ideal.le_of_dvd hQdvd))).2
    rw [multiplicity_eq_zero_of_not_dvd h0, Multiset.count_eq_zero]
    intro hmem
    have := Ideal.isPrime_of_prime (prime_of_normalized_factor _ hmem)
    exact hroot (eq_primeAbove_of_mem hp hB hr _ (natCast_mem_primeAbove α p r)
      ((Ideal.span_singleton_le_iff_mem (I := primeAbove α p r)).mp
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem)))).2

/-- **B3.** If A + B r is not divisible by p then (p, α - r) does not divide (A + B α). -/
theorem count_primeAbove_span_linear_eq_zero [DecidableEq (Ideal (𝓞 F))]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ}
    (hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r) (hr : ¬ (p : ℤ) ∣ A + B * r) :
    (normalizedFactors (Ideal.span {(A : 𝓞 F) + B * α})).count (primeAbove α p r) = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have hβ : (A : 𝓞 F) + B * α ∈ primeAbove α p r :=
    (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r)).mp
      (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem))
  apply hr
  refine (intCast_mem_primeAbove_iff hp hroot _).mp ?_
  have e : ((A + B * r : ℤ) : 𝓞 F) = ((A : 𝓞 F) + B * α) - B * (α - (r : 𝓞 F)) := by
    push_cast
    ring
  rw [e]
  exact (primeAbove α p r).sub_mem hβ (Ideal.mul_mem_left _ _ (sub_mem_primeAbove α p r))

/-- **B4.** If the minimal polynomial has three distinct roots modulo p (cubic field), then
(p) is the product of the three primes (p, α - r_i). -/
theorem span_natCast_eq_prod_three (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) {r₁ r₂ r₃ : ℤ}
    (h₁ : (p : ℤ) ∣ (minpoly ℤ α).eval r₁) (h₂ : (p : ℤ) ∣ (minpoly ℤ α).eval r₂)
    (h₃ : (p : ℤ) ∣ (minpoly ℤ α).eval r₃)
    (h₁₂ : ¬ (p : ℤ) ∣ r₁ - r₂) (h₁₃ : ¬ (p : ℤ) ∣ r₁ - r₃) (h₂₃ : ¬ (p : ℤ) ∣ r₂ - r₃) :
    Ideal.span {(p : 𝓞 F)} = primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
  have hpos := hpp.out.pos
  have m1 := primeAbove_isMaximal hp h₁
  have m2 := primeAbove_isMaximal hp h₂
  have m3 := primeAbove_isMaximal hp h₃
  have c12 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₂) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m2 fun h => h₁₂ (primeAbove_inj hp h₁ h))
  have c13 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m3 fun h => h₁₃ (primeAbove_inj hp h₁ h))
  have c23 : IsCoprime (primeAbove α p r₂) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m2.coprime_of_ne m3 fun h => h₂₃ (primeAbove_inj hp h₂ h))
  have c : IsCoprime (primeAbove α p r₁ * primeAbove α p r₂) (primeAbove α p r₃) :=
    c13.mul_left c23
  have hle : Ideal.span {(p : 𝓞 F)} ≤
      primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
    rw [Ideal.mul_eq_inf_of_isCoprime c, Ideal.mul_eq_inf_of_isCoprime c12]
    refine le_inf (le_inf ?_ ?_) ?_
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₁)).mpr
        (natCast_mem_primeAbove α p r₁)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₂)).mpr
        (natCast_mem_primeAbove α p r₂)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₃)).mpr
        (natCast_mem_primeAbove α p r₃)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hn := congrArg Ideal.absNorm hJ
  rw [absNorm_span_natCast_of_finrank h3, map_mul, map_mul, map_mul, absNorm_primeAbove hp h₁,
    absNorm_primeAbove hp h₂, absNorm_primeAbove hp h₃] at hn
  have hJ1 : Ideal.absNorm J = 1 := by
    have h4 : p * p * p * Ideal.absNorm J = p * p * p * 1 := by
      rw [← hn]
      ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hpos hpos) hpos) h4
  rw [Ideal.absNorm_eq_one_iff] at hJ1
  rw [hJ, hJ1, Ideal.mul_top]

end Generic

/-! ### Local classes -/

section LocalClass

variable {F : Type*} [Field F] [NumberField F]

open Classical in
/-- The multiset of the prime factors of I (with multiplicity) containing the rational integer p. -/
noncomputable def factorsOver (p : ℕ) (I : Ideal (𝓞 F)) : Multiset (Ideal (𝓞 F)) :=
  (normalizedFactors I).filter fun P => (p : 𝓞 F) ∈ P

/-- The product of the classes of the prime factors of I lying over p. -/
noncomputable def localClass (p : ℕ) (I : Ideal (𝓞 F)) : ClassGroup (𝓞 F) :=
  ((factorsOver p I).map idealClass).prod

theorem mem_factorsOver {q : ℕ} {I P : Ideal (𝓞 F)} :
    P ∈ factorsOver q I ↔ P ∈ normalizedFactors I ∧ (q : 𝓞 F) ∈ P := by
  classical
  rw [factorsOver, Multiset.mem_filter]

theorem count_factorsOver [DecidableEq (Ideal (𝓞 F))] {q : ℕ} {I P : Ideal (𝓞 F)}
    (hP : (q : 𝓞 F) ∈ P) : (factorsOver q I).count P = (normalizedFactors I).count P := by
  classical
  unfold factorsOver
  exact Multiset.count_filter_of_pos (p := fun P : Ideal (𝓞 F) => (q : 𝓞 F) ∈ P) hP

/-- The local class at q from a finite list t of primes over q containing all prime factors of I
over q (used for the bad primes, and for the good ones below). -/
theorem localClass_eq_prod_pow_count [DecidableEq (Ideal (𝓞 F))] {q : ℕ} (I : Ideal (𝓞 F))
    (t : Finset (Ideal (𝓞 F))) (ht : ∀ P ∈ normalizedFactors I, (q : 𝓞 F) ∈ P → P ∈ t)
    (ht' : ∀ P ∈ t, (q : 𝓞 F) ∈ P) :
    localClass q I = ∏ P ∈ t, idealClass P ^ (normalizedFactors I).count P := by
  rw [localClass, Finset.prod_multiset_map_count]
  have hsub : (factorsOver q I).toFinset ⊆ t := fun P hP => by
    obtain ⟨h1, h2⟩ := mem_factorsOver.mp (Multiset.mem_toFinset.mp hP)
    exact ht P h1 h2
  rw [Finset.prod_subset hsub (fun P _ hP => by
    rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero])]
  exact Finset.prod_congr rfl fun P hP => by rw [count_factorsOver (ht' P hP)]

theorem localClass_eq_one_of_not_dvd {q : ℕ} (hq : q.Prime) {I : Ideal (𝓞 F)}
    (h : ¬ q ∣ Ideal.absNorm I) : localClass q I = 1 := by
  have h0 : factorsOver q I = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun P hP => ?_
    obtain ⟨h1, h2⟩ := mem_factorsOver.mp hP
    have hprime := prime_of_normalized_factor P h1
    have : P.IsPrime := Ideal.isPrime_of_prime hprime
    exact h ((dvd_absNorm_of_natCast_mem hq hprime.ne_zero h2).trans
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h1))))
  rw [localClass, h0, Multiset.map_zero, Multiset.prod_zero]

/-- **The relation.** The class of I is the product of its local classes, over any finite set of
primes containing all prime divisors of the norm of I. For I = (β) the right side is 1. -/
theorem prod_localClass {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → q ∣ Ideal.absNorm I → q ∈ s) :
    ∏ q ∈ s, localClass q I = idealClass I := by
  classical
  rw [← prod_idealClass_normalizedFactors hI]
  unfold localClass factorsOver
  refine prod_filter_map_prod_eq s (fun q P => (q : 𝓞 F) ∈ P) idealClass _ ?_
  intro P hP
  have hPprime : Prime P := prime_of_normalized_factor P hP
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have : NeZero P := ⟨hPprime.ne_zero⟩
  have hq := Nat.absNorm_under_prime P
  have hIP : I ≤ P := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)
  refine ⟨Ideal.absNorm (Ideal.under ℤ P), hs' _ hq ?_, Int.absNorm_under_mem P, ?_⟩
  · exact (Int.absNorm_under_dvd_absNorm P).trans (Ideal.absNorm_dvd_absNorm_of_le hIP)
  · intro j hj hjP
    have h1 : ((j : ℤ) : 𝓞 F) ∈ P := by simpa using hjP
    rw [Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at h1
    exact ((Nat.prime_dvd_prime_iff_eq hq (hs j hj)).mp h1).symm

theorem prod_localClass_span_singleton {β : 𝓞 F} (hβ : β ≠ 0) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Algebra.norm ℤ β → q ∈ s) :
    ∏ q ∈ s, localClass q (Ideal.span {β}) = 1 := by
  rw [prod_localClass (mt Ideal.span_singleton_eq_bot.mp hβ) s hs, idealClass_span_singleton]
  intro q hq hdvd
  rw [Ideal.absNorm_span_singleton] at hdvd
  exact hs' q hq (Int.natCast_dvd.mpr hdvd)

/-- **Good primes.** The local class of (A + B α) at p (p not dividing B, Z[α] maximal at p) is
the class of (p, α - r), r ≡ -A/B, to the power v_p(N(A + B α)). -/
theorem localClass_span_linear {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    localClass p (Ideal.span {(A : 𝓞 F) + B * α}) =
      idealClass (primeAbove α p r) ^ padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  classical
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {(A : 𝓞 F) + B * α})
    {primeAbove α p r}
    (fun P hP hpP => by
      have := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rw [Finset.mem_singleton]
      exact (eq_primeAbove_of_mem hp hB hr P hpP
        ((Ideal.span_singleton_le_iff_mem (I := P)).mp
          (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)))).1)
    (fun P hP => by
      rw [Finset.mem_singleton.mp hP]
      exact natCast_mem_primeAbove α p r)
  rw [h1, Finset.prod_singleton, count_primeAbove_span_linear hp hB hr hβ]

end LocalClass

/-! ### Maximality of Z[α] at p from the discriminant -/

section Exponent

variable {F : Type*} [Field F] [NumberField F]

/-- The discriminant of a power basis generated by α multiplies the ring of integers into Z[α]. -/
theorem intCast_mem_conductor_of_discr_eq (α : 𝓞 F) (B : PowerBasis ℚ F) (hB : B.gen = (α : F))
    (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ)) : (d : 𝓞 F) ∈ conductor ℤ α := by
  rw [mem_conductor_iff]
  intro b
  have hint : IsIntegral ℤ B.gen := by
    rw [hB]
    exact α.isIntegral_coe
  have hz : IsIntegral ℤ (algebraMap (𝓞 F) F b) := b.isIntegral_coe
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (K := ℚ) hint hz
  rw [hd, hB] at h1
  have h2 : Algebra.adjoin ℤ {(α : F)} =
      (Algebra.adjoin ℤ {α}).map (IsScalarTower.toAlgHom ℤ (𝓞 F) F) :=
    (AlgHom.map_adjoin_singleton (IsScalarTower.toAlgHom ℤ (𝓞 F) F) α).symm
  rw [h2, Subalgebra.mem_map] at h1
  obtain ⟨y, hy, hy'⟩ := h1
  have hy'' : algebraMap (𝓞 F) F y = (d : ℚ) • algebraMap (𝓞 F) F b := hy'
  have hyb : y = (d : 𝓞 F) * b := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [hy'']
    simp [Algebra.smul_def]
  rw [← hyb]
  exact hy

omit [NumberField F] in
theorem not_dvd_exponent_of_intCast_mem_conductor {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime] {d : ℤ}
    (hd : (d : 𝓞 F) ∈ conductor ℤ α) (hpd : ¬ (p : ℤ) ∣ d) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  rw [NumberField.RingOfIntegers.not_dvd_exponent_iff, codisjoint_iff, Ideal.eq_top_iff_one]
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr hpd
  have h1 : a * (p : ℤ) + b * d ∈
      Ideal.comap (algebraMap ℤ (𝓞 F)) (conductor ℤ α) ⊔ Ideal.span {(p : ℤ)} := by
    refine Submodule.mem_sup.mpr ⟨b * d, ?_, a * (p : ℤ), ?_, by ring⟩
    · have e : algebraMap ℤ (𝓞 F) (b * d) = (b : 𝓞 F) * (d : 𝓞 F) := by simp
      rw [Ideal.mem_comap, e]
      exact Ideal.mul_mem_left _ _ hd
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rwa [hab] at h1

/-- **B0.** If p does not divide the discriminant of the power basis generated by α, then Z[α] is
maximal at p. -/
theorem not_dvd_exponent_of_not_dvd_discr (α : 𝓞 F) {p : ℕ} [Fact p.Prime] (B : PowerBasis ℚ F)
    (hB : B.gen = (α : F)) (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ))
    (hpd : ¬ (p : ℤ) ∣ d) : ¬ p ∣ NumberField.RingOfIntegers.exponent α :=
  not_dvd_exponent_of_intCast_mem_conductor (intCast_mem_conductor_of_discr_eq α B hB d hd) hpd

/-- The power basis generated by α has discriminant t² · disc(F), where the integer t (the
determinant of the matrix of 1, α, α², … in an integral basis) multiplies O_F into Z[α]. -/
theorem exists_intCast_mem_conductor_sq_mul (α : 𝓞 F) (B : PowerBasis ℚ F) (hB : B.gen = (α : F))
    (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ)) :
    ∃ t : ℤ, (t : 𝓞 F) ∈ conductor ℤ α ∧ d = t ^ 2 * NumberField.discr F := by
  classical
  let σ := (NumberField.integralBasis F).indexEquiv B.basis
  let e := (NumberField.integralBasis F).reindex σ
  let e' := (NumberField.RingOfIntegers.basis F).reindex σ
  let T : Matrix (Fin B.dim) (Fin B.dim) ℤ := e'.toMatrix (fun j => α ^ (j : ℕ))
  have hT : e.toMatrix B.basis = T.map (Int.castRingHom ℚ) := by
    ext i j
    have h1 : B.basis j = algebraMap (𝓞 F) F (α ^ (j : ℕ)) := by
      rw [PowerBasis.basis_eq_pow, hB]
      exact (_root_.map_pow (algebraMap (𝓞 F) F) α _).symm
    rw [Module.Basis.toMatrix_apply, Matrix.map_apply, h1]
    show ((NumberField.integralBasis F).reindex σ).repr _ i =
      Int.castRingHom ℚ (((NumberField.RingOfIntegers.basis F).reindex σ).repr _ i)
    rw [Module.Basis.repr_reindex_apply, Module.Basis.repr_reindex_apply,
      NumberField.integralBasis_repr_apply]
    rfl
  have hsum : ∀ j : Fin B.dim, α ^ (j : ℕ) = ∑ i, T i j • e' i := fun j =>
    (e'.sum_repr (α ^ (j : ℕ))).symm
  have hdet : ∀ k, T.det • e' k = ∑ j, T.adjugate j k • α ^ (j : ℕ) := fun k => by
    have h1 : ∀ i, ∑ j, T.adjugate j k * T i j = if i = k then T.det else 0 := fun i => by
      have h := congrFun (congrFun (Matrix.mul_adjugate T) i) k
      rw [Matrix.mul_apply] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    calc T.det • e' k = ∑ i, (if i = k then T.det else 0) • e' i := by
          simp [ite_smul]
      _ = ∑ i, ∑ j, (T.adjugate j k * T i j) • e' i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← h1 i, Finset.sum_smul]
      _ = ∑ j, ∑ i, (T.adjugate j k * T i j) • e' i := Finset.sum_comm
      _ = ∑ j, T.adjugate j k • α ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsum j, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  refine ⟨T.det, ?_, ?_⟩
  · rw [mem_conductor_iff]
    intro x
    have hx : (T.det : 𝓞 F) * x = ∑ k, e'.repr x k • (T.det • e' k) := by
      have h := congrArg (fun y => (T.det : 𝓞 F) * y) (e'.sum_repr x)
      simp only [Finset.mul_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zsmul_eq_mul]
      ring
    rw [hx]
    refine Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ ?_ _
    rw [hdet k]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ α) _) _
  · have h1 : Algebra.discr ℚ B.basis = (e.toMatrix B.basis).det ^ 2 * Algebra.discr ℚ e := by
      conv_lhs => rw [← e.toMatrix_map_vecMul B.basis]
      rw [Algebra.discr_of_matrix_vecMul]
    have h2 : Algebra.discr ℚ e = (NumberField.discr F : ℚ) := by
      show Algebra.discr ℚ ⇑((NumberField.integralBasis F).reindex σ) = _
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
    have h3 : (e.toMatrix B.basis).det = ((T.det : ℤ) : ℚ) := by
      rw [hT, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have h4 : (d : ℚ) = ((T.det ^ 2 * NumberField.discr F : ℤ) : ℚ) := by
      rw [← hd, h1, h2, h3]
      push_cast
      ring
    exact_mod_cast h4

/-- **B0, squarefree version.** If p² does not divide the discriminant of the power basis
generated by α, then Z[α] is maximal at p. -/
theorem not_dvd_exponent_of_not_sq_dvd_discr (α : 𝓞 F) {p : ℕ} [Fact p.Prime] (B : PowerBasis ℚ F)
    (hB : B.gen = (α : F)) (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ))
    (hpd : ¬ (p : ℤ) ^ 2 ∣ d) : ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  obtain ⟨t, ht, hdt⟩ := exists_intCast_mem_conductor_sq_mul α B hB d hd
  refine not_dvd_exponent_of_intCast_mem_conductor ht fun hpt => hpd ?_
  rw [hdt]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpt 2) _

end Exponent

/-! ### Elkies' field -/

section Elkies

theorem gZ_eval (r : ℤ) : gZ.eval r = r ^ 3 - 3 * r ^ 2
    - 321084198649208425360531331349416684014883684994863304024 * r
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  unfold gZ
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]

theorem minpoly_θ'_eval (r : ℤ) : (minpoly ℤ θ').eval r = r ^ 3 - 3 * r ^ 2
    - 321084198649208425360531331349416684014883684994863304024 * r
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  rw [minpoly_θ', gZ_eval]

/-- **B0 for Elkies' field.** Z[θ] is maximal at every prime not dividing disc g. -/
theorem not_dvd_exponent_of_not_dvd_disc {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discG) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_not_dvd_discr θ' (AdjoinRoot.powerBasis E.f_ne_zero)
    (AdjoinRoot.powerBasis_gen E.f_ne_zero) discG discr_powerBasis h

/-- Z[θ] is maximal at every prime whose square does not divide disc g. -/
theorem not_dvd_exponent_of_not_sq_dvd_disc {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ^ 2 ∣ discG) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_not_sq_dvd_discr θ' (AdjoinRoot.powerBasis E.f_ne_zero)
    (AdjoinRoot.powerBasis_gen E.f_ne_zero) discG discr_powerBasis h

/-- Z[θ] is maximal at 48463 (which divides disc g exactly once). -/
theorem not_dvd_exponent_48463 : ¬ 48463 ∣ NumberField.RingOfIntegers.exponent θ' := by
  have : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
  refine not_dvd_exponent_of_not_sq_dvd_disc (p := 48463) ?_
  rw [discG_factorisation]
  norm_num

/-- **B2 for Elkies' field**, with the root condition on gZ. -/
theorem idealClass_mem_of_forall_primeAbove_mem_θ' {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ') (H : Subgroup (ClassGroup (𝓞 K)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ gZ.eval r → idealClass (primeAbove θ' p r) ∈ H)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (p : 𝓞 K) ∈ P) : idealClass P ∈ H :=
  idealClass_mem_of_forall_primeAbove_mem hp finrank_K H
    (fun r h0 h1 h2 => hH r h0 h1 (by rwa [minpoly_θ'] at h2)) P hP

end Elkies

end Elkies28

#print axioms Elkies28.prime_over_classification
#print axioms Elkies28.idealClass_mem_of_forall_primeAbove_mem
#print axioms Elkies28.count_primeAbove_span_linear
#print axioms Elkies28.span_natCast_eq_prod_three
#print axioms Elkies28.prod_localClass
#print axioms Elkies28.localClass_span_linear
#print axioms Elkies28.not_dvd_exponent_of_not_dvd_disc
#print axioms Elkies28.idealClass_mem_of_forall_primeAbove_mem_θ'
#print axioms Elkies28.not_dvd_exponent_48463
