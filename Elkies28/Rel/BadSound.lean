/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Soundness of the concrete bad-prime specification badSpec of Elkies28/Rel/BadCheck.lean, from the facts
about the primes over 2, 3, 5, 7, 11, 13, 17, 19 (and the rational relation of 48463) collected in the structure
BadData.  BadData is instantiated from Elkies28.BadKD in Elkies28/Rel/BadAdapter.lean (Rel.badData).
The fields Q0, Q1, Q2 of ThreeP are BadKD's Q1, Q2, Q3 (column ids 32 p + 1, 2, 3).
-/
import Mathlib
import Elkies28.Rel.Sound
import Elkies28.Rel.BadCheck

open scoped NumberField
open UniqueFactorizationMonoid

namespace Elkies28.Rel

open Elkies28

/-! ### The valuation check -/

theorem resid_dvd_iff {p R a B n d : ℕ} (hp : 0 < p) (hd : d ∣ p ^ (n + 1)) :
    d ∣ resid p R a B n ↔ (d : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) := by
  have hM : 0 < p ^ (n + 1) := pow_pos hp _
  have hlt : a % p ^ (n + 1) < p ^ (n + 1) := Nat.mod_lt _ hM
  have key : ∀ (M s t BR a : ℕ), t + s = a → s < M →
      ((BR + (M - s) : ℕ) : ℤ) = (-(a : ℤ) + (BR : ℤ)) + ((M : ℤ) + (t : ℤ)) := by
    intro M s t BR a h1 h2
    omega
  have hX := key (p ^ (n + 1)) (a % p ^ (n + 1)) (p ^ (n + 1) * (a / p ^ (n + 1))) (B * R) a
    (Nat.div_add_mod a _) hlt
  have hdz : (d : ℤ) ∣ ((p ^ (n + 1) : ℕ) : ℤ) + ((p ^ (n + 1) * (a / p ^ (n + 1)) : ℕ) : ℤ) :=
    dvd_add (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hd _))
  have hres : resid p R a B n = (B * R + (p ^ (n + 1) - a % p ^ (n + 1))) % p ^ (n + 1) := rfl
  rw [hres, Nat.dvd_mod_iff hd, ← Int.natCast_dvd_natCast, hX, dvd_add_left hdz, Nat.cast_mul]

/-- The Bool check valOK certifies v_p(B R - a) = n < k. -/
theorem valOK_spec {p R k a B n : ℕ} (hp : 0 < p) (h : valOK p R k a B n = true) :
    n < k ∧ (p : ℤ) ^ n ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) ∧
      ¬ (p : ℤ) ^ (n + 1) ∣ -(a : ℤ) + (B : ℤ) * (R : ℤ) := by
  unfold valOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : p ^ n ∣ resid p R a B n := Nat.dvd_of_mod_eq_zero h3
  refine ⟨h1, ?_, ?_⟩
  · have h4 := (resid_dvd_iff (R := R) (a := a) (B := B) hp (pow_dvd_pow p (Nat.le_succ n))).mp h3'
    rwa [Nat.cast_pow] at h4
  · intro hd
    rw [← Nat.cast_pow] at hd
    have h4 := (resid_dvd_iff (R := R) (a := a) (B := B) hp (dvd_refl (p ^ (n + 1)))).mpr hd
    have h5 : resid p R a B n < p ^ (n + 1) := by
      show (B * R + (p ^ (n + 1) - a % p ^ (n + 1))) % p ^ (n + 1) < p ^ (n + 1)
      exact Nat.mod_lt _ (pow_pos hp _)
    exact absurd (Nat.le_of_dvd h2 h4) (not_le.mpr h5)

/-! ### The interface to the bad primes -/

/-- The primes of 𝓞 K over p are Q1 (degree one, unramified; it is the prime of the root R of the cubic in ℤ_p,
known mod p^k) and Q2 (ramification index e2, residue degree f2). -/
structure TwoP (p : ℕ) (R : ℤ) (k e2 f2 : ℕ) where
  Q1 : Ideal (𝓞 K)
  Q2 : Ideal (𝓞 K)
  ne : Q1 ≠ Q2
  span_eq : Ideal.span {((p : ℕ) : 𝓞 K)} = Q1 * Q2 ^ e2
  complete : ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : ℕ) : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2
  /-- the multiplicity of Q1 in (A + B θ) is v_p(A + B R), as long as that is < k -/
  count1 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R →
    Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n
  /-- v_p(N(A + B θ)) = mult Q1 + f2 * mult Q2 -/
  count2 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 →
    padicValInt p (Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ')) =
      Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) +
        f2 * Multiset.count Q2 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}))

/-- The primes of 𝓞 K over p are Q0, Q1, Q2, of degree one and unramified: the primes of the three roots R0, R1, R2
of the cubic in ℤ_p (known mod p^k). -/
structure ThreeP (p : ℕ) (R0 R1 R2 : ℤ) (k : ℕ) where
  Q0 : Ideal (𝓞 K)
  Q1 : Ideal (𝓞 K)
  Q2 : Ideal (𝓞 K)
  ne01 : Q0 ≠ Q1
  ne02 : Q0 ≠ Q2
  ne12 : Q1 ≠ Q2
  span_eq : Ideal.span {((p : ℕ) : 𝓞 K)} = Q0 * Q1 * Q2
  complete : ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : ℕ) : 𝓞 K) ∈ P → P = Q0 ∨ P = Q1 ∨ P = Q2
  count0 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R0 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R0 →
    Multiset.count Q0 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n
  count1 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R1 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R1 →
    Multiset.count Q1 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n
  count2 : ∀ [DecidableEq (Ideal (𝓞 K))] (A B : ℤ) (n : ℕ), (A : 𝓞 K) + (B : 𝓞 K) * θ' ≠ 0 → n < k →
    (p : ℤ) ^ n ∣ A + B * R2 → ¬ (p : ℤ) ^ (n + 1) ∣ A + B * R2 →
    Multiset.count Q2 (normalizedFactors (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'})) = n

/-- Everything the relation checker needs to know about the bad primes. -/
structure BadData where
  t2 : TwoP 2 (R2 : ℤ) 65 2 1
  t3 : ThreeP 3 (R30 : ℤ) (R31 : ℤ) (R32 : ℤ) 41
  t5 : ThreeP 5 (R50 : ℤ) (R51 : ℤ) (R52 : ℤ) 28
  t7 : TwoP 7 (R7 : ℤ) 23 1 2
  t11 : TwoP 11 (R11 : ℤ) 19 1 2
  t13 : TwoP 13 (R13 : ℤ) 18 1 2
  t17 : TwoP 17 (R17 : ℤ) 16 2 1
  t19 : TwoP 19 (R19 : ℤ) 16 2 1
  /-- (48463) = P1 P2^2 with P1 = (48463, θ - 35737) -/
  sq48463 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((48463 : ℕ) : 𝓞 K)} = primeAbove θ' 48463 35737 * J ^ 2

variable {V : Type*} [CommGroup V]

/-- The classes of the bad-prime columns. -/
structure ClsBad (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bd : BadData) : Prop where
  c65 : cls 65 = π (idealClass bd.t2.Q1)
  c66 : cls 66 = π (idealClass bd.t2.Q2)
  c97 : cls 97 = π (idealClass bd.t3.Q0)
  c98 : cls 98 = π (idealClass bd.t3.Q1)
  c99 : cls 99 = π (idealClass bd.t3.Q2)
  c161 : cls 161 = π (idealClass bd.t5.Q0)
  c162 : cls 162 = π (idealClass bd.t5.Q1)
  c163 : cls 163 = π (idealClass bd.t5.Q2)
  c225 : cls 225 = π (idealClass bd.t7.Q1)
  c226 : cls 226 = π (idealClass bd.t7.Q2)
  c353 : cls 353 = π (idealClass bd.t11.Q1)
  c354 : cls 354 = π (idealClass bd.t11.Q2)
  c417 : cls 417 = π (idealClass bd.t13.Q1)
  c418 : cls 418 = π (idealClass bd.t13.Q2)
  c545 : cls 545 = π (idealClass bd.t17.Q1)
  c546 : cls 546 = π (idealClass bd.t17.Q2)
  c609 : cls 609 = π (idealClass bd.t19.Q1)
  c610 : cls 610 = π (idealClass bd.t19.Q2)
  c48463 : cls 101634313113 = π (idealClass (primeAbove θ' 48463 35737))

/-! ### Two primes -/

theorem TwoP.mem1 {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) : ((p : ℕ) : 𝓞 K) ∈ t.Q1 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q1 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem TwoP.mem2 {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) (he2 : e2 ≠ 0) :
    ((p : ℕ) : 𝓞 K) ∈ t.Q2 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q2 := by
    rw [t.span_eq]
    exact Ideal.mul_le_right.trans (Ideal.pow_le_self he2)
  exact h (Ideal.subset_span (Set.mem_singleton _))

/-- The rational relation of a two-prime p. -/
theorem TwoP.rat {p : ℕ} {R : ℤ} {k e2 f2 : ℕ} (t : TwoP p R k e2 f2) (hp0 : p ≠ 0) (he2 : e2 ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) : π (idealClass t.Q1) * π (idealClass t.Q2) ^ e2 = 1 := by
  have h1 : t.Q1 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem1
  have h2 : t.Q2 ≠ ⊥ := ne_bot_of_natCast_mem hp0 (t.mem2 he2)
  have hc := congrArg idealClass t.span_eq
  rw [idealClass_span_singleton, idealClass_mul h1 (pow_ne_zero e2 h2), idealClass_pow h2] at hc
  rw [← map_pow, ← map_mul, ← hc, map_one]

/-- The local class of a linear relation at a two-prime p. -/
theorem TwoP.local {p R k e2 f2 : ℕ} (t : TwoP p (R : ℤ) k e2 f2) (hp : p.Prime) (he2 : e2 ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) {a B n : ℕ} (hβ : relElt a B ≠ 0) (hv : valOK p R k a B n = true) :
    ∃ m : ℕ, padicValInt p (normInt a B) = n + f2 * m ∧
      π (localClass p (Ideal.span {relElt a B})) = π (idealClass t.Q1) ^ n * π (idealClass t.Q2) ^ m := by
  classical
  obtain ⟨hn, hd1, hd2⟩ := valOK_spec hp.pos hv
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) = n :=
    t.count1 (-(a : ℤ)) ((B : ℕ) : ℤ) n hβ hn hd1 hd2
  have hc2 : padicValInt p (Algebra.norm ℤ (relElt a B)) =
      Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) +
        f2 * Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt a B})) :=
    t.count2 (-(a : ℤ)) ((B : ℕ) : ℤ) hβ
  rw [norm_relElt, hc1] at hc2
  refine ⟨_, hc2, ?_⟩
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt a B}) {t.Q1, t.Q2}
    (fun P hP hpP => by
      have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rcases t.complete P hPp hpP with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun P hP => by
      rcases Finset.mem_insert.mp hP with h | h
      · rw [h]
        exact t.mem1
      · rw [Finset.mem_singleton.mp h]
        exact t.mem2 he2)
  rw [h1, Finset.prod_pair t.ne, hc1, map_mul, map_pow, map_pow]

/-! ### Three primes -/

theorem ThreeP.mem0 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q0 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q0 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left.trans Ideal.mul_le_left
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem ThreeP.mem1 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q1 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q1 := by
    rw [t.span_eq]
    exact Ideal.mul_le_left.trans Ideal.mul_le_right
  exact h (Ideal.subset_span (Set.mem_singleton _))

theorem ThreeP.mem2 {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) : ((p : ℕ) : 𝓞 K) ∈ t.Q2 := by
  have h : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ t.Q2 := by
    rw [t.span_eq]
    exact Ideal.mul_le_right
  exact h (Ideal.subset_span (Set.mem_singleton _))

/-- The rational relation of a three-prime p. -/
theorem ThreeP.rat {p : ℕ} {R0 R1 R2 : ℤ} {k : ℕ} (t : ThreeP p R0 R1 R2 k) (hp0 : p ≠ 0)
    (π : ClassGroup (𝓞 K) →* V) :
    π (idealClass t.Q0) * π (idealClass t.Q1) * π (idealClass t.Q2) = 1 := by
  have h0 : t.Q0 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem0
  have h1 : t.Q1 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem1
  have h2 : t.Q2 ≠ ⊥ := ne_bot_of_natCast_mem hp0 t.mem2
  have hc := congrArg idealClass t.span_eq
  rw [idealClass_span_singleton, idealClass_mul (mul_ne_zero h0 h1) h2, idealClass_mul h0 h1] at hc
  rw [← map_mul, ← map_mul, ← hc, map_one]

/-- The local class of a linear relation at a three-prime p. -/
theorem ThreeP.local {p R0 R1 R2 k : ℕ} (t : ThreeP p (R0 : ℤ) (R1 : ℤ) (R2 : ℤ) k) (hp : p.Prime)
    (π : ClassGroup (𝓞 K) →* V) {a B n0 n1 n2 : ℕ} (hβ : relElt a B ≠ 0)
    (hv0 : valOK p R0 k a B n0 = true) (hv1 : valOK p R1 k a B n1 = true)
    (hv2 : valOK p R2 k a B n2 = true) :
    π (localClass p (Ideal.span {relElt a B})) =
      π (idealClass t.Q0) ^ n0 * π (idealClass t.Q1) ^ n1 * π (idealClass t.Q2) ^ n2 := by
  classical
  obtain ⟨hn0, hd01, hd02⟩ := valOK_spec hp.pos hv0
  obtain ⟨hn1, hd11, hd12⟩ := valOK_spec hp.pos hv1
  obtain ⟨hn2, hd21, hd22⟩ := valOK_spec hp.pos hv2
  have hc0 : Multiset.count t.Q0 (normalizedFactors (Ideal.span {relElt a B})) = n0 :=
    t.count0 (-(a : ℤ)) ((B : ℕ) : ℤ) n0 hβ hn0 hd01 hd02
  have hc1 : Multiset.count t.Q1 (normalizedFactors (Ideal.span {relElt a B})) = n1 :=
    t.count1 (-(a : ℤ)) ((B : ℕ) : ℤ) n1 hβ hn1 hd11 hd12
  have hc2 : Multiset.count t.Q2 (normalizedFactors (Ideal.span {relElt a B})) = n2 :=
    t.count2 (-(a : ℤ)) ((B : ℕ) : ℤ) n2 hβ hn2 hd21 hd22
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {relElt a B}) {t.Q0, t.Q1, t.Q2}
    (fun P hP hpP => by
      have hPp : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rcases t.complete P hPp hpP with h | h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun P hP => by
      rcases Finset.mem_insert.mp hP with h | hP
      · rw [h]
        exact t.mem0
      · rcases Finset.mem_insert.mp hP with h | h
        · rw [h]
          exact t.mem1
        · rw [Finset.mem_singleton.mp h]
          exact t.mem2)
  have hnot : t.Q0 ∉ ({t.Q1, t.Q2} : Finset (Ideal (𝓞 K))) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact t.ne01 h
    · exact t.ne02 (Finset.mem_singleton.mp h)
  rw [h1, Finset.prod_insert hnot, Finset.prod_pair t.ne12, hc0, hc1, hc2, map_mul, map_mul, map_pow, map_pow,
    map_pow, mul_assoc]

/-! ### Rows -/

theorem consIf_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) (n c : ℕ) (t : List ℕ) :
    ((consIf (odd n) c t).map cls).prod = cls c ^ n * (t.map cls).prod := by
  unfold consIf odd
  rw [land_one, pow_eq_pow_mod_two (hV _) n]
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · rw [he, show Nat.beq 0 1 = false from rfl, Bool.cond_false, pow_zero, one_mul]
  · rw [he, show Nat.beq 1 1 = true from rfl, Bool.cond_true, List.map_cons, List.prod_cons, pow_one]

theorem rowTwo1_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n m f c1 c2 : ℕ} {t : List ℕ}
    (h : f = n + 1 * m) :
    ((rowTwo1 n f c1 c2 t).map cls).prod = cls c1 ^ n * cls c2 ^ m * (t.map cls).prod := by
  have hm : Nat.sub f n = m := by
    show f - n = m
    omega
  unfold rowTwo1
  rw [consIf_prod hV, consIf_prod hV, hm, mul_assoc]

theorem rowTwo2_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n m f c1 c2 : ℕ} {t : List ℕ}
    (h : f = n + 2 * m) :
    ((rowTwo2 n f c1 c2 t).map cls).prod = cls c1 ^ n * cls c2 ^ m * (t.map cls).prod := by
  have hm : Nat.div (Nat.sub f n) 2 = m := by
    show (f - n) / 2 = m
    omega
  unfold rowTwo2
  rw [consIf_prod hV, consIf_prod hV, hm, mul_assoc]

theorem rowThree_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) {n0 n1 n2 c0 c1 c2 : ℕ} {t : List ℕ} :
    ((rowThree n0 n1 n2 c0 c1 c2 t).map cls).prod =
      cls c0 ^ n0 * cls c1 ^ n1 * cls c2 ^ n2 * (t.map cls).prod := by
  unfold rowThree
  rw [consIf_prod hV, consIf_prod hV, consIf_prod hV]
  simp only [mul_assoc]

/-! ### Soundness of badSpec -/

/-- **The bad-prime specification is sound.** -/
theorem badSound (hV : ∀ x : V, x ^ 2 = 1) (bd : BadData) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hc : ClsBad π cls bd) : BadSound π cls badSpec := by
  unfold BadSound
  refine ⟨?_, ?_⟩
  · intro r hr
    have hr' : r ∈ ratRows := hr
    unfold ratRows at hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := bd.t2.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c65]
      exact h
    · have h := bd.t3.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c97, hc.c98, hc.c99, ← mul_assoc]
      exact h
    · have h := bd.t5.rat (by norm_num) π
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_cons, List.prod_nil, mul_one, hc.c161, hc.c162, hc.c163, ← mul_assoc]
      exact h
    · have h := bd.t7.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c225, hc.c226]
      exact h
    · have h := bd.t11.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c353, hc.c354]
      exact h
    · have h := bd.t13.rat (by norm_num) (by norm_num) π
      rw [pow_one] at h
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        hc.c417, hc.c418]
      exact h
    · have h := bd.t17.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c545]
      exact h
    · have h := bd.t19.rat (by norm_num) (by norm_num) π
      rw [hV, mul_one] at h
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c609]
      exact h
    · obtain ⟨J, hJ, hs⟩ := bd.sq48463
      have hcl := congrArg idealClass hs
      rw [idealClass_span_singleton, idealClass_mul (primeAbove_ne_bot θ' (by norm_num) _) (pow_ne_zero 2 hJ),
        idealClass_pow hJ] at hcl
      have h' := congrArg π hcl
      rw [map_one, map_mul, map_pow, hV, mul_one] at h'
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.c48463]
      exact h'.symm
  · intro a B h hβ hok
    have hok' : badOKc a B (badPrimes.map fun p => padicValInt p (normInt a B)) h = true := hok
    unfold badOKc at hok'
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨h2, h30, h31, h32, h50, h51, h52, h7, h11, h13, h17, h19⟩ := hok'
    obtain ⟨m2, hf2, hl2⟩ := bd.t2.local Nat.prime_two (by norm_num) π hβ h2
    have hl3 := bd.t3.local Nat.prime_three π hβ h30 h31 h32
    have hl5 := bd.t5.local Nat.prime_five π hβ h50 h51 h52
    obtain ⟨m7, hf7, hl7⟩ := bd.t7.local (by norm_num) (by norm_num) π hβ h7
    obtain ⟨m11, hf11, hl11⟩ := bd.t11.local (by norm_num) (by norm_num) π hβ h11
    obtain ⟨m13, hf13, hl13⟩ := bd.t13.local (by norm_num) (by norm_num) π hβ h13
    obtain ⟨m17, hf17, hl17⟩ := bd.t17.local (by norm_num) (by norm_num) π hβ h17
    obtain ⟨m19, hf19, hl19⟩ := bd.t19.local (by norm_num) (by norm_num) π hβ h19
    show ((badRowAux (hf h 0) (hf h 8) (hf h 16) (hf h 24) (hf h 32) (hf h 40) (hf h 48) (hf h 56) (hf h 64)
        (hf h 72) (hf h 80) (hf h 88)
        [padicValInt 2 (normInt a B), padicValInt 3 (normInt a B), padicValInt 5 (normInt a B),
          padicValInt 7 (normInt a B), padicValInt 11 (normInt a B), padicValInt 13 (normInt a B),
          padicValInt 17 (normInt a B), padicValInt 19 (normInt a B)]).map cls).prod =
      [π (localClass 2 (Ideal.span {relElt a B})), π (localClass 3 (Ideal.span {relElt a B})),
        π (localClass 5 (Ideal.span {relElt a B})), π (localClass 7 (Ideal.span {relElt a B})),
        π (localClass 11 (Ideal.span {relElt a B})), π (localClass 13 (Ideal.span {relElt a B})),
        π (localClass 17 (Ideal.span {relElt a B})), π (localClass 19 (Ideal.span {relElt a B}))].prod
    simp only [badRowAux]
    rw [rowTwo1_prod hV cls hf2, rowThree_prod hV cls, rowThree_prod hV cls, rowTwo2_prod hV cls hf7,
      rowTwo2_prod hV cls hf11, rowTwo2_prod hV cls hf13, rowTwo1_prod hV cls hf17, rowTwo1_prod hV cls hf19,
      hc.c65, hc.c66, hc.c97, hc.c98, hc.c99, hc.c161, hc.c162, hc.c163, hc.c225, hc.c226, hc.c353, hc.c354,
      hc.c417, hc.c418, hc.c545, hc.c546, hc.c609, hc.c610, ← hl2, ← hl3, ← hl5, ← hl7, ← hl11, ← hl13, ← hl17,
      ← hl19]
    simp only [List.map_nil, List.prod_cons, List.prod_nil]

end Elkies28.Rel

#print axioms Elkies28.Rel.badSound
