/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Arithmetic soundness of the kernel checker Elkies28/Rel/Check.lean:
primality test, and the meaning of facsOK / splitOK in terms of integers.
-/
import Mathlib
import Elkies28.Rel.Check

set_option maxHeartbeats 400000

namespace Elkies28.Rel

/-! ### Bool helpers -/

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hc
  have h' : Nat.blt a b = true := by rw [Nat.blt_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have h' : Nat.ble a b = true := by rw [Nat.ble_eq]; omega
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro hab
  have h' : Nat.beq a b = true := by rw [Nat.beq_eq]; exact hab
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem allLt_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allLt f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    rw [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allLt_spec h.2 i hlt
    · exact h.1

theorem allLt_eq_false {f : ℕ → Bool} {n : ℕ} (h : allLt f n = false) : ∃ i < n, f i = false := by
  induction n with
  | zero => exact absurd h (by simp [allLt])
  | succ n ih =>
    rw [allLt, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

/-! ### Primality -/

theorem prime_of_trialOK {p : ℕ} (hp : p < 2116) (h : trialOK p = true) : p.Prime := by
  rw [trialOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm46 : m < 46 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  have h3 := allLt_spec h m hm46
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Bool.not_eq_true'] at h3
  rcases h3 with h1 | h1 | h1
  · omega
  · exact absurd hmm (not_le.mpr h1)
  · exact beq_false h1 (Nat.mod_eq_zero_of_dvd hdvd)

theorem smallMaskOK_true : smallMaskOK = true := by decide +kernel

theorem QbigOK_true : QbigOK = true := by decide +kernel

theorem dvd_Qbig {q : ℕ} (hq : q.Prime) (hlt : q < 1151) : q ∣ Qbig := by
  have h0 := QbigOK_true
  rw [QbigOK] at h0
  have h := allLt_spec h0 q hlt
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with h | h | h
  · exact absurd hq.two_le (by omega)
  · exact Nat.dvd_of_mod_eq_zero h
  · exfalso
    rw [hasDiv, Bool.not_eq_true'] at h
    obtain ⟨d, _, hf⟩ := allLt_eq_false h
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
    obtain ⟨hd2, hdq, hdvd⟩ := hf
    have hd2' := blt_false hd2
    have hdq' := ble_false hdq
    rw [Nat.beq_eq] at hdvd
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdvd) with h1 | h1 <;> omega

theorem prime_of_primeOK {p : ℕ} (h : primeOK p = true) : p.Prime ∧ p < 1324801 := by
  rw [primeOK] at h
  cases hlt : Nat.blt p 2048
  · rw [hlt, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hb, hg⟩ := h
    have hp2048 := blt_false hlt
    refine ⟨?_, hb⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm : m < 1151 := by
      by_contra hc
      have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
      omega
    have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hqm : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
    have hqQ : Nat.minFac m ∣ Qbig := dvd_Qbig hq (by omega)
    have hqp : Nat.minFac m ∣ p := (Nat.minFac_dvd m).trans hdvd
    have hq1 : Nat.minFac m ∣ 1 := by
      have := Nat.dvd_gcd hqp hqQ
      rwa [show Nat.gcd p Qbig = 1 from hg] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  · rw [hlt, Bool.cond_true] at h
    rw [Nat.blt_eq] at hlt
    have h0 := smallMaskOK_true
    rw [smallMaskOK] at h0
    have h1 := allLt_spec h0 p hlt
    rw [h, Bool.not_true, Bool.false_or] at h1
    exact ⟨prime_of_trialOK (by omega) h1, by omega⟩

/-! ### Products of prime powers -/

theorem prodPow_ne_zero {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) :
    (L.map fun x => x.1 ^ x.2).prod ≠ 0 := by
  apply List.prod_ne_zero
  intro h0
  obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
  exact (pow_ne_zero _ (hp z hz).ne_zero) hz0

theorem prime_dvd_prodPow {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) {q : ℕ} (hq : q.Prime)
    (h : q ∣ (L.map fun x => x.1 ^ x.2).prod) : q ∈ L.map (·.1) := by
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.ne_one
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons] at h
    rw [List.map_cons]
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have hx : x.1.Prime := hp x (List.mem_cons.mpr (Or.inl rfl))
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h)

theorem padicValNat_prodPow {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map (·.1)).Nodup) :
    ∀ x ∈ L, multiplicity x.1 (L.map fun x => x.1 ^ x.2).prod = x.2 := by
  induction L with
  | nil => intro x hx; exact absurd hx (List.not_mem_nil)
  | cons y L ih =>
    intro x hx
    have hy : y.1.Prime := hp y (List.mem_cons.mpr (Or.inl rfl))
    have hL : ∀ z ∈ L, z.1.Prime := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpos := prodPow_ne_zero hL
    have hypow : y.1 ^ y.2 ≠ 0 := pow_ne_zero _ hy.ne_zero
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with hxy | hxL
    · subst hxy
      have := Fact.mk hy
      rw [Nat.multiplicity_mul hypow hpos, Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd, add_zero]
      intro hd
      exact hnd.1 (prime_dvd_prodPow hL hy hd)
    · have hxp := hL x hxL
      have := Fact.mk hxp
      have := Fact.mk hy
      have hne : x.1 ≠ y.1 := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨x, hxL, rfl⟩)
      rw [Nat.multiplicity_mul hypow hpos, multiplicity_prime_prime_pow _ hne, zero_add, ih hL hnd.2 x hxL]

theorem prodPowZ_eq : ∀ ps fs : List ℕ, prodPowZ ps fs = ((ps.zip fs).map fun x => x.1 ^ x.2).prod
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, f :: fs => by
    rw [prodPowZ, prodPowZ_eq ps fs, List.zip_cons_cons, List.map_cons, List.prod_cons]
    rfl

/-! ### Linear relations -/

theorem facsOK_spec {a B : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) {prev acc P Ng : ℕ},
    facsOK a B l prev acc P Ng = true →
    (∀ x ∈ l, prev < x.1 ∧ x.1.Prime ∧ x.1 < 1324801 ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ)) ∧
    (l.map (·.1)).Pairwise (· < ·) ∧
    ((P : ℤ) - (Ng : ℤ)).natAbs = acc * (l.map fun x => x.1 ^ x.2.2).prod
  | [], prev, acc, P, Ng, h => by
    rw [facsOK, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    refine ⟨fun x hx => absurd hx List.not_mem_nil, List.Pairwise.nil, ?_⟩
    rw [List.map_nil, List.prod_nil, mul_one]
    rcases h with h | h
    · have h' : Ng + acc = P := h
      omega
    · have h' : P + acc = Ng := h
      omega
  | (p, r, e) :: l, prev, acc, P, Ng, h => by
    rw [facsOK] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨hp, hplt⟩ := prime_of_primeOK h2
    obtain ⟨ih1, ih2, ih3⟩ := facsOK_spec l h6
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hxe | hx
      · subst hxe
        refine ⟨h1, hp, hplt, h3, ?_, ?_⟩
        · have hm : (B * r) ≡ a [MOD p] := h4
          have hd := Nat.modEq_iff_dvd.mp hm
          rw [← dvd_neg]
          convert hd using 1
          push_cast
          ring
        · intro hd
          have hd' : p ∣ B := Int.natCast_dvd_natCast.mp hd
          have h5' : 0 < B % p := h5
          rw [Nat.mod_eq_zero_of_dvd hd'] at h5'
          exact lt_irrefl _ h5'
      · obtain ⟨hx1, hx2⟩ := ih1 x hx
        exact ⟨lt_trans h1 hx1, hx2⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih2⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (ih1 x hx).1
    · rw [ih3, List.map_cons, List.prod_cons]
      show acc * p ^ e * _ = acc * (p ^ e * _)
      rw [mul_assoc]

/-- N(B·θ - a) as an integer: A^3 + 3A^2B - A4·A·B^2 - A6·B^3 at A = -a. -/
def normInt (a B : ℕ) : ℤ :=
  (-(a : ℤ)) ^ 3 + 3 * (-(a : ℤ)) ^ 2 * (B : ℤ)
    - 321084198649208425360531331349416684014883684994863304024 * (-(a : ℤ)) * (B : ℤ) ^ 2
    - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * (B : ℤ) ^ 3

theorem normInt_eq (a B : ℕ) : normInt a B = (posPart a B : ℤ) - (negPart a B : ℤ) := by
  have h1 : posPart a B = 3 * (a * a * B) + A4 * (a * (B * B)) := rfl
  have h2 : negPart a B = a * (a * a) + A6 * (B * (B * B)) := rfl
  rw [h1, h2, normInt, A4, A6]
  push_cast
  ring

theorem prime_of_mem_badPrimes {p : ℕ} (h : p ∈ badPrimes) : p.Prime := by
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem le_of_mem_badPrimes {p : ℕ} (h : p ∈ badPrimes) : p ≤ 19 := by
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The arithmetic content of the check of a linear relation. -/
theorem lin_arith {a B f0 f1 f2 f3 f4 f5 f6 f7 : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : facsOK a B l 19 (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7])
      (posPart a B) (negPart a B) = true) :
    normInt a B ≠ 0 ∧
    (∀ x ∈ l, 19 < x.1 ∧ x.1.Prime ∧ x.1 < 1324801 ∧ x.2.1 < x.1 ∧
      (x.1 : ℤ) ∣ -(a : ℤ) + (B : ℤ) * (x.2.1 : ℤ) ∧ ¬ (x.1 : ℤ) ∣ (B : ℤ) ∧
      padicValInt x.1 (normInt a B) = x.2.2) ∧
    (badPrimes ++ l.map (·.1)).Nodup ∧
    [f0, f1, f2, f3, f4, f5, f6, f7] = badPrimes.map (fun p => padicValInt p (normInt a B)) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ normInt a B → q ∈ badPrimes ∨ q ∈ l.map (·.1)) := by
  obtain ⟨h1, h2, h3⟩ := facsOK_spec l h
  rw [← normInt_eq, prodPowZ_eq] at h3
  set L : List (ℕ × ℕ) := badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7] ++ l.map (fun x => (x.1, x.2.2))
    with hL
  have hprod : (normInt a B).natAbs = (L.map fun x => x.1 ^ x.2).prod := by
    rw [h3, hL, List.map_append, List.prod_append, List.map_map]
    rfl
  have hfst : L.map (·.1) = badPrimes ++ l.map (·.1) := by
    rw [hL, List.map_append, List.map_map]
    rfl
  have hprime : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    have hx' : x.1 ∈ L.map (·.1) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hfst] at hx'
    rcases List.mem_append.mp hx' with hb | hg
    · exact prime_of_mem_badPrimes hb
    · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hg
      rw [← hyx]
      exact (h1 y hy).2.1
  have hsorted : (L.map (·.1)).Pairwise (· < ·) := by
    rw [hfst, List.pairwise_append]
    refine ⟨by decide, h2, fun p hp q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact lt_of_le_of_lt (le_of_mem_badPrimes hp) (h1 y hy).1
  have hnd : (L.map (·.1)).Nodup := hsorted.imp (fun h => ne_of_lt h)
  have hval : ∀ x ∈ L, padicValInt x.1 (normInt a B) = x.2 := by
    intro x hx
    rw [padicValInt, hprod]
    exact padicValNat_prodPow hprime hnd x hx
  have hNat0 : (normInt a B).natAbs ≠ 0 := by
    rw [hprod]
    exact prodPow_ne_zero hprime
  refine ⟨fun h0 => hNat0 (by rw [h0]; rfl), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := h1 x hx
    refine ⟨hx1, hx2, hx3, hx4, hx5, hx6, ?_⟩
    exact hval (x.1, x.2.2) (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · rw [← hfst]; exact hnd
  · have hb : ∀ p f, (p, f) ∈ badPrimes.zip [f0, f1, f2, f3, f4, f5, f6, f7] →
        padicValInt p (normInt a B) = f :=
      fun p f hpf => hval (p, f) (List.mem_append_left _ hpf)
    simp only [badPrimes, List.map_cons, List.map_nil]
    rw [hb 2 f0 (by simp [badPrimes]), hb 3 f1 (by simp [badPrimes]), hb 5 f2 (by simp [badPrimes]),
      hb 7 f3 (by simp [badPrimes]), hb 11 f4 (by simp [badPrimes]), hb 13 f5 (by simp [badPrimes]),
      hb 17 f6 (by simp [badPrimes]), hb 19 f7 (by simp [badPrimes])]
  · intro q hq hd
    have hd' : q ∣ (normInt a B).natAbs := Int.natCast_dvd.mp hd
    rw [hprod] at hd'
    have := prime_dvd_prodPow hprime hq hd'
    rw [hfst] at this
    exact List.mem_append.mp this

/-! ### Rational split primes -/

theorem rootOK_spec {p r : ℕ} (h : rootOK p r = true) :
    (p : ℤ) ∣ (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2
      - 321084198649208425360531331349416684014883684994863304024 * (r : ℤ)
      + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  rw [rootOK, Nat.beq_eq] at h
  have hm : (r * (r * r) + A6) ≡ (3 * (r * r) + A4 * r) [MOD p] := h
  have hd := Nat.modEq_iff_dvd.mp hm
  rw [← dvd_neg]
  convert hd using 1
  rw [A4, A6]
  push_cast
  ring

theorem splitOK_spec {w : ℕ} (h : splitOK w = true) :
    19 < fldP w ∧ (fldP w).Prime ∧ fldP w < 1324801 ∧ fldR1 w < fldR2 w ∧ fldR2 w < fldR3 w ∧
      fldR3 w < fldP w ∧ rootOK (fldP w) (fldR1 w) = true ∧ rootOK (fldP w) (fldR2 w) = true ∧
      rootOK (fldP w) (fldR3 w) = true := by
  rw [splitOK] at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨hp, hplt⟩ := prime_of_primeOK h2
  exact ⟨h1, hp, hplt, h3, h4, h5, h6, h7, h8⟩

theorem elemB_spec {c : ℕ} : ∀ {l : List ℕ}, elemB c l = true → c ∈ l
  | [], h => absurd h (by simp [elemB])
  | x :: xs, h => by
    rw [elemB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (elemB_spec h)

theorem getRow_mem_or_nil : ∀ (rs : List (List ℕ)) (n : ℕ), getRow rs n ∈ rs ∨ getRow rs n = []
  | [], _ => Or.inr rfl
  | r :: _, 0 => Or.inl (List.mem_cons.mpr (Or.inl rfl))
  | _ :: rs, n + 1 => by
    rcases getRow_mem_or_nil rs n with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

end Elkies28.Rel

#print axioms Elkies28.Rel.lin_arith
#print axioms Elkies28.Rel.splitOK_spec
