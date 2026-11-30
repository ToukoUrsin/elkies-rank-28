/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Class-group soundness of the row checker: every row accepted by the kernel checks of
Elkies28/Rel/Check.lean is a valid relation among the classes of the columns, in any quotient of the class group
killed by 2.  The bad primes enter through the hypothesis BadSound (proved in Elkies28/Rel/BadSound.lean).
-/
import Mathlib
import Elkies28.GoodPrimes
import Elkies28.Rel.Arith

open scoped NumberField

namespace Elkies28.Rel

open Elkies28

/-- The element B θ' - a of 𝓞 K. -/
noncomputable def relElt (a B : ℕ) : 𝓞 K := ((-(a : ℤ) : ℤ) : 𝓞 K) + (((B : ℕ) : ℤ) : 𝓞 K) * θ'

theorem norm_relElt (a B : ℕ) : Algebra.norm ℤ (relElt a B) = normInt a B :=
  (norm_θ' _ _).trans (by unfold normInt; ring)

theorem relElt_ne_zero {a B : ℕ} (h : normInt a B ≠ 0) : relElt a B ≠ 0 := by
  intro h0
  apply h
  rw [← norm_relElt, h0]
  exact Algebra.norm_zero

variable {V : Type*} [CommGroup V]

/-- What the row checker needs to know about the primes over 2, 3, 5, 7, 11, 13, 17, 19: the rational rows are valid,
and for a linear relation passing the side conditions the row of bad columns represents the product of the classes
of the prime factors of (B θ' - a) over the bad primes. -/
def BadSound (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V) (bs : BadSpec) : Prop :=
  (∀ r ∈ bs.rat, (r.map cls).prod = 1) ∧
  ∀ a B h : ℕ, relElt a B ≠ 0 →
    bs.ok a B (badPrimes.map fun p => padicValInt p (normInt a B)) h = true →
    ((bs.row a B (badPrimes.map fun p => padicValInt p (normInt a B)) h).map cls).prod =
      (badPrimes.map fun p => π (localClass p (Ideal.span {relElt a B}))).prod

theorem pow_eq_pow_mod_two {x : V} (hx : x ^ 2 = 1) (n : ℕ) : x ^ n = x ^ (n % 2) :=
  (pow_mod_two_of_sq_eq_one hx n).symm

theorem land_one (e : ℕ) : Nat.land e 1 = e % 2 := Nat.and_one_is_mod e

theorem rowFac_prod (hV : ∀ x : V, x ^ 2 = 1) (cls : ℕ → V) : ∀ (l : List (ℕ × ℕ × ℕ)) (t : List ℕ),
    ((rowFac l t).map cls).prod = (l.map fun x => cls (colId x.1 x.2.1) ^ x.2.2).prod * (t.map cls).prod
  | [], t => by rw [rowFac, List.map_nil, List.prod_nil, one_mul]
  | (p, r, e) :: l, t => by
    rw [rowFac, List.map_cons, List.prod_cons, land_one, pow_eq_pow_mod_two (hV _) e]
    rcases Nat.mod_two_eq_zero_or_one e with he | he
    · rw [he, show Nat.beq 0 1 = false from rfl, Bool.cond_false, rowFac_prod hV cls l t, pow_zero, one_mul]
    · rw [he, show Nat.beq 1 1 = true from rfl, Bool.cond_true, List.map_cons, List.prod_cons,
        rowFac_prod hV cls l t, pow_one, mul_assoc]

/-- A linear relation accepted by the checker gives a valid row. -/
theorem lin_rowValid (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (bs : BadSpec) (hbs : BadSound π cls bs)
    {a B f0 f1 f2 f3 f4 f5 f6 f7 h : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hg : facsOK a B l 19 (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7])
      (posPart a B) (negPart a B) = true)
    (hb : bs.ok a B [f0, f1, f2, f3, f4, f5, f6, f7] h = true) :
    ((List.append (bs.row a B [f0, f1, f2, f3, f4, f5, f6, f7] h) (rowFac l [])).map cls).prod = 1 := by
  classical
  obtain ⟨hN, hfac, hnd, hfs, hall⟩ := lin_arith hg
  have hβ : relElt a B ≠ 0 := relElt_ne_zero hN
  have hs : ∀ q ∈ (badPrimes ++ l.map (·.1)).toFinset, q.Prime := by
    intro q hq
    rcases List.mem_append.mp (List.mem_toFinset.mp hq) with hq | hq
    · exact prime_of_mem_badPrimes hq
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact (hfac x hx).2.1
  have hprod := prod_localClass_span_singleton hβ (badPrimes ++ l.map (·.1)).toFinset hs
    (fun q hq hd => List.mem_toFinset.mpr (List.mem_append.mpr (hall q hq (by rw [← norm_relElt]; exact hd))))
  rw [List.prod_toFinset _ hnd, List.map_append, List.prod_append] at hprod
  have h2 := congrArg π hprod
  rw [map_mul, map_one, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map] at h2
  have hgood : (List.map ((⇑π ∘ fun q => localClass q (Ideal.span {relElt a B})) ∘ fun x : ℕ × ℕ × ℕ => x.1) l).prod
      = (l.map fun x => cls (colId x.1 x.2.1) ^ x.2.2).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hfac x hx
    have : Fact x.1.Prime := ⟨hx2⟩
    have hloc := localClass_span_linear (α := θ') (hexp x.1 hx2 hx1) hx6 hx5 hβ
    have hloc' : localClass x.1 (Ideal.span {relElt a B}) =
        idealClass (primeAbove θ' x.1 (x.2.1 : ℤ)) ^ padicValInt x.1 (Algebra.norm ℤ (relElt a B)) := hloc
    rw [norm_relElt, hx7] at hloc'
    show π (localClass x.1 (Ideal.span {relElt a B})) = _
    rw [hloc', map_pow, hcls x.1 x.2.1 hx1 hx3 hx4]
  rw [hgood] at h2
  rw [hfs] at hb ⊢
  show (List.map cls (bs.row a B (badPrimes.map fun p => padicValInt p (normInt a B)) h ++ rowFac l [])).prod = 1
  rw [List.map_append, List.prod_append, hbs.2 a B h hβ hb, rowFac_prod hV cls l [], List.map_nil, List.prod_nil,
    mul_one]
  exact h2

theorem not_dvd_sub_of_lt {p r s : ℕ} (hrs : r < s) (hs : s < p) : ¬ (p : ℤ) ∣ (r : ℤ) - (s : ℤ) := by
  intro hd
  have h1 : (s : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hd
  have h2 : s ≡ r [MOD p] := Int.natCast_modEq_iff.mp h1
  have h3 := Nat.ModEq.eq_of_lt_of_lt h2 hs (lt_trans hrs hs)
  omega

/-- A rational prime with three roots accepted by the checker gives a valid row. -/
theorem split_rowValid (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    {w : ℕ} (h : splitOK w = true) :
    ([colId (fldP w) (fldR1 w), colId (fldP w) (fldR2 w), colId (fldP w) (fldR3 w)].map cls).prod = 1 := by
  obtain ⟨h19, hp, hplt, h12, h23, h3p, hr1, hr2, hr3⟩ := splitOK_spec h
  have : Fact (fldP w).Prime := ⟨hp⟩
  have hroot : ∀ r : ℕ, rootOK (fldP w) r = true → ((fldP w : ℕ) : ℤ) ∣ (minpoly ℤ θ').eval (r : ℤ) := by
    intro r hr
    rw [minpoly_θ'_eval]
    exact rootOK_spec hr
  have hspan := span_natCast_eq_prod_three (α := θ') (hexp _ hp h19) finrank_K (hroot _ hr1) (hroot _ hr2)
    (hroot _ hr3) (not_dvd_sub_of_lt h12 (lt_trans h23 h3p)) (not_dvd_sub_of_lt (lt_trans h12 h23) h3p)
    (not_dvd_sub_of_lt h23 h3p)
  have hp0 : fldP w ≠ 0 := hp.ne_zero
  have hb1 := primeAbove_ne_bot θ' hp0 (fldR1 w : ℤ)
  have hb2 := primeAbove_ne_bot θ' hp0 (fldR2 w : ℤ)
  have hb3 := primeAbove_ne_bot θ' hp0 (fldR3 w : ℤ)
  have hc := congrArg idealClass hspan
  rw [idealClass_span_singleton, idealClass_mul (mul_ne_zero hb1 hb2) hb3, idealClass_mul hb1 hb2] at hc
  have h' := congrArg π hc
  rw [map_one, map_mul, map_mul] at h'
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, hcls _ _ h19 hplt (lt_trans h12 (lt_trans h23 h3p)), hcls _ _ h19 hplt (lt_trans h23 h3p),
    hcls _ _ h19 hplt h3p, ← mul_assoc]
  exact h'.symm

/-- **Soundness of the row checker.** -/
theorem rowValid_of_ok (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (w : ℕ) (hg : goodOK exc w = true) (hb : badOK bs w = true) : ((rowOf bs w).map cls).prod = 1 := by
  unfold goodOK at hg
  unfold badOK at hb
  unfold rowOf
  by_cases h0 : Nat.beq (Nat.land w 3) 0 = true
  · rw [h0, Bool.cond_true] at hg hb ⊢
    unfold linOK at hg
    unfold decBad at hg hb ⊢
    exact lin_rowValid hV π cls hexp hcls bs hbs hg hb
  · rw [Bool.not_eq_true] at h0
    rw [h0, Bool.cond_false] at hg ⊢
    by_cases h1 : Nat.beq (Nat.land w 3) 1 = true
    · rw [h1, Bool.cond_true] at hg ⊢
      exact split_rowValid π cls hexp hcls hg
    · rw [Bool.not_eq_true] at h1
      rw [h1, Bool.cond_false] at hg ⊢
      by_cases h2 : Nat.beq (Nat.land w 3) 2 = true
      · rw [h2, Bool.cond_true] at hg ⊢
        rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact hexc _ (elemB_spec hg)
      · rw [Bool.not_eq_true] at h2
        rw [h2, Bool.cond_false]
        rcases getRow_mem_or_nil bs.rat (Nat.shiftRight w 2) with hm | hm
        · exact hbs.1 _ hm
        · rw [hm, List.map_nil, List.prod_nil]

/-- Soundness for a chunk of packed rows: the statement consumed by the F₂ certificate (its RowValid). -/
theorem chunk_rowValid (hV : ∀ x : V, x ^ 2 = 1) (π : ClassGroup (𝓞 K) →* V) (cls : ℕ → V)
    (hexp : ∀ p : ℕ, p.Prime → 19 < p → ¬ p ∣ NumberField.RingOfIntegers.exponent θ')
    (hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      cls (colId p r) = π (idealClass (primeAbove θ' p (r : ℤ))))
    (exc : List ℕ) (hexc : ∀ c ∈ exc, cls c = 1) (bs : BadSpec) (hbs : BadSound π cls bs)
    (ws : List ℕ) (hg : chunkGoodOK exc ws = true) (hb : chunkBadOK bs ws = true) :
    ∀ r ∈ ws.map (rowOf bs), (r.map cls).prod = 1 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  unfold chunkGoodOK at hg
  unfold chunkBadOK at hb
  rw [List.all_eq_true] at hg hb
  exact rowValid_of_ok hV π cls hexp hcls exc hexc bs hbs w (hg w hw) (hb w hw)

end Elkies28.Rel

#print axioms Elkies28.Rel.chunk_rowValid
