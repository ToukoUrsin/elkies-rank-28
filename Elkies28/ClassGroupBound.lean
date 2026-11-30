/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
The upper bound for the 2-torsion of the class group of Elkies' cubic field K:

  theorem card_classGroup_two_torsion_le : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20

(no hypothesis; under the upstream GRH axioms of Elkies28/Bach.lean), obtained from

  theorem card_classGroup_two_torsion_le_of (bd : Rel.BadData) (hF2 : Rel.F2Cert) :
      Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20

with bd := Rel.badData (Elkies28/Rel/BadAdapter.lean, from Elkies28.BadKD) and hF2 := Rel.f2Cert
(Elkies28/Rel/F2Link.lean: the kernel-checked F₂ certificate applied to the kernel-checked relations).

from the generator bound (Elkies28/Bach.lean, under the upstream GRH axioms), the kernel-checked relations of
Elkies28/Rel/Data (Rel.Data.allChunks_ok) and their soundness (Rel.chunk_rowValid, Rel.badSound).
The two hypotheses of the intermediate statement are:
* bd : Rel.BadData — the prime ideals over 2, 3, 5, 7, 11, 13, 17, 19 with their valuations (Elkies28.BadKD);
* hF2 : Rel.F2Cert — the F₂ linear algebra certificate for the relation matrix (Elkies28/Rel/F2D).
-/
import Mathlib
import Elkies28.Bach
import Elkies28.Primes
import Elkies28.PTable
import Elkies28.Rel.BadAdapter
import Elkies28.Rel.F2Cert
import Elkies28.Rel.F2Link

open scoped NumberField nonZeroDivisors

namespace Elkies28

open Elkies28.Rel

/-- ℤ[θ] is maximal at every prime p > 19: p² does not divide disc g, because the cofactor of disc g is squarefree. -/
theorem not_dvd_exponent_of_gt_19 (p : ℕ) (hp : p.Prime) (h19 : 19 < p) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' := by
  have : Fact p.Prime := ⟨hp⟩
  refine not_dvd_exponent_of_not_sq_dvd_disc ?_
  intro hd
  rw [discG_factorisation] at hd
  have hq : ∀ q e : ℕ, 0 < q → q ≤ 19 → ¬ p ∣ q ^ e := by
    intro q e h0 hle hdv
    have := Nat.le_of_dvd h0 (hp.dvd_of_dvd_pow hdv)
    omega
  have hA : ¬ p ∣ 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 := by
    intro h
    simp only [Nat.Prime.dvd_mul hp] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact hq _ _ (by norm_num) (by norm_num) h
  have hdN : p ^ 2 ∣ 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
      (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
        376018840263193489397987439236873583997122096511452343225772113000611087671413) := by
    refine Int.natCast_dvd_natCast.mp ?_
    push_cast
    convert hd using 1
    ring
  have hC := hp.prime.pow_dvd_of_dvd_mul_left 2 hA hdN
  have hu := squarefree_cofactor_nat p (by rw [← pow_two]; exact hC)
  have := Nat.isUnit_iff.mp hu
  omega

/-- The ideal of a bad-prime column. -/
noncomputable def badIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c = 65 then bd.t2.Q1 else
  if c = 66 then bd.t2.Q2 else
  if c = 97 then bd.t3.Q0 else
  if c = 98 then bd.t3.Q1 else
  if c = 99 then bd.t3.Q2 else
  if c = 161 then bd.t5.Q0 else
  if c = 162 then bd.t5.Q1 else
  if c = 163 then bd.t5.Q2 else
  if c = 225 then bd.t7.Q1 else
  if c = 226 then bd.t7.Q2 else
  if c = 353 then bd.t11.Q1 else
  if c = 354 then bd.t11.Q2 else
  if c = 417 then bd.t13.Q1 else
  if c = 418 then bd.t13.Q2 else
  if c = 545 then bd.t17.Q1 else
  if c = 546 then bd.t17.Q2 else
  if c = 609 then bd.t19.Q1 else
  if c = 610 then bd.t19.Q2 else
  ⊥

/-- The ideal of a column: a bad-prime ideal for ids below 2^21, the degree-one prime (p, θ - r) for the id
p * 2^21 + r. -/
noncomputable def colIdeal (bd : BadData) (c : ℕ) : Ideal (𝓞 K) :=
  if c < 2097152 then badIdeal bd c else primeAbove θ' (c / 2097152) ((c % 2097152 : ℕ) : ℤ)

theorem colIdeal_65 (bd : BadData) : colIdeal bd 65 = bd.t2.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_66 (bd : BadData) : colIdeal bd 66 = bd.t2.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_97 (bd : BadData) : colIdeal bd 97 = bd.t3.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_98 (bd : BadData) : colIdeal bd 98 = bd.t3.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_99 (bd : BadData) : colIdeal bd 99 = bd.t3.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_161 (bd : BadData) : colIdeal bd 161 = bd.t5.Q0 := by simp [colIdeal, badIdeal]
theorem colIdeal_162 (bd : BadData) : colIdeal bd 162 = bd.t5.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_163 (bd : BadData) : colIdeal bd 163 = bd.t5.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_225 (bd : BadData) : colIdeal bd 225 = bd.t7.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_226 (bd : BadData) : colIdeal bd 226 = bd.t7.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_353 (bd : BadData) : colIdeal bd 353 = bd.t11.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_354 (bd : BadData) : colIdeal bd 354 = bd.t11.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_417 (bd : BadData) : colIdeal bd 417 = bd.t13.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_418 (bd : BadData) : colIdeal bd 418 = bd.t13.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_545 (bd : BadData) : colIdeal bd 545 = bd.t17.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_546 (bd : BadData) : colIdeal bd 546 = bd.t17.Q2 := by simp [colIdeal, badIdeal]
theorem colIdeal_609 (bd : BadData) : colIdeal bd 609 = bd.t19.Q1 := by simp [colIdeal, badIdeal]
theorem colIdeal_610 (bd : BadData) : colIdeal bd 610 = bd.t19.Q2 := by simp [colIdeal, badIdeal]

theorem colIdeal_colId (bd : BadData) {p r : ℕ} (hp : 0 < p) (hr : r < p) (hp2 : p < 2097152) :
    colIdeal bd (colId p r) = primeAbove θ' p (r : ℤ) := by
  have e : colId p r = p * 2097152 + r := rfl
  have h1 : ¬ p * 2097152 + r < 2097152 := by omega
  have h2 : (p * 2097152 + r) / 2097152 = p := by omega
  have h3 : (p * 2097152 + r) % 2097152 = r := by omega
  rw [colIdeal, e, h2, h3]
  exact if_neg h1

theorem colIdeal_48463 (bd : BadData) : colIdeal bd 101634313113 = primeAbove θ' 48463 35737 := by
  have h := colIdeal_colId bd (p := 48463) (r := 35737) (by norm_num) (by norm_num) (by norm_num)
  have e : colId 48463 35737 = 101634313113 := by decide
  rw [e] at h
  exact h.trans (by norm_num)

open Classical in
/-- The classes of the exceptional columns (at most 20). -/
noncomputable def excClasses (bd : BadData) : Finset (ClassGroup (𝓞 K)) :=
  (Rel.Data.exc.map fun c => idealClass (colIdeal bd c)).toFinset

open Classical in
theorem excClasses_card_le (bd : BadData) : (excClasses bd).card ≤ 20 := by
  unfold excClasses
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  decide

/-- The subgroup generated by the squares and the classes of the exceptional columns. -/
noncomputable def subH (bd : BadData) : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure ({c : ClassGroup (𝓞 K) | ∃ x, c = x ^ 2} ∪ (excClasses bd : Set (ClassGroup (𝓞 K))))

/-- The class of a column modulo subH. -/
noncomputable def clsOf (bd : BadData) (c : ℕ) : ClassGroup (𝓞 K) ⧸ subH bd :=
  QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd c))

theorem mem_subH_of_clsOf {bd : BadData} {c : ℕ} (h : clsOf bd c = 1) : idealClass (colIdeal bd c) ∈ subH bd :=
  (QuotientGroup.eq_one_iff _).mp h

open Classical in
/-- **|Cl(K)[2]| ≤ 2^20**, from the bad-prime data and the F₂ certificate. -/
theorem card_classGroup_two_torsion_le_of (bd : BadData) (hF2 : F2Cert) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 := by
  have hsq : ∀ c : ClassGroup (𝓞 K), c ^ 2 ∈ subH bd :=
    fun c => Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  have hV' : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd, x * x = 1 := quotient_sq_eq_one (subH bd) hsq
  have hV : ∀ x : ClassGroup (𝓞 K) ⧸ subH bd, x ^ 2 = 1 := fun x => by
    rw [pow_two]
    exact hV' x
  have hcls : ∀ p r : ℕ, 19 < p → p < 1324801 → r < p →
      clsOf bd (colId p r) = QuotientGroup.mk' (subH bd) (idealClass (primeAbove θ' p (r : ℤ))) := by
    intro p r h1 h2 h3
    unfold clsOf
    rw [colIdeal_colId bd (by omega) h3 (by omega)]
  have hexc : ∀ c ∈ Rel.Data.exc, clsOf bd c = 1 := by
    intro c hc
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inr ?_))
    unfold excClasses
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hcb : ClsBad (QuotientGroup.mk' (subH bd)) (clsOf bd) bd :=
    { c65 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 65)) = _
        rw [colIdeal_65]
      c66 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 66)) = _
        rw [colIdeal_66]
      c97 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 97)) = _
        rw [colIdeal_97]
      c98 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 98)) = _
        rw [colIdeal_98]
      c99 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 99)) = _
        rw [colIdeal_99]
      c161 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 161)) = _
        rw [colIdeal_161]
      c162 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 162)) = _
        rw [colIdeal_162]
      c163 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 163)) = _
        rw [colIdeal_163]
      c225 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 225)) = _
        rw [colIdeal_225]
      c226 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 226)) = _
        rw [colIdeal_226]
      c353 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 353)) = _
        rw [colIdeal_353]
      c354 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 354)) = _
        rw [colIdeal_354]
      c417 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 417)) = _
        rw [colIdeal_417]
      c418 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 418)) = _
        rw [colIdeal_418]
      c545 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 545)) = _
        rw [colIdeal_545]
      c546 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 546)) = _
        rw [colIdeal_546]
      c609 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 609)) = _
        rw [colIdeal_609]
      c610 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 610)) = _
        rw [colIdeal_610]
      c48463 := by
        show QuotientGroup.mk' (subH bd) (idealClass (colIdeal bd 101634313113)) = _
        rw [colIdeal_48463] }
  have hbs := badSound hV bd (QuotientGroup.mk' (subH bd)) (clsOf bd) hcb
  have hrows : ∀ ws ∈ Rel.Data.allChunks, ∀ r ∈ ws.map (rowOf badSpec), (r.map (clsOf bd)).prod = 1 :=
    fun ws hws => chunk_rowValid hV (QuotientGroup.mk' (subH bd)) (clsOf bd) not_dvd_exponent_of_gt_19 hcls
      Rel.Data.exc hexc badSpec hbs ws (Rel.Data.allChunks_ok ws hws).1 (Rel.Data.allChunks_ok ws hws).2
  obtain ⟨hgood, hbad⟩ := hF2 (ClassGroup (𝓞 K) ⧸ subH bd) (clsOf bd) hV' hrows
  have hm : ∀ c ∈ badCols, idealClass (colIdeal bd c) ∈ subH bd := fun c hc => mem_subH_of_clsOf (hbad c hc)
  -- primes over 2, ..., 19
  have hbadP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p.Prime → p ≤ 19 → ((p : ℕ) : 𝓞 K) ∈ P →
      idealClass P ∈ subH bd := by
    intro P hP p hp hle hpP
    have h8 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases bd.t2.complete P hP hpP with h | h
      · rw [h, ← colIdeal_65 bd]
        exact hm 65 (by decide)
      · rw [h, ← colIdeal_66 bd]
        exact hm 66 (by decide)
    · rcases bd.t3.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_97 bd]
        exact hm 97 (by decide)
      · rw [h, ← colIdeal_98 bd]
        exact hm 98 (by decide)
      · rw [h, ← colIdeal_99 bd]
        exact hm 99 (by decide)
    · rcases bd.t5.complete P hP hpP with h | h | h
      · rw [h, ← colIdeal_161 bd]
        exact hm 161 (by decide)
      · rw [h, ← colIdeal_162 bd]
        exact hm 162 (by decide)
      · rw [h, ← colIdeal_163 bd]
        exact hm 163 (by decide)
    · rcases bd.t7.complete P hP hpP with h | h
      · rw [h, ← colIdeal_225 bd]
        exact hm 225 (by decide)
      · rw [h, ← colIdeal_226 bd]
        exact hm 226 (by decide)
    · rcases bd.t11.complete P hP hpP with h | h
      · rw [h, ← colIdeal_353 bd]
        exact hm 353 (by decide)
      · rw [h, ← colIdeal_354 bd]
        exact hm 354 (by decide)
    · rcases bd.t13.complete P hP hpP with h | h
      · rw [h, ← colIdeal_417 bd]
        exact hm 417 (by decide)
      · rw [h, ← colIdeal_418 bd]
        exact hm 418 (by decide)
    · rcases bd.t17.complete P hP hpP with h | h
      · rw [h, ← colIdeal_545 bd]
        exact hm 545 (by decide)
      · rw [h, ← colIdeal_546 bd]
        exact hm 546 (by decide)
    · rcases bd.t19.complete P hP hpP with h | h
      · rw [h, ← colIdeal_609 bd]
        exact hm 609 (by decide)
      · rw [h, ← colIdeal_610 bd]
        exact hm 610 (by decide)
  -- primes over p > 19
  have hgoodP : ∀ P : Ideal (𝓞 K), P.IsPrime → ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 →
      ((p : ℕ) : 𝓞 K) ∈ P → idealClass P ∈ subH bd := by
    intro P hP p hp h19 hle hpP
    have : Fact p.Prime := ⟨hp⟩
    refine idealClass_mem_of_forall_primeAbove_mem_θ' (not_dvd_exponent_of_gt_19 p hp h19) (subH bd) ?_ P hpP
    intro r h0 hr hroot
    obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hr' : r' < p := by exact_mod_cast hr
    obtain ⟨i, hi, he⟩ := PTable.entry_complete p hp h19 hle r' hr' hroot
    have h1 : clsOf bd (colId p r') = 1 := by
      have h := hgood i hi
      rw [he] at h
      exact h
    have h2 := mem_subH_of_clsOf h1
    rw [colIdeal_colId bd hp.pos hr' (by omega)] at h2
    exact h2
  have key : ∀ c ∈ {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 601319 ∧ ClassGroup.mk0 P = c}, c ∈ subH bd := by
    rintro c ⟨P, hP, hN, rfl⟩
    rw [← idealClass_mk0]
    have hne : (P : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero P
    obtain ⟨p, hp, hpP, hdvd⟩ := exists_prime_natCast_mem (P : Ideal (𝓞 K)) hne
    have hpos : 0 < Ideal.absNorm (P : Ideal (𝓞 K)) :=
      Nat.pos_of_ne_zero (fun h => hne (Ideal.absNorm_eq_zero_iff.mp h))
    have hple : p ≤ 601319 := (Nat.le_of_dvd hpos hdvd).trans hN
    rcases Nat.lt_or_ge 19 p with h | h
    · exact hgoodP _ hP p hp h hple hpP
    · exact hbadP _ hP p hp h hpP
  have hcard := card_two_torsion_le _ classGroup_closure_primes_le (excClasses bd) (fun c hc => key c hc)
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) (excClasses_card_le bd))

/-- **|Cl(K)[2]| ≤ 2^20**, from the F₂ certificate alone (the bad primes are those of Elkies28.BadKD: Rel.badData). -/
theorem card_classGroup_two_torsion_le_of_F2 (hF2 : F2Cert) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 :=
  card_classGroup_two_torsion_le_of badData hF2

/-- **|Cl(K)[2]| ≤ 2^20** for Elkies' cubic field K (under the upstream GRH axioms, which enter through the generator bound of Elkies28/Bach.lean). -/
theorem card_classGroup_two_torsion_le :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20 :=
  card_classGroup_two_torsion_le_of_F2 f2Cert

end Elkies28

#print axioms Elkies28.card_classGroup_two_torsion_le_of_F2
#print axioms Elkies28.card_classGroup_two_torsion_le
