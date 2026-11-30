/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Step A: class-group characters as even ray-class characters of modulus ⊤

Main results (namespace Bach):

* evenCharFactors : EvenCharFactors K  (interface A1)
* evenChar_norm_le_one, evenChar_norm_eq_one
* existsCharOfNotGenerated : ExistsCharOfNotGenerated K  (interface A2)
* sanity lemmas for the definitions of Interfaces.lean.

The dictionary is given by classChar (even character of modulus ⊤ to a character of the class
group) and ofClassChar (the converse construction).
-/

noncomputable section

open NumberField DedekindZetaZeroFree
open scoped NumberField nonZeroDivisors Classical

namespace Bach

/-! ## Sanity lemmas for the definitions -/

section Sanity

variable (K : Type) [Field K] [NumberField K]

theorem absDiscr_pos : 0 < absDiscr K :=
  abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K))

theorem trivChar_apply (I : Ideal (𝓞 K)) : trivChar K I = if I = ⊥ then 0 else 1 := rfl

theorem trivChar_bot : trivChar K ⊥ = 0 := by simp [trivChar_apply]

variable {K} in
theorem trivChar_apply_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : trivChar K I = 1 := by
  simp [trivChar_apply, hI]

theorem trivChar_isPrincipal : (trivChar K).IsPrincipal :=
  fun _ hI _ => trivChar_apply_of_ne_bot hI

theorem trivChar_isEven : ERH.IsEvenRayChar (trivChar K) :=
  fun α hα _ => trivChar_apply_of_ne_bot (by simpa using hα)

theorem trivChar_trivialOnSmallPrimes (B : ℝ) : TrivialOnSmallPrimes K (trivChar K) B :=
  fun _ _ hP _ => trivChar_apply_of_ne_bot hP

variable {K}

/-- Membership in smallPrimeClasses, in terms of plain ideals. -/
theorem mem_smallPrimeClasses {B : ℝ} {c : ClassGroup (𝓞 K)} :
    c ∈ smallPrimeClasses K B ↔
      ∃ (P : Ideal (𝓞 K)) (hP : P ≠ ⊥), P.IsPrime ∧ (Ideal.absNorm P : ℝ) ≤ B ∧
        ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩ = c := by
  constructor
  · rintro ⟨P, hPp, hPn, rfl⟩
    exact ⟨P, mem_nonZeroDivisors_iff_ne_zero.1 P.2, hPp, hPn, rfl⟩
  · rintro ⟨P, hP, hPp, hPn, rfl⟩
    exact ⟨⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩, hPp, hPn, rfl⟩

theorem mk0_mem_smallPrimeClasses {B : ℝ} {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP : P ≠ ⊥)
    (hPn : (Ideal.absNorm P : ℝ) ≤ B) :
    ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩ ∈ smallPrimeClasses K B :=
  mem_smallPrimeClasses.2 ⟨P, hP, hPp, hPn, rfl⟩

theorem smallPrimeClasses_mono {B B' : ℝ} (h : B ≤ B') :
    smallPrimeClasses K B ⊆ smallPrimeClasses K B' := by
  rintro c ⟨P, hPp, hPn, rfl⟩
  exact ⟨P, hPp, hPn.trans h, rfl⟩

theorem GeneratedBySmallPrimes.mono {B B' : ℝ} (h : B ≤ B')
    (hB : GeneratedBySmallPrimes K B) : GeneratedBySmallPrimes K B' := by
  unfold GeneratedBySmallPrimes at hB ⊢
  exact top_le_iff.1 (hB ▸ Subgroup.closure_mono (smallPrimeClasses_mono h))

end Sanity

/-! ## Characters of modulus ⊤ -/

section Char

variable {K : Type} [Field K] [NumberField K]

theorem char_bot (χ : RayClassCharacter K ⊤) : χ ⊥ = 0 :=
  (χ.eq_zero_iff' ⊥).2 (Or.inl rfl)

theorem char_ne_zero (χ : RayClassCharacter K ⊤) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : χ I ≠ 0 := by
  intro h
  rcases (χ.eq_zero_iff' I).1 h with h | h
  · exact hI h
  · exact h (by simp)

theorem char_eq_zero_iff (χ : RayClassCharacter K ⊤) {I : Ideal (𝓞 K)} : χ I = 0 ↔ I = ⊥ :=
  ⟨fun h => by_contra fun hI => char_ne_zero χ hI h, fun h => h ▸ char_bot χ⟩

theorem char_mul (χ : RayClassCharacter K ⊤) (I J : Ideal (𝓞 K)) : χ (I * J) = χ I * χ J :=
  χ.map_mul' I J

theorem char_top (χ : RayClassCharacter K ⊤) : χ ⊤ = 1 := χ.map_top'

/-- For modulus ⊤, an even character is trivial on all nonzero principal ideals. -/
theorem even_span {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ) {α : 𝓞 K}
    (hα : α ≠ 0) : χ (Ideal.span {α}) = 1 :=
  hχ α hα Submodule.mem_top

theorem isEven_iff {χ : RayClassCharacter K ⊤} :
    ERH.IsEvenRayChar χ ↔ ∀ α : 𝓞 K, α ≠ 0 → χ (Ideal.span {α}) = 1 :=
  ⟨fun hχ _ hα => even_span hχ hα, fun h α hα _ => h α hα⟩

theorem even_eq_of_mk0_eq {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    {I J : (Ideal (𝓞 K))⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    χ (I : Ideal (𝓞 K)) = χ (J : Ideal (𝓞 K)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
  have key := congrArg χ.toFun hxy
  have e1 := char_mul χ (Ideal.span {x}) (I : Ideal (𝓞 K))
  have e2 := char_mul χ (Ideal.span {y}) (J : Ideal (𝓞 K))
  rw [even_span hχ hx, one_mul] at e1
  rw [even_span hχ hy, one_mul] at e2
  exact e1.symm.trans (key.trans e2)

/-- A character of modulus ⊤ as a monoid homomorphism on nonzero ideals, with values in ℂˣ. -/
def charUnits (χ : RayClassCharacter K ⊤) : (Ideal (𝓞 K))⁰ →* ℂˣ where
  toFun I := Units.mk0 (χ (I : Ideal (𝓞 K))) (char_ne_zero χ (mem_nonZeroDivisors_iff_ne_zero.1 I.2))
  map_one' := Units.ext (by
    show χ (1 : Ideal (𝓞 K)) = 1
    rw [Ideal.one_eq_top]; exact char_top χ)
  map_mul' I J := Units.ext (by
    show χ ((I : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))) = χ (I : Ideal (𝓞 K)) * χ (J : Ideal (𝓞 K))
    exact char_mul χ _ _)

@[simp] theorem charUnits_coe (χ : RayClassCharacter K ⊤) (I : (Ideal (𝓞 K))⁰) :
    ((charUnits χ I : ℂˣ) : ℂ) = χ (I : Ideal (𝓞 K)) := rfl

/-- Underlying function of classChar. -/
def classCharFun (χ : RayClassCharacter K ⊤) (c : ClassGroup (𝓞 K)) : ℂˣ :=
  charUnits χ (ClassGroup.mk0_surjective c).choose

theorem classCharFun_mk0 {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : (Ideal (𝓞 K))⁰) : classCharFun χ (ClassGroup.mk0 I) = charUnits χ I :=
  Units.ext (even_eq_of_mk0_eq hχ (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec)

/-- The character of the class group attached to an even character of modulus ⊤. -/
def classChar (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    ClassGroup (𝓞 K) →* ℂˣ where
  toFun := classCharFun χ
  map_one' := by
    have h := classCharFun_mk0 hχ 1
    rwa [map_one, map_one] at h
  map_mul' c d := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective d
    rw [← map_mul, classCharFun_mk0 hχ, classCharFun_mk0 hχ, classCharFun_mk0 hχ, map_mul]

theorem classChar_mk0 {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : (Ideal (𝓞 K))⁰) :
    ((classChar χ hχ (ClassGroup.mk0 I) : ℂˣ) : ℂ) = χ (I : Ideal (𝓞 K)) :=
  congrArg Units.val (classCharFun_mk0 hχ I)

theorem classChar_mk0' {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ((classChar χ hχ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) = χ I :=
  classChar_mk0 hχ _

/-- A homomorphism from a finite group to ℂˣ has values of norm one. -/
theorem norm_monoidHom_units_eq_one {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    ‖((ψ g : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((ψ g : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'

/-- The character of modulus ⊤ attached to a character of the class group (underlying function). -/
def ofClassCharFun (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I = ⊥ then 0 else
    ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 h⟩) : ℂˣ) : ℂ)

theorem ofClassCharFun_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ofClassCharFun ψ ⊥ = 0 := by
  simp [ofClassCharFun]

theorem ofClassCharFun_of_ne_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ofClassCharFun ψ I =
      ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) := by
  simp [ofClassCharFun, hI]

theorem ofClassCharFun_coe (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : (Ideal (𝓞 K))⁰) :
    ofClassCharFun ψ (I : Ideal (𝓞 K)) = ((ψ (ClassGroup.mk0 I) : ℂˣ) : ℂ) :=
  ofClassCharFun_of_ne_bot ψ (mem_nonZeroDivisors_iff_ne_zero.1 I.2)

/-- The character of modulus ⊤ attached to a character of the class group:
I ↦ ψ [I] for I ≠ ⊥, and ⊥ ↦ 0. -/
def ofClassChar (ψ : ClassGroup (𝓞 K) →* ℂˣ) : RayClassCharacter K ⊤ where
  toFun := ofClassCharFun ψ
  map_mul' I J := by
    by_cases hI : I = ⊥
    · subst hI; simp [ofClassCharFun_bot]
    by_cases hJ : J = ⊥
    · subst hJ; simp [ofClassCharFun_bot]
    have e := ofClassCharFun_coe ψ
      (⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩ * ⟨J, mem_nonZeroDivisors_iff_ne_zero.2 hJ⟩)
    rw [map_mul, map_mul, Units.val_mul] at e
    rw [ofClassCharFun_of_ne_bot ψ hI, ofClassCharFun_of_ne_bot ψ hJ]
    exact e
  map_top' := by
    have e := ofClassCharFun_coe ψ 1
    rw [map_one, map_one, Units.val_one] at e
    rw [← Ideal.one_eq_top]
    exact e
  eq_zero_iff' I := by
    by_cases hI : I = ⊥
    · subst hI; simp [ofClassCharFun_bot]
    · rw [ofClassCharFun_of_ne_bot ψ hI]
      simp [hI]
  map_span' α hα _ _ := by
    have h : Ideal.span {α} ≠ ⊥ := by simpa using hα
    rw [ofClassCharFun_of_ne_bot ψ h,
      (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.2 h)).2 ⟨⟨α, rfl⟩⟩,
      map_one, Units.val_one]

theorem ofClassChar_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ofClassChar ψ ⊥ = 0 :=
  ofClassCharFun_bot ψ

theorem ofClassChar_apply_of_ne_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) :
    ofClassChar ψ I =
      ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) :=
  ofClassCharFun_of_ne_bot ψ hI

theorem ofClassChar_coe (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : (Ideal (𝓞 K))⁰) :
    ofClassChar ψ (I : Ideal (𝓞 K)) = ((ψ (ClassGroup.mk0 I) : ℂˣ) : ℂ) :=
  ofClassCharFun_coe ψ I

theorem ofClassChar_isEven (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ERH.IsEvenRayChar (ofClassChar ψ) := by
  intro α hα _
  have h : Ideal.span {α} ≠ ⊥ := by simpa using hα
  rw [ofClassChar_apply_of_ne_bot ψ h,
    (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.2 h)).2 ⟨⟨α, rfl⟩⟩,
    map_one, Units.val_one]

/-- classChar is a left inverse of ofClassChar. -/
theorem classChar_ofClassChar (ψ : ClassGroup (𝓞 K) →* ℂˣ) :
    classChar (ofClassChar ψ) (ofClassChar_isEven ψ) = ψ := by
  ext c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [classChar_mk0, ofClassChar_coe]

/-- ofClassChar is a left inverse of classChar, pointwise. -/
theorem ofClassChar_classChar_apply {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : Ideal (𝓞 K)) : ofClassChar (classChar χ hχ) I = χ I := by
  by_cases hI : I = ⊥
  · subst hI; rw [ofClassChar_bot, char_bot]
  · rw [ofClassChar_apply_of_ne_bot _ hI, classChar_mk0' hχ hI]

/-- An even character of modulus ⊤ is principal iff its class-group character is trivial. -/
theorem isPrincipal_iff_classChar_eq_one {χ : RayClassCharacter K ⊤}
    (hχ : ERH.IsEvenRayChar χ) : χ.IsPrincipal ↔ classChar χ hχ = 1 := by
  constructor
  · intro h
    ext c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [classChar_mk0]
    exact h _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp)
  · intro h I hI _
    rw [← classChar_mk0' hχ hI, h]
    rfl

/-- An even character of modulus ⊤ is trivial on the primes of norm ≤ B iff its class-group
character is trivial on the subgroup they generate. -/
theorem trivialOnSmallPrimes_iff {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (B : ℝ) : TrivialOnSmallPrimes K χ B ↔
      ∀ c ∈ Subgroup.closure (smallPrimeClasses K B), classChar χ hχ c = 1 := by
  constructor
  · intro h c hc
    have hle : Subgroup.closure (smallPrimeClasses K B) ≤ (classChar χ hχ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨P, hPp, hPn, rfl⟩
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [classChar_mk0]
      exact h _ hPp (mem_nonZeroDivisors_iff_ne_zero.1 P.2) hPn
    exact MonoidHom.mem_ker.1 (hle hc)
  · intro h P hPp hP hPn
    rw [← classChar_mk0' hχ hP,
      h _ (Subgroup.subset_closure (mk0_mem_smallPrimeClasses hPp hP hPn))]
    rfl

/-- Converse of interface A2: if the primes of norm ≤ B generate the class group, every even
character of modulus ⊤ trivial on them is principal. -/
theorem isPrincipal_of_generatedBySmallPrimes {χ : RayClassCharacter K ⊤}
    (hχ : ERH.IsEvenRayChar χ) {B : ℝ} (hB : GeneratedBySmallPrimes K B)
    (h : TrivialOnSmallPrimes K χ B) : χ.IsPrincipal := by
  rw [isPrincipal_iff_classChar_eq_one hχ]
  ext c
  have hc : c ∈ Subgroup.closure (smallPrimeClasses K B) := by
    unfold GeneratedBySmallPrimes at hB
    rw [hB]; exact Subgroup.mem_top c
  rw [(trivialOnSmallPrimes_iff hχ B).1 h c hc]
  rfl

/-- Characters of a finite abelian group separate the elements outside a subgroup. -/
theorem exists_char_of_not_mem {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) {g : G}
    (hg : g ∉ H) : ∃ ψ : G →* ℂˣ, (∀ h ∈ H, ψ h = 1) ∧ ψ g ≠ 1 := by
  have hne : (QuotientGroup.mk g : G ⧸ H) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ hne
  refine ⟨φ.comp (QuotientGroup.mk' H), fun h hh => ?_, hφ⟩
  show φ (QuotientGroup.mk h) = 1
  rw [(QuotientGroup.eq_one_iff h).2 hh, map_one]

end Char

/-! ## The target theorems -/

section Main

variable (K : Type) [Field K] [NumberField K]

/-- **Interface A1.** -/
theorem evenCharFactors : EvenCharFactors K :=
  fun χ hχ => ⟨classChar χ hχ, fun I => (classChar_mk0 hχ I).symm⟩

variable {K}

theorem evenChar_norm_eq_one (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ‖χ I‖ = 1 := by
  rw [← classChar_mk0' hχ hI]
  exact norm_monoidHom_units_eq_one _ _

theorem evenChar_norm_le_one (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ)
    (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
  by_cases hI : I = ⊥
  · subst hI; rw [char_bot, norm_zero]; exact zero_le_one
  · exact (evenChar_norm_eq_one χ hχ hI).le

/-- For every subgroup H of the class group and every class g ∉ H there is an even character of
modulus ⊤ which is trivial on the ideals with class in H and nontrivial on the ideals of class g. -/
theorem exists_evenChar_of_not_mem (H : Subgroup (ClassGroup (𝓞 K))) {g : ClassGroup (𝓞 K)}
    (hg : g ∉ H) :
    ∃ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ ∧
      (∀ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I ∈ H → χ (I : Ideal (𝓞 K)) = 1) ∧
      (∀ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g → χ (I : Ideal (𝓞 K)) ≠ 1) := by
  obtain ⟨ψ, hψH, hψg⟩ := exists_char_of_not_mem H hg
  refine ⟨ofClassChar ψ, ofClassChar_isEven ψ, fun I hI => ?_, fun I hI h => ?_⟩
  · rw [ofClassChar_coe, hψH _ hI, Units.val_one]
  · rw [ofClassChar_coe, hI] at h
    exact hψg (Units.ext h)

variable (K)

/-- **Interface A2.** -/
theorem existsCharOfNotGenerated : ExistsCharOfNotGenerated K := by
  intro B hB
  obtain ⟨g, hg⟩ : ∃ g, g ∉ Subgroup.closure (smallPrimeClasses K B) := by
    by_contra hcon
    exact hB ((Subgroup.eq_top_iff' _).2 fun x => by_contra fun hx => hcon ⟨x, hx⟩)
  obtain ⟨χ, hχ, hH, hχg⟩ := exists_evenChar_of_not_mem _ hg
  refine ⟨χ, hχ, fun hprin => ?_, fun P hPp hP hPn => ?_⟩
  · obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective g
    exact hχg I hI (hprin _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp))
  · exact hH ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩
      (Subgroup.subset_closure (mk0_mem_smallPrimeClasses hPp hP hPn))

/-- The notions are not vacuous: a non-principal even character of modulus ⊤ exists iff the class
group is nontrivial. -/
theorem exists_nonprincipal_even_iff :
    (∃ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ ∧ ¬ χ.IsPrincipal) ↔
      Nontrivial (ClassGroup (𝓞 K)) := by
  constructor
  · rintro ⟨χ, hχ, hnp⟩
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    refine hnp ((isPrincipal_iff_classChar_eq_one hχ).2 ?_)
    ext c
    rw [Subsingleton.elim c 1, map_one]
    rfl
  · intro hnt
    obtain ⟨g, hg⟩ := exists_ne (1 : ClassGroup (𝓞 K))
    obtain ⟨χ, hχ, -, hχg⟩ := exists_evenChar_of_not_mem (⊥ : Subgroup (ClassGroup (𝓞 K)))
      (g := g) (by simpa using hg)
    refine ⟨χ, hχ, fun hprin => ?_⟩
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective g
    exact hχg I hI (hprin _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp))

end Main

end Bach

#print axioms Bach.evenCharFactors
#print axioms Bach.evenChar_norm_le_one
#print axioms Bach.evenChar_norm_eq_one
#print axioms Bach.existsCharOfNotGenerated
#print axioms Bach.exists_nonprincipal_even_iff
#print axioms Bach.isPrincipal_of_generatedBySmallPrimes
