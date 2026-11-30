/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

This file uses, and in its proofs follows the conventions and local notation of,
EllipticCurves/SelmerGroup.lean of
MichaelStollBayreuth/EllipticCurves (https://github.com/MichaelStollBayreuth/EllipticCurves),
commit 2164fb57f067b75cd515029cddb2be50fd059983, Copyright (c) 2026 Michael Stoll, licensed under the
Apache License, Version 2.0.
The statements and proofs here were written for this project in November 2026.
-/
/-
Elkies' rank-28 curve: the generic global bound for the 2-Selmer group
of an elliptic curve `y² = f(x)` over a number field from *local index bounds* at finitely many
finite places.

Built on Michael Stoll's 2-descent library (`EllipticCurves/`, Apache-2.0).
-/
import Mathlib
import EllipticCurves.SelmerGroup

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine

/-! ### Two counting lemmas on subgroups -/

namespace Subgroup

/-- If `φ` maps `H` into a finite subgroup `L` in which `L ⊓ U` has index at most `c`, then
`H ⊓ φ⁻¹(U)` has index at most `c` in `H`. -/
theorem card_le_mul_card_inf_comap {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G →* G') (L U : Subgroup G') [Finite L] (c : ℕ) (hL : H.map φ ≤ L)
    (hc : Nat.card L ≤ c * Nat.card (L ⊓ U : Subgroup G')) :
    Nat.card H ≤ c * Nat.card (H ⊓ U.comap φ : Subgroup G) := by
  have hfin : Finite (L ⊓ U : Subgroup G') :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have hmul := Subgroup.relIndex_mul_card U L
  rw [inf_comm] at hmul
  have hne : U.relIndex L ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact Nat.card_pos.ne hmul
  have h3 : U.relIndex L ≤ c :=
    Nat.le_of_mul_le_mul_right (hmul.trans_le hc) Nat.card_pos
  have h2 : U.relIndex (H.map φ) ≤ U.relIndex L := Subgroup.relIndex_le_of_le_right hL hne
  have h1 : (U.comap φ).relIndex H = U.relIndex (H.map φ) := Subgroup.relIndex_comap U φ H
  calc Nat.card H = (U.comap φ).relIndex H * Nat.card (U.comap φ ⊓ H : Subgroup G) :=
        (Subgroup.relIndex_mul_card _ _).symm
    _ ≤ c * Nat.card (H ⊓ U.comap φ : Subgroup G) := by
        rw [inf_comm (U.comap φ) H, h1]
        exact Nat.mul_le_mul_right _ (h2.trans h3)

/-- Iterated version of `Subgroup.card_le_mul_card_inf_comap`: for a finite family of
homomorphisms `φ i : G →* G' i` mapping `H` into finite subgroups `L i` in which `L i ⊓ U i`
has index at most `c i`, the subgroup of `H` cut out by all the conditions `φ i h ∈ U i` has
index at most `∏ c i`. -/
theorem card_le_prod_mul_card_inf_iInf_comap {G ι : Type*} [Group G] {G' : ι → Type*}
    [∀ i, Group (G' i)] (s : Finset ι) (φ : ∀ i, G →* G' i) (L U : ∀ i, Subgroup (G' i))
    (c : ι → ℕ) (H : Subgroup G) (hfin : ∀ i ∈ s, Finite (L i))
    (hL : ∀ i ∈ s, H.map (φ i) ≤ L i)
    (hc : ∀ i ∈ s, Nat.card (L i) ≤ c i * Nat.card (L i ⊓ U i : Subgroup (G' i))) :
    Nat.card H ≤ (∏ i ∈ s, c i) * Nat.card (H ⊓ ⨅ i ∈ s, (U i).comap (φ i) : Subgroup G) := by
  classical
  have key : ∀ (s : Finset ι) (H : Subgroup G), (∀ i ∈ s, Finite (L i)) →
      (∀ i ∈ s, H.map (φ i) ≤ L i) →
      (∀ i ∈ s, Nat.card (L i) ≤ c i * Nat.card (L i ⊓ U i : Subgroup (G' i))) →
      Nat.card H ≤ (∏ i ∈ s, c i) *
        Nat.card (H ⊓ ⨅ i ∈ s, (U i).comap (φ i) : Subgroup G) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro H _ _ _
      simp
    | insert a s ha ih =>
      intro H hfin hL hc
      have := hfin a (Finset.mem_insert_self a s)
      have h1 := card_le_mul_card_inf_comap H (φ a) (L a) (U a) (c a)
        (hL a (Finset.mem_insert_self a s)) (hc a (Finset.mem_insert_self a s))
      have h2 := ih (H ⊓ (U a).comap (φ a)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ (Subgroup.map_mono inf_le_left).trans (hL i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, Finset.iInf_insert, ← inf_assoc, mul_assoc]
      exact h1.trans (Nat.mul_le_mul_left _ h2)
  exact key s H hfin hL hc

end Subgroup

/-! ### The global bound -/

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [NumberField F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF]

/- Local notation as in `EllipticCurves/SelmerGroup.lean`. -/
local notation:max "F_[" v "]" => HeightOneSpectrum.adicCompletion F v
local notation:max "𝒪_[" v "]" => HeightOneSpectrum.adicCompletionIntegers F v
local notation:max "𝕎[" v "]" =>
  WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))

/-- The image of the local descent map at a finite place is finite (its order is given by
Stoll's `card_range_μ_adicCompletion`, a product of nonzero numbers). -/
theorem finite_range_μ_adicCompletion (v : HeightOneSpectrum (𝓞 F)) [DecidableEq F_[v]] :
    Finite (μ (W := 𝕎[v])).range := by
  apply Nat.finite_of_card_ne_zero
  rw [W.card_range_μ_adicCompletion v, card_ker_nsmul_two]
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ Nat.card_pos.ne')

/-- A trivial reformulation, to feed places with `im μ_v ≤ A_v(∅,2)` (index `1`) into
`card_selmerGroup₂_le_prod_mul_card`. -/
theorem card_le_one_mul_card_inf_of_le {G : Type*} [Group G] {L U : Subgroup G} (h : L ≤ U) :
    Nat.card L ≤ 1 * Nat.card (L ⊓ U : Subgroup G) := by
  rw [one_mul, inf_eq_left.mpr h]

variable [DecidableEq F]

open scoped Classical in
/-- **The 2-Selmer group bound from local index bounds** (Brumer-Kramer style count), for a
finite family `w i` (`i ∈ s`) of finite places covering `W.discBadPrimes (𝓞 F)`: if for `i ∈ s`
the unramified classes `im μ_v ∩ A_v(∅,2)` have index at most `c i` in the local image `im μ_v`
at `v = w i`, then
`#Sel₂(W) ≤ (∏ i ∈ s, c i) * #(A(∅,2) ∩ ker N)`,
where `A(∅,2)` are the everywhere unramified square classes of the étale algebra `F[X]/(f)`.

Proof: `Sel₂ ≤ A(discBadPrimes, 2) ∩ ker N` (Stoll), every Selmer class restricts into `im μ_v`,
imposing unramifiedness at `w i` costs index at most `c i`
(`Subgroup.card_le_prod_mul_card_inf_iInf_comap`), and a class that is unramified at all `w i`
and outside `discBadPrimes` is everywhere unramified (Stoll's semilocal comparison). -/
theorem card_selmerGroup₂_le_prod_mul_card_of_family {ι : Type*} (s : Finset ι)
    (w : ι → HeightOneSpectrum (𝓞 F))
    (hS : ∀ v ∈ W.discBadPrimes (𝓞 F), ∃ i ∈ s, w i = v) (c : ι → ℕ)
    (hc : ∀ i ∈ s, Nat.card (μ (W := 𝕎[w i])).range ≤
      c i * Nat.card ((μ (W := 𝕎[w i])).range ⊓ 𝕎[w i].selmerGroupA 𝒪_[w i] ∅ :
        Subgroup (Units.modPow 𝕎[w i].A 2))) :
    Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      (∏ i ∈ s, c i) *
        Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) := by
  have hFC (p : W.f.Factors) : Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : F[X]))
  have hFU (p : W.f.Factors) : IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : F[X]))
  have hfinA : Finite (W.selmerGroupA (𝓞 F) ∅) :=
    W.finite_selmerGroupA (𝓞 F) ∅ Set.finite_empty
  have hfin2 : Finite (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have key := Subgroup.card_le_prod_mul_card_inf_iInf_comap
    (G' := fun i : ι ↦ Units.modPow 𝕎[w i].A 2) s
    (fun i ↦ W.localRes F_[w i]) (fun i ↦ (μ (W := 𝕎[w i])).range)
    (fun i ↦ 𝕎[w i].selmerGroupA 𝒪_[w i] ∅) c
    (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion))
    (fun i _ ↦ W.finite_range_μ_adicCompletion (w i)) ?_ hc
  · refine key.trans (Nat.mul_le_mul_left _
      (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective ?_)))
    intro m hm
    rw [Subgroup.mem_inf] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hA := W.selmerGroup₂_le_selmerGroupA_inf_ker hm1
    rw [Subgroup.mem_inf] at hA
    refine Subgroup.mem_inf.mpr ⟨W.mem_selmerGroupA_of_forall_localRes fun v _ ↦ ?_, hA.2⟩
    by_cases hv : ∃ i ∈ s, w i = v
    · obtain ⟨i, hi, rfl⟩ := hv
      simp only [Subgroup.mem_iInf, Subgroup.mem_comap] at hm2
      exact hm2 i hi
    · exact W.localRes_mem_selmerGroupA (fun h ↦ hv (hS v h)) hA.1
  · rintro i - _ ⟨m, hm, rfl⟩
    exact (W.mem_localCondition_iff F_[w i]).mp
      (((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.1 (w i))

open scoped Classical in
/-- The 2-Selmer group bound from local index bounds, for a finite set `S` of finite places
containing `W.discBadPrimes (𝓞 F)`; see `card_selmerGroup₂_le_prod_mul_card_of_family`. -/
theorem card_selmerGroup₂_le_prod_mul_card (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : W.discBadPrimes (𝓞 F) ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (c : HeightOneSpectrum (𝓞 F) → ℕ)
    (hc : ∀ v ∈ S, Nat.card (μ (W := 𝕎[v])).range ≤
      c v * Nat.card ((μ (W := 𝕎[v])).range ⊓ 𝕎[v].selmerGroupA 𝒪_[v] ∅ :
        Subgroup (Units.modPow 𝕎[v].A 2))) :
    Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      (∏ v ∈ S, c v) *
        Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
  W.card_selmerGroup₂_le_prod_mul_card_of_family S (fun v ↦ v)
    (fun v hv ↦ ⟨v, hS hv, rfl⟩) c hc

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.card_selmerGroup₂_le_prod_mul_card_of_family
#print axioms WeierstrassCurve.Affine.card_selmerGroup₂_le_prod_mul_card
