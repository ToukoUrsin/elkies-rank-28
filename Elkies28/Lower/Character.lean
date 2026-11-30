/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Elkies' rank-28 curve: quadratic characters of the cubic field.

For an odd prime `ℓ` and a simple root `r` of `g` modulo `ℓ`, Hensel's lemma gives a root
`ρ ∈ ℤ_ℓ` of `g` with `ρ ≡ r`, hence a ring homomorphism `K = ℚ[X]/(g) → ℚ_ℓ`, `θ ↦ ρ`.
If `∏ (x - θ)` (`x` running over a multiset of integers) is a square in `K`, then
`∏ (x - ρ)` is a square in `ℚ_ℓ` lying in `ℤ_ℓ`, hence a square in `ℤ_ℓ`, and
`∏ (x - r)` is a square in `𝔽_ℓ`.  In terms of the (kernel-computable) Legendre symbol
`chi ℓ`: `∏ chi ℓ (x - r) ∈ {0, 1}`.
-/
import Mathlib
import Elkies28.Defs

open Polynomial

namespace Elkies28.Lower

/-- `g(x)` for an integer `x`, in a form the kernel evaluates. -/
def gI (x : ℤ) : ℤ :=
  x * x * x - 3 * (x * x) - 321084198649208425360531331349416684014883684994863304024 * x
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

/-- `g'(x)` for an integer `x`. -/
def dgI (x : ℤ) : ℤ :=
  3 * (x * x) - 6 * x - 321084198649208425360531331349416684014883684994863304024

theorem eval_gZ (x : ℤ) : gZ.eval x = gI x := by
  simp only [gZ, gI, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

theorem eval_derivative_gZ (x : ℤ) : (derivative gZ).eval x = dgI x := by
  unfold gZ dgI
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
    derivative_ofNat, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_zero, eval_one]
  push_cast
  ring

/-! ### A kernel-computable Legendre symbol -/

/-- Euler's criterion: `a ^ ((p - 1) / 2) mod p` as a natural number. -/
def chiT (p : ℕ) (a : ℤ) : ℕ := (a % (p : ℤ)).toNat ^ (p / 2) % p

/-- The Legendre symbol `(a / p)` (for an odd prime `p`), computed by Euler's criterion. -/
def chi (p : ℕ) (a : ℤ) : ℤ :=
  if chiT p a = 1 then 1 else if chiT p a + 1 = p then -1 else 0

/-- The product of the characters `x ↦ chi ℓ (x - r)` over a list of pairs `(ℓ, r)`. -/
def psi (L : List (ℕ × ℤ)) (x : ℤ) : ℤ := (L.map fun q => chi q.1 (x - q.2)).prod

theorem chi_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    chi p a = legendreSym p a := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hT : ((chiT p a : ℕ) : ZMod p) = ((legendreSym p a : ℤ) : ZMod p) := by
    rw [legendreSym.eq_pow, chiT, ZMod.natCast_mod, Nat.cast_pow]
    congr 1
    have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
    calc (((a % (p : ℤ)).toNat : ℕ) : ZMod p)
        = (((a % (p : ℤ)).toNat : ℤ) : ZMod p) := (Int.cast_natCast _).symm
      _ = ((a % (p : ℤ) : ℤ) : ZMod p) := by rw [Int.toNat_of_nonneg h0]
      _ = (a : ZMod p) := ZMod.intCast_mod a p
  have hlt : chiT p a < p := Nat.mod_lt _ hpos
  rcases quadraticChar_isQuadratic (ZMod p) (a : ZMod p) with h | h | h
  · have hl : legendreSym p a = 0 := h
    rw [hl, Int.cast_zero, ZMod.natCast_eq_zero_iff] at hT
    have h0 : chiT p a = 0 := Nat.eq_zero_of_dvd_of_lt hT hlt
    rw [hl, chi, h0, if_neg (show ¬ ((0 : ℕ) = 1) by norm_num),
      if_neg (show ¬ (0 + 1 = p) by omega)]
  · have hl : legendreSym p a = 1 := h
    have hone : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [hl, Int.cast_one, ← hone, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show 1 < p by omega)] at hT
    rw [hl, chi, if_pos hT]
  · have hl : legendreSym p a = -1 := h
    have hT' : ((chiT p a + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hT, hl, Int.cast_neg, Int.cast_one, Nat.cast_one, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at hT'
    have hle : p ≤ chiT p a + 1 := Nat.le_of_dvd (by omega) hT'
    have heq : chiT p a + 1 = p := by omega
    have hne : ¬ (chiT p a = 1) := by omega
    rw [hl, chi, if_neg hne, if_pos heq]

/-! ### Hensel: a root of `g` in `ℤ_ℓ` above a simple root modulo `ℓ` -/

/-- `(ℓ, r)` is a good pair: `ℓ` is an odd prime and `r` is a simple root of `g` modulo `ℓ`. -/
def Good (ℓ : ℕ) (r : ℤ) : Prop :=
  Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ (ℓ : ℤ) ∣ gI r ∧ ¬ (ℓ : ℤ) ∣ dgI r

theorem aeval_intCast_padic (p : ℕ) [Fact p.Prime] (F : ℤ[X]) (r : ℤ) :
    aeval (r : ℤ_[p]) F = ((F.eval r : ℤ) : ℤ_[p]) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem exists_padic_root {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) :
    ∃ ρ : ℤ_[p], aeval ρ gZ = 0 ∧ ‖ρ - (r : ℤ_[p])‖ < 1 := by
  have hd : ‖aeval (r : ℤ_[p]) (derivative gZ)‖ = 1 := by
    rw [aeval_intCast_padic, eval_derivative_gZ, PadicInt.norm_intCast_eq_one_iff]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr h1).symm
  have hn : ‖aeval (r : ℤ_[p]) gZ‖ < 1 := by
    rw [aeval_intCast_padic, eval_gZ, PadicInt.norm_int_lt_one_iff_dvd]
    exact h0
  obtain ⟨z, hz, hzr, -⟩ := hensels_lemma (F := gZ) (a := (r : ℤ_[p]))
    (by rw [hd, one_pow]; exact hn)
  rw [hd] at hzr
  exact ⟨z, hz, hzr⟩

/-- If `∏ (x - θ)` is a square in `K`, then `∏ (x - r)` is a square modulo `p`, for a
simple root `r` of `g` modulo the prime `p`. -/
theorem isSquare_zmod_of_isSquare {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    IsSquare ((S.map fun x : ℤ => ((x - r : ℤ) : ZMod p)).prod) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_padic_root h0 h1
  -- `ρ` is a root of `g` in `ℚ_p`
  have hroot : E.f.eval₂ (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) = 0 := by
    have h := congrArg (PadicInt.Coe.ringHom (p := p)) hρ
    rw [aeval_def, hom_eval₂, map_zero] at h
    have hc : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
        (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ ℤ_[p]) := RingHom.ext_int _ _
    rw [f_eq_map, eval₂_map, hc]
    exact h
  -- the ring homomorphism `K → ℚ_p`, `θ ↦ ρ`
  obtain ⟨φ, hφof, hφroot⟩ : ∃ φ : K →+* ℚ_[p],
      (∀ q : ℚ, φ (AdjoinRoot.of E.f q) = algebraMap ℚ ℚ_[p] q) ∧ φ θ = (ρ : ℚ_[p]) :=
    ⟨AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) hroot,
      fun q => AdjoinRoot.lift_of hroot, AdjoinRoot.lift_root hroot⟩
  have hφ : ∀ x : ℤ, φ (AdjoinRoot.of E.f (x : ℚ) - θ) = (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p]) := by
    intro x
    rw [map_sub, hφof, hφroot, map_intCast, PadicInt.coe_sub, PadicInt.coe_intCast]
  have hprod : φ ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod) =
      ((S.map fun x : ℤ => (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => hφ x)
  have hT : (PadicInt.Coe.ringHom (p := p)) ((S.map fun x : ℤ => (x : ℤ_[p]) - ρ).prod) =
      ((S.map fun x : ℤ => (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    refine (map_multiset_prod (PadicInt.Coe.ringHom (p := p)) _).trans ?_
    exact congrArg Multiset.prod (Multiset.map_map _ _ _)
  obtain ⟨w, hw⟩ := hS
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ_[p], T = (S.map fun x : ℤ => (x : ℤ_[p]) - ρ).prod := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hTc : (T : ℚ_[p]) = φ w * φ w := by
    rw [← map_mul, ← hw, hprod]
    exact hT
  -- the square root is integral
  have hc : ‖φ w‖ ≤ 1 := by
    have hsq : ‖φ w‖ * ‖φ w‖ ≤ 1 := by
      rw [← norm_mul, ← hTc]
      exact T.2
    by_contra hcon
    have hcon' : 1 < ‖φ w‖ := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.mpr hcon') (sub_pos.mpr hcon')]
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = φ w := ⟨⟨φ w, hc⟩, rfl⟩
  have hTsq : T = c * c := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, hcdef]
    exact hTc
  -- reduce modulo `p`
  have hρ' : PadicInt.toZMod (ρ - (r : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      PadicInt.mem_nonunits]
    exact hρr
  have hz : PadicInt.toZMod T = (S.map fun x : ℤ => ((x - r : ℤ) : ZMod p)).prod := by
    rw [hTdef, map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
    show PadicInt.toZMod ((x : ℤ_[p]) - ρ) = ((x - r : ℤ) : ZMod p)
    have hx : (x : ℤ_[p]) - ρ = ((x - r : ℤ) : ℤ_[p]) - (ρ - (r : ℤ_[p])) := by
      push_cast
      ring
    rw [hx, map_sub, hρ', sub_zero, map_intCast]
  rw [← hz, hTsq, map_mul]
  exact ⟨_, rfl⟩

/-- For a good pair `(ℓ, r)`: if `∏ (x - θ)` is a square in `K`, then the product of the
Legendre symbols `chi ℓ (x - r)` is `0` or `1`. -/
theorem chi_prod_eq_zero_or_one {q : ℕ × ℤ} (hq : Good q.1 q.2) (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    (S.map fun x : ℤ => chi q.1 (x - q.2)).prod = 0 ∨
      (S.map fun x : ℤ => chi q.1 (x - q.2)).prod = 1 := by
  obtain ⟨hp, hp2, h0, h1⟩ := hq
  have : Fact (Nat.Prime q.1) := ⟨hp⟩
  have hsq := isSquare_zmod_of_isSquare h0 h1 S hS
  have heq : (S.map fun x : ℤ => chi q.1 (x - q.2)).prod =
      legendreSym q.1 ((S.map fun x : ℤ => x - q.2).prod) := by
    have h := map_multiset_prod (legendreSym.hom q.1) (S.map fun x : ℤ => x - q.2)
    rw [Multiset.map_map] at h
    have h2 : (S.map fun x : ℤ => chi q.1 (x - q.2)) =
        S.map (⇑(legendreSym.hom q.1) ∘ fun x : ℤ => x - q.2) :=
      Multiset.map_congr rfl fun x _ => chi_eq_legendreSym q.1 hp2 (x - q.2)
    rw [h2]
    exact h.symm
  rw [heq]
  by_cases hz : (((S.map fun x : ℤ => x - q.2).prod : ℤ) : ZMod q.1) = 0
  · left
    exact (legendreSym.eq_zero_iff q.1 _).mpr hz
  · right
    rw [legendreSym.eq_one_iff q.1 hz, Int.cast_multiset_prod, Multiset.map_map]
    exact hsq

/-- The same for a product of characters at good pairs. -/
theorem psi_prod_eq_zero_or_one (L : List (ℕ × ℤ)) (hL : ∀ q ∈ L, Good q.1 q.2)
    (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    (S.map (psi L)).prod = 0 ∨ (S.map (psi L)).prod = 1 := by
  induction L with
  | nil =>
    right
    have h1 : psi [] = fun _ => 1 := by
      funext x
      simp [psi]
    rw [h1]
    simp
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have ih' := ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    have hsplit : (S.map (psi (q :: L))).prod =
        (S.map fun x => chi q.1 (x - q.2)).prod * (S.map (psi L)).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
      simp [psi]
    have hchi := chi_prod_eq_zero_or_one hq S hS
    rw [hsplit]
    rcases hchi with h | h <;> rcases ih' with h' | h' <;> rw [h, h'] <;> norm_num

end Elkies28.Lower
