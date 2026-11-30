/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# T3aA, part 1: dividing an entire function by finitely many linear factors
-/

open Filter Topology
open scoped ComplexConjugate

namespace Bach.PositivityA

/-- Dividing an entire function by (z - a)^n when n is at most the order of vanishing at a. -/
theorem exists_eq_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ n * g z := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt (hf.analyticAt a)).1 hn
  refine ⟨Function.update (fun z => f z / (z - a) ^ n) a (g a), ?_, ?_⟩
  · intro z
    by_cases hz : z = a
    · rw [hz]
      have : Function.update (fun z => f z / (z - a) ^ n) a (g a) =ᶠ[𝓝 a] g := by
        filter_upwards [hfg] with w hw
        by_cases hwa : w = a
        · rw [hwa, Function.update_self]
        · rw [Function.update_of_ne hwa, hw, smul_eq_mul]
          exact mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.2 hwa))
      exact this.differentiableAt_iff.2 hg.differentiableAt
    · have : Function.update (fun w => f w / (w - a) ^ n) a (g a) =ᶠ[𝓝 z]
          fun w => f w / (w - a) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact Function.update_of_ne hw _ _
      refine this.differentiableAt_iff.2 ?_
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - a) ^ n) z := by fun_prop
      exact (hf z).div h1 (pow_ne_zero _ (sub_ne_zero.2 hz))
  · intro z
    by_cases hz : z = a
    · rw [hz, Function.update_self]
      simpa using hfg.self_of_nhds
    · rw [Function.update_of_ne hz]
      exact (mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.2 hz))).symm

/-- The polynomial P(z) = ∏_{ρ ∈ F} (z - ρ)^{n ρ}. -/
def zeroProd (F : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) : ℂ := ∏ ρ ∈ F, (z - ρ) ^ n ρ

/-- Dividing an entire function by P when n ρ is at most the order of vanishing at ρ for
every ρ ∈ F. -/
theorem exists_eq_zeroProd_mul (F : Finset ℂ) (n : ℂ → ℕ) :
    ∀ {f : ℂ → ℂ}, Differentiable ℂ f → (∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt f ρ) →
      ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, f z = zeroProd F n z * q z := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, fun z => by simp [zeroProd]⟩
  | insert a F ha ih =>
    intro f hf hord
    obtain ⟨g, hg, hfg⟩ := exists_eq_pow_mul hf a (hord a (Finset.mem_insert_self a F))
    have hpow : Differentiable ℂ (fun z : ℂ => (z - a) ^ n a) := by fun_prop
    have hg_ord : ∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt g ρ := by
      intro ρ hρ
      have hne : ρ ≠ a := fun h => ha (h ▸ hρ)
      have h1 : f = (fun z : ℂ => (z - a) ^ n a) * g := funext hfg
      have h2 : analyticOrderAt (fun z : ℂ => (z - a) ^ n a) ρ = 0 := by
        rw [(hpow.analyticAt ρ).analyticOrderAt_eq_zero]
        exact pow_ne_zero _ (sub_ne_zero.2 hne)
      have h3 := analyticOrderAt_mul (hpow.analyticAt ρ) (hg.analyticAt ρ)
      rw [← h1, h2, zero_add] at h3
      rw [← h3]
      exact hord ρ (Finset.mem_insert_of_mem hρ)
    obtain ⟨q, hq, hgq⟩ := ih hg hg_ord
    refine ⟨q, hq, fun z => ?_⟩
    rw [zeroProd, Finset.prod_insert ha, hfg z, hgq z, zeroProd, mul_assoc]

/-- |P(1 - conj z)| = |P(z)| when all roots of P lie on the critical line. -/
theorem norm_zeroProd_symm {F : Finset ℂ} {n : ℂ → ℕ} (hn : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2)
    (z : ℂ) : ‖zeroProd F n (1 - conj z)‖ = ‖zeroProd F n z‖ := by
  simp only [zeroProd, norm_prod, norm_pow]
  refine Finset.prod_congr rfl fun ρ hρ => ?_
  by_cases h0 : n ρ = 0
  · simp [h0]
  · have hρ' := hn ρ hρ h0
    have e : 1 - conj z - ρ = -conj (z - ρ) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.neg_re]
        linarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.neg_im]
        ring
    rw [e, norm_neg, Complex.norm_conj]

theorem one_le_norm_sub {s d ρ : ℂ} (hd : ‖d‖ ≤ 1) (hs : 2 + ‖ρ‖ ≤ ‖s‖) : 1 ≤ ‖s - d - ρ‖ := by
  have h : s = (s - d - ρ) + d + ρ := by ring
  have h2 := norm_add₃_le (a := s - d - ρ) (b := d) (c := ρ)
  rw [← h] at h2
  linarith

theorem norm_ofReal_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) : ‖(δ : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]; linarith

theorem zeroProd_bounds (F : Finset ℂ) (n : ℂ → ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {s : ℂ}
    (hs : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖s‖) :
    zeroProd F n (s - δ) ≠ 0 ∧ zeroProd F n (s + δ) ≠ 0 ∧
      ‖zeroProd F n (s + δ)‖ ≤ (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * ‖zeroProd F n (s - δ)‖ := by
  have hδ2 : ‖(δ : ℂ)‖ ≤ 1 / 2 := norm_ofReal_le_one hδ0 hδ
  have hδ1 : ‖(δ : ℂ)‖ ≤ 1 := by linarith
  have hρs : ∀ ρ ∈ F, 2 + ‖ρ‖ ≤ ‖s‖ := fun ρ hρ => by
    have := Finset.single_le_sum (f := fun ρ : ℂ => ‖ρ‖) (fun _ _ => norm_nonneg _) hρ
    linarith
  have hm : ∀ ρ ∈ F, 1 ≤ ‖s - δ - ρ‖ := fun ρ hρ => one_le_norm_sub hδ1 (hρs ρ hρ)
  have hp : ∀ ρ ∈ F, 1 ≤ ‖s + δ - ρ‖ := fun ρ hρ => by
    have := one_le_norm_sub (d := -(δ : ℂ)) (by rwa [norm_neg]) (hρs ρ hρ)
    rwa [sub_neg_eq_add] at this
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun ρ hρ => pow_ne_zero _ (norm_pos_iff.1 ?_)
    linarith [hm ρ hρ]
  · refine Finset.prod_ne_zero_iff.2 fun ρ hρ => pow_ne_zero _ (norm_pos_iff.1 ?_)
    linarith [hp ρ hρ]
  · simp only [zeroProd, norm_prod, norm_pow]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have e : s + δ - ρ = (s - δ - ρ) + ((δ : ℂ) + δ) := by ring
    have h1 := norm_add_le (s - δ - ρ) ((δ : ℂ) + δ)
    have h2 := norm_add_le (δ : ℂ) (δ : ℂ)
    rw [← e] at h1
    linarith [hm ρ hρ]

/-- Transfer of the ratio bounds from ξ = P · q to q, for |s| large. -/
theorem ratio_le {ξ q : ℂ → ℂ} (F : Finset ℂ) (n : ℂ → ℕ) (hq : ∀ z, ξ z = zeroProd F n z * q z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {s : ℂ} (hs : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖s‖) :
    ‖q (s - δ) / q (s + δ)‖ ≤ (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * ‖ξ (s - δ) / ξ (s + δ)‖ := by
  obtain ⟨hm, hp, hb⟩ := zeroProd_bounds F n hδ0 hδ hs
  have e : q (s - δ) / q (s + δ) =
      ξ (s - δ) / ξ (s + δ) * (zeroProd F n (s + δ) / zeroProd F n (s - δ)) := by
    rw [hq (s - δ), hq (s + δ)]
    by_cases h0 : q (s + δ) = 0
    · simp [h0]
    · field_simp
  rw [e, norm_mul, norm_div (zeroProd F n (s + δ)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ (norm_pos_iff.2 hm)]
  exact hb

/-- |q(1 - conj z)| = |q(z)| off the critical line. -/
theorem norm_symm {ξ q : ℂ → ℂ} (hξ : CriticalLineClass ξ) {F : Finset ℂ} {n : ℂ → ℕ}
    (hq : ∀ z, ξ z = zeroProd F n z * q z) (hn : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2)
    (z : ℂ) (hz : z.re ≠ 1 / 2) : ‖q (1 - conj z)‖ = ‖q z‖ := by
  obtain ⟨W, hW, hfe⟩ := hξ.functional_equation
  have h1 : ‖ξ (1 - conj z)‖ = ‖ξ z‖ := by
    rw [← Complex.norm_conj, hfe z, norm_mul, hW, one_mul]
  have hP : zeroProd F n z ≠ 0 := by
    intro h
    exact hξ.ne_zero z hz (by rw [hq z, h, zero_mul])
  rw [hq (1 - conj z), hq z, norm_mul, norm_mul, norm_zeroProd_symm hn z] at h1
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hP) h1

end Bach.PositivityA
