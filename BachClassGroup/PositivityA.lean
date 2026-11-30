/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.PositivityA.Divide

/-!
# T3aA: Phragmén–Lindelöf positivity of zero sums

Main result: Bach.positivityThmA : Bach.PositivityThm.
-/

open Filter Topology Bornology Asymptotics
open scoped ComplexConjugate

namespace Bach.PositivityA

/-- Phragmén–Lindelöf in the half-plane Re s > 1/2 (shift of the Mathlib statement). -/
theorem pl_shift {f : ℂ → ℂ} {C : ℝ} (hd : DiffContOnCl ℂ f {s : ℂ | 1 / 2 < s.re})
    (hexp : ∃ c < (2 : ℝ), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c))
    (hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖)
    (him : ∀ s : ℂ, s.re = 1 / 2 → ‖f s‖ ≤ C) {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖f s‖ ≤ C := by
  have hh : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hshift : Differentiable ℂ (fun z : ℂ => z + ((1 / 2 : ℝ) : ℂ)) := by fun_prop
  have h1 : DiffContOnCl ℂ (fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ))) {z : ℂ | 0 < z.re} := by
    refine ⟨hd.differentiableOn.comp hshift.differentiableOn ?_,
      hd.continuousOn.comp hshift.continuous.continuousOn ?_⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
    · intro z hz
      rw [Complex.closure_setOfPred_lt_re] at hz ⊢
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
  have h2 : ∃ c < (2 : ℝ), ∃ B : ℝ, (fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ)))
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    obtain ⟨c, hc, B, hB⟩ := hexp
    refine ⟨max c 1, max_lt hc one_lt_two, max B 0 * 2 ^ max c 1, ?_⟩
    have ht : Tendsto (fun z : ℂ => z + ((1 / 2 : ℝ) : ℂ))
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}) (cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}) := by
      refine Tendsto.inf (tendsto_add_const_cobounded _) (tendsto_principal_principal.2 ?_)
      intro z hz
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
    refine (hB.comp_tendsto ht).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [(eventually_cobounded_le_norm (3 / 2 : ℝ)).filter_mono inf_le_left] with z hz
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul]
    apply Real.exp_le_exp.2
    have hw1 : 1 ≤ ‖z + ((1 / 2 : ℝ) : ℂ)‖ := by
      have := norm_sub_le (z + ((1 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
      rw [add_sub_cancel_right] at this
      linarith
    have hw2 : ‖z + ((1 / 2 : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ := by
      have := norm_add_le z ((1 / 2 : ℝ) : ℂ)
      linarith
    have hc0 : (0 : ℝ) ≤ max c 1 := le_max_of_le_right zero_le_one
    have hB0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
    calc B * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ c
        ≤ max B 0 * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ c :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max B 0 * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ max c 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 (le_max_left _ _)) hB0
      _ ≤ max B 0 * (2 * ‖z‖) ^ max c 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw2 hc0) hB0
      _ = max B 0 * 2 ^ max c 1 * ‖z‖ ^ max c 1 := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring
  have h3 : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f ((x : ℂ) + ((1 / 2 : ℝ) : ℂ))‖ := by
    obtain ⟨M, hM⟩ := hre
    rw [eventually_map] at hM
    refine ⟨M, ?_⟩
    rw [eventually_map]
    have ht : Tendsto (fun x : ℝ => x + 1 / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_id
    filter_upwards [ht.eventually hM] with x hx
    rw [← Complex.ofReal_add]
    exact hx
  have h4 : ∀ x : ℝ, ‖f ((x : ℂ) * Complex.I + ((1 / 2 : ℝ) : ℂ))‖ ≤ C := fun x =>
    him _ (by simp)
  have h5 := PhragmenLindelof.right_half_plane_of_bounded_on_real
    (f := fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ))) (z := s - ((1 / 2 : ℝ) : ℂ)) h1 h2 h3 h4
    (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
  simpa only [sub_add_cancel] using h5

/-- Phragmén–Lindelöf step: |q(s - δ)| ≤ |q(s + δ)| on Re s ≥ 1/2. -/
theorem norm_le_shift {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    (hne : ∀ z : ℂ, z.re ≠ 1 / 2 → q z ≠ 0)
    (hsym : ∀ z : ℂ, z.re ≠ 1 / 2 → ‖q (1 - conj z)‖ = ‖q z‖) {δ : ℝ} (hδ0 : 0 < δ)
    (hexp : ∃ c < (2 : ℝ), ∃ B : ℝ, (fun s : ℂ => q (s - δ) / q (s + δ))
      =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c))
    (hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖q ((x : ℂ) - δ) / q ((x : ℂ) + δ)‖)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖q (s - δ)‖ ≤ ‖q (s + δ)‖ := by
  have hden : ∀ z : ℂ, 1 / 2 ≤ z.re → q (z + δ) ≠ 0 := fun z hz => hne _ (by
    have : (z + (δ : ℂ)).re = z.re + δ := by simp
    rw [this]
    exact (lt_of_le_of_lt hz (by linarith)).ne')
  have hd1 : Differentiable ℂ (fun s : ℂ => q (s - δ)) := by fun_prop
  have hd2 : Differentiable ℂ (fun s : ℂ => q (s + δ)) := by fun_prop
  have hd : DiffContOnCl ℂ (fun s : ℂ => q (s - δ) / q (s + δ)) {s : ℂ | 1 / 2 < s.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    exact ((hd1 z).div (hd2 z) (hden z hz)).differentiableWithinAt
  have him : ∀ z : ℂ, z.re = 1 / 2 → ‖q (z - δ) / q (z + δ)‖ ≤ 1 := by
    intro z hz
    have e : 1 - conj (z - (δ : ℂ)) = z + δ := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.add_re,
          Complex.ofReal_re]
        linarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im,
          Complex.ofReal_im]
        ring
    have h := hsym (z - δ) (by
      have : (z - (δ : ℂ)).re = z.re - δ := by simp
      rw [this]
      exact (by linarith : z.re - δ < 1 / 2).ne)
    rw [e] at h
    rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 (hden z hz.ge))]
  have h := pl_shift hd hexp hre him hs
  rwa [norm_div, div_le_one (norm_pos_iff.2 (hden s hs))] at h

/-- If |q| does not decrease to the right of s, then Re q'/q(s) ≥ 0. -/
theorem re_logDeriv_nonneg {q : ℂ → ℂ} (hq : Differentiable ℂ q) {s : ℂ}
    (hmono : ∀ t : ℝ, 0 < t → t < 1 → ‖q s‖ ≤ ‖q (s + t)‖) : 0 ≤ (logDeriv q s).re := by
  have h0 : HasDerivAt q (deriv q s) (s + ((0 : ℝ) : ℂ)) := by
    simpa using (hq s).hasDerivAt
  have h1 : HasDerivAt (fun z : ℂ => q (s + z)) (deriv q s) ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp_const_add s _ h0
  have hd : HasDerivAt (fun t : ℝ => q (s + t)) (deriv q s) 0 := h1.comp_ofReal
  have hlim := hd.norm_sq.tendsto_slope_zero_right
  have hnn : 0 ≤ 2 * inner ℝ (q (s + ((0 : ℝ) : ℂ))) (deriv q s) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h := hmono t ht.1 ht.2
    simp only [zero_add, Complex.ofReal_zero, add_zero, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ht.1.le) ?_
    have : ‖q s‖ ^ 2 ≤ ‖q (s + t)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  rw [Complex.inner, Complex.ofReal_zero, add_zero] at hnn
  have h' : 0 ≤ (deriv q s).re * (q s).re + (deriv q s).im * (q s).im := by
    have e : (deriv q s * conj (q s)).re =
        (deriv q s).re * (q s).re + (deriv q s).im * (q s).im := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e] at hnn
    linarith
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  exact div_nonneg h' (Complex.normSq_nonneg _)

/-- Positivity with arbitrary multiplicities bounded by the orders of vanishing. -/
theorem zeroSum_le {ξ : ℂ → ℂ} (hξ : CriticalLineClass ξ) (F : Finset ℂ) (n : ℂ → ℕ)
    (hn : ∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt ξ ρ) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∑ ρ ∈ F, (n ρ : ℝ) * (1 / (s - ρ)).re ≤ (logDeriv ξ s).re := by
  have hnline : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2 := by
    intro ρ hρ h
    by_contra hre
    have h0 := (hξ.differentiable.analyticAt ρ).analyticOrderAt_eq_zero.2 (hξ.ne_zero ρ hre)
    have h1 := hn ρ hρ
    rw [h0] at h1
    exact h (by simpa using h1)
  obtain ⟨q, hq, hfac⟩ := exists_eq_zeroProd_mul F n hξ.differentiable hn
  have hqne : ∀ z : ℂ, z.re ≠ 1 / 2 → q z ≠ 0 := fun z hz h =>
    hξ.ne_zero z hz (by rw [hfac z, h, mul_zero])
  have hsym : ∀ z : ℂ, z.re ≠ 1 / 2 → ‖q (1 - conj z)‖ = ‖q z‖ :=
    fun z hz => norm_symm hξ hfac hnline z hz
  have hexp : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ c < (2 : ℝ), ∃ B : ℝ,
      (fun s : ℂ => q (s - δ) / q (s + δ))
        =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c) := by
    intro δ h0 h1
    obtain ⟨c, hc, B, hB⟩ := hξ.ratio_growth δ h0 h1
    refine ⟨c, hc, B, IsBigO.trans (IsBigO.of_bound (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) ?_) hB⟩
    filter_upwards [(eventually_cobounded_le_norm (2 + ∑ ρ ∈ F, ‖ρ‖)).filter_mono inf_le_left]
      with z hz
    exact ratio_le F n hfac h0 h1 hz
  have hreal : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖q ((x : ℂ) - δ) / q ((x : ℂ) + δ)‖ := by
    intro δ h0 h1
    obtain ⟨M, hM⟩ := hξ.ratio_real δ h0 h1
    rw [eventually_map] at hM
    refine ⟨(∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * M, ?_⟩
    rw [eventually_map]
    filter_upwards [hM, eventually_ge_atTop (2 + ∑ ρ ∈ F, ‖ρ‖)] with x hx hx2
    have hx3 : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx2.trans (le_abs_self x)
    exact (ratio_le F n hfac h0 h1 hx3).trans
      (mul_le_mul_of_nonneg_left hx (Finset.prod_nonneg fun _ _ => by positivity))
  have hmono : ∀ t : ℝ, 0 < t → t < 1 → ‖q s‖ ≤ ‖q (s + t)‖ := by
    intro t ht0 ht1
    have h := norm_le_shift hq hqne hsym (δ := t / 2) (by linarith)
      (hexp (t / 2) (by linarith) (by linarith)) (hreal (t / 2) (by linarith) (by linarith))
      (s := s + ((t / 2 : ℝ) : ℂ))
      (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    have e1 : s + ((t / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) = s := by ring
    have e2 : s + ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) = s + t := by push_cast; ring
    rwa [e1, e2] at h
  have hpos : 0 ≤ (logDeriv q s).re := re_logDeriv_nonneg hq hmono
  have hP : ∀ ρ ∈ F, (fun z : ℂ => (z - ρ) ^ n ρ) s ≠ 0 := by
    intro ρ hρ
    by_cases h0 : n ρ = 0
    · simp [h0]
    · have hsρ : s ≠ ρ := fun h => by
        rw [h, hnline ρ hρ h0] at hs
        exact lt_irrefl _ hs
      exact pow_ne_zero _ (sub_ne_zero.2 hsρ)
  have hξeq : ξ = (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) * q := by
    funext z
    rw [Pi.mul_apply, Finset.prod_apply]
    exact hfac z
  have hlog : logDeriv ξ s = ∑ ρ ∈ F, (n ρ : ℂ) * (1 / (s - ρ)) + logDeriv q s := by
    have hPd : DifferentiableAt ℂ (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) s :=
      DifferentiableAt.finsetProd fun ρ _ => by fun_prop
    have hPne : (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) s ≠ 0 := by
      rw [Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.2 hP
    rw [hξeq, logDeriv_mul s hPne (hqne s hs.ne') hPd (hq s),
      logDeriv_prod hP (fun ρ _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [logDeriv_fun_pow (f := fun z : ℂ => z - ρ) (by fun_prop), logDeriv_apply]
    simp
  rw [hlog, Complex.add_re, Complex.re_sum]
  have hterm : ∀ ρ ∈ F, ((n ρ : ℂ) * (1 / (s - ρ))).re = (n ρ : ℝ) * (1 / (s - ρ)).re := by
    intro ρ _
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hterm]
  linarith

end Bach.PositivityA

namespace Bach

/-- **Interface T3a** (Phragmén–Lindelöf positivity of zero sums). -/
theorem positivityThmA : PositivityThm := fun ξ hξ F _ hs =>
  PositivityA.zeroSum_le hξ F (fun ρ => analyticOrderNatAt ξ ρ)
    (fun _ _ => ENat.natCast_toNat_le_self _) hs

end Bach

#print axioms Bach.positivityThmA
