/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.PartialFractionsA.Local

/-!
# Partial fractions (T3bA), part 2: symmetry, signs and the vanishing of the linear term
-/

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach.PFA

variable {ξ : ℂ → ℂ}

lemma rr_re (ρ : ℂ) : (rr ρ).re = 0 := by simp [rr]

lemma conj_rr (ρ : ℂ) : conj (rr ρ) = -rr ρ := by simp [rr]

lemma term_re (z ρ : ℂ) :
    (term ξ z ρ).re = (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
  rw [term, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, rr_re, sub_zero]

lemma hasSum_re_Phi (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z : ℂ) :
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re) (Phi ξ z).re := by
  have h := Complex.hasSum_re (term_summable hξ hpos z).hasSum
  have e : (fun ρ => (term ξ z ρ).re) =
      fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
    ext ρ
    exact term_re z ρ
  rw [e] at h
  exact h

lemma term_re_nonneg (hξ : CriticalLineClass ξ) {z : ℂ} (hz : 1 / 2 < z.re) (ρ : ℂ) :
    0 ≤ (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg hz (re_of_order_ne_zero hξ h))

/-! ### The functional equation -/

lemma conj_term (hξ : CriticalLineClass ξ) (z ρ : ℂ) :
    conj (term ξ (1 - conj z) ρ) = -term ξ z ρ := by
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [term, h]
  · have hρ := re_of_order_ne_zero hξ h
    have hc : conj ρ = 1 - ρ := by
      apply Complex.ext
      · simp [hρ]; norm_num
      · simp
    have h1 : conj (1 / (1 - conj z - ρ)) = -(1 / (z - ρ)) := by
      rw [map_div₀, map_one, map_sub, map_sub, map_one, Complex.conj_conj, hc]
      have h2 : (1 - z - (1 - ρ)) = -(z - ρ) := by ring
      rw [h2, div_neg]
    rw [term, term, map_mul, map_sub, h1, conj_rr, Complex.conj_natCast]
    ring

lemma conj_Phi (hξ : CriticalLineClass ξ) (z : ℂ) : conj (Phi ξ (1 - conj z)) = -Phi ξ z := by
  unfold Phi
  rw [Complex.conj_tsum, ← tsum_neg]
  exact tsum_congr (fun ρ => conj_term hξ z ρ)

lemma conj_logDeriv (hξ : CriticalLineClass ξ) (z : ℂ) :
    conj (logDeriv ξ (1 - conj z)) = -logDeriv ξ z := by
  obtain ⟨W, hW, hfe⟩ := hξ.functional_equation
  have hW0 : W ≠ 0 := by
    intro h
    rw [h, norm_zero] at hW
    exact zero_ne_one hW
  have h1 : HasDerivAt (fun s : ℂ => ξ (1 - s)) (-(deriv ξ (1 - conj z))) (conj z) :=
    HasDerivAt.comp_const_sub 1 (conj z) (hξ.differentiable (1 - conj z)).hasDerivAt
  have h2 := h1.conj_conj
  rw [Complex.conj_conj] at h2
  have h3 : HasDerivAt (fun s => W * ξ s) (W * deriv ξ z) z :=
    (hξ.differentiable z).hasDerivAt.const_mul W
  have h4 : (conj ∘ (fun s : ℂ => ξ (1 - s)) ∘ conj) = fun s => W * ξ s := by
    ext s
    simp only [Function.comp_apply]
    exact hfe s
  rw [h4] at h2
  have h5 : conj (-(deriv ξ (1 - conj z))) = W * deriv ξ z := h2.unique h3
  have h6 : conj (deriv ξ (1 - conj z)) = -(W * deriv ξ z) := by
    rw [← h5, map_neg, neg_neg]
  rw [logDeriv_apply, logDeriv_apply, map_div₀, hfe z, h6, neg_div, mul_div_mul_left _ _ hW0]

lemma HH_symm (hξ : CriticalLineClass ξ) (z : ℂ) : conj (HH ξ (1 - conj z)) = -HH ξ z := by
  simp only [HH, map_sub, conj_logDeriv hξ, conj_Phi hξ]
  ring

/-! ### Signs -/

lemma re_HH_nonneg (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : 1 / 2 < z.re) : 0 ≤ (HH ξ z).re := by
  have h1 := hasSum_re_Phi hξ hpos z
  have h2 : (Phi ξ z).re ≤ (logDeriv ξ z).re := hasSum_le_of_sum_le h1 (fun F => hpos F z hz)
  simp only [HH, Complex.sub_re]
  linarith

lemma re_HH_nonpos (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : z.re < 1 / 2) : (HH ξ z).re ≤ 0 := by
  have h1 : 1 / 2 < (1 - conj z).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have h2 := re_HH_nonneg hξ hpos h1
  have h3 := congrArg Complex.re (HH_symm hξ z)
  rw [Complex.conj_re, Complex.neg_re] at h3
  linarith

lemma re_GG_nonneg (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : 1 / 2 < z.re) : 0 ≤ (GG ξ z).re := by
  rw [GG_eq hξ hpos (hξ.ne_zero z hz.ne')]
  exact re_HH_nonneg hξ hpos hz

lemma re_GG_nonpos (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : z.re < 1 / 2) : (GG ξ z).re ≤ 0 := by
  rw [GG_eq hξ hpos (hξ.ne_zero z hz.ne)]
  exact re_HH_nonpos hξ hpos hz

/-! ### The linear term vanishes -/

lemma re_mul_conj (z w : ℂ) (hw : w ≠ 0) : (z * conj w).re = ‖w‖ ^ 2 * (z / w).re := by
  have h : z * conj w = (z / w) * ((Complex.normSq w : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    field_simp
  rw [h, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
  ring

/-- Auxiliary monotone function for the growth argument. -/
def auxf (ξ : ℂ → ℂ) (α : ℝ) (t : ℝ) : ℝ :=
  ‖ξ (t : ℂ)‖ ^ 2 * Real.exp (-(α * (t - 1 / 2) ^ 2))

lemma auxf_hasDerivAt (hξ : CriticalLineClass ξ) (α t : ℝ) : HasDerivAt (auxf ξ α)
    (2 * (deriv ξ t * conj (ξ t)).re * Real.exp (-(α * (t - 1 / 2) ^ 2)) +
      ‖ξ (t : ℂ)‖ ^ 2 * (Real.exp (-(α * (t - 1 / 2) ^ 2)) * (-(α * (2 * (t - 1 / 2)))))) t := by
  have h1 : HasDerivAt (fun y : ℝ => ξ (y : ℂ)) (deriv ξ t) t :=
    (hξ.differentiable (t : ℂ)).hasDerivAt.comp_ofReal
  have h2 := h1.norm_sq
  rw [Complex.inner] at h2
  have h : HasDerivAt (fun y : ℝ => -(α * ((y - 1 / 2) * (y - 1 / 2))))
      (-(α * (1 * (t - 1 / 2) + (t - 1 / 2) * 1))) t :=
    ((((hasDerivAt_id' t).sub_const (1 / 2)).mul ((hasDerivAt_id' t).sub_const (1 / 2))).const_mul
      α).neg
  have e1 : (fun y : ℝ => -(α * (y - 1 / 2) ^ 2)) =
      fun y : ℝ => -(α * ((y - 1 / 2) * (y - 1 / 2))) := by
    ext y
    ring
  have e2 : -(α * (2 * (t - 1 / 2))) = -(α * (1 * (t - 1 / 2) + (t - 1 / 2) * 1)) := by ring
  have h3 : HasDerivAt (fun y : ℝ => -(α * (y - 1 / 2) ^ 2)) (-(α * (2 * (t - 1 / 2)))) t := by
    rw [e1, e2]
    exact h
  show HasDerivAt (fun t : ℝ => ‖ξ (t : ℂ)‖ ^ 2 * Real.exp (-(α * (t - 1 / 2) ^ 2))) _ t
  exact h2.mul h3.exp

lemma alpha_zero (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {α β : ℝ} (hα : 0 ≤ α)
    (hG : ∀ s : ℂ, GG ξ s = α * (s - 1 / 2) + β * I) : α = 0 := by
  by_contra hne
  have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
  obtain ⟨C, k, hgrow⟩ := hξ.growth_real
  have hlog : ∀ t : ℝ, 1 / 2 < t → α * (t - 1 / 2) ≤ (logDeriv ξ (t : ℂ)).re := by
    intro t ht
    have hz : 1 / 2 < ((t : ℂ)).re := by rw [Complex.ofReal_re]; exact ht
    have hξt : ξ t ≠ 0 := hξ.ne_zero _ hz.ne'
    have h1 : GG ξ t = HH ξ t := GG_eq hξ hpos hξt
    have h2 : 0 ≤ (Phi ξ t).re :=
      HasSum.nonneg (fun ρ => term_re_nonneg hξ hz ρ) (hasSum_re_Phi hξ hpos t)
    have hcast : ((t : ℂ) - 1 / 2) = ((t - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : logDeriv ξ t = (α : ℂ) * ((t - 1 / 2 : ℝ) : ℂ) + β * I + Phi ξ t := by
      rw [← hcast, ← hG, h1, HH]
      ring
    have h4 : (logDeriv ξ t).re = α * (t - 1 / 2) + (Phi ξ t).re := by
      rw [h3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    linarith
  have hmono : MonotoneOn (auxf ξ α) (Set.Ioi (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t _ => (auxf_hasDerivAt hξ α t).continuousAt.continuousWithinAt)
      (fun t _ => (auxf_hasDerivAt hξ α t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rw [(auxf_hasDerivAt hξ α t).deriv]
    have hz : (1 / 2 : ℝ) < ((t : ℂ)).re := by rw [Complex.ofReal_re]; exact ht
    have hξt : ξ t ≠ 0 := hξ.ne_zero _ hz.ne'
    have hX : (deriv ξ t * conj (ξ t)).re = ‖ξ t‖ ^ 2 * (logDeriv ξ t).re := by
      rw [logDeriv_apply]
      exact re_mul_conj _ _ hξt
    rw [hX]
    have hl := hlog t ht
    have hN : 0 ≤ ‖ξ (t : ℂ)‖ ^ 2 := by positivity
    have he := Real.exp_pos (-(α * (t - 1 / 2) ^ 2))
    have hrw : 2 * (‖ξ t‖ ^ 2 * (logDeriv ξ t).re) * Real.exp (-(α * (t - 1 / 2) ^ 2)) +
        ‖ξ t‖ ^ 2 * (Real.exp (-(α * (t - 1 / 2) ^ 2)) * (-(α * (2 * (t - 1 / 2))))) =
        2 * Real.exp (-(α * (t - 1 / 2) ^ 2)) *
          (‖ξ t‖ ^ 2 * ((logDeriv ξ t).re - α * (t - 1 / 2))) := by ring
    rw [hrw]
    exact mul_nonneg (by positivity) (mul_nonneg hN (by linarith))
  have hineq : ∀ σ : ℝ, 2 ≤ σ → 1 ≤ C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ)) := by
    intro σ hσ
    have hm := hmono (show σ ∈ Set.Ioi (1 / 2 : ℝ) from by simp only [Set.mem_Ioi]; linarith)
      (show σ + 2 ∈ Set.Ioi (1 / 2 : ℝ) from by simp only [Set.mem_Ioi]; linarith) (by linarith)
    have hg := hgrow σ hσ
    have hz : (1 / 2 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    have hξσ : ξ σ ≠ 0 := hξ.ne_zero _ hz.ne'
    have hN : 0 < ‖ξ (σ : ℂ)‖ := norm_pos_iff.2 hξσ
    have hcast : ((σ + 2 : ℝ) : ℂ) = (σ : ℂ) + 2 := by push_cast; ring
    unfold auxf at hm
    rw [hcast] at hm
    have hsq : ‖ξ ((σ : ℂ) + 2)‖ ^ 2 ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hexp : Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) =
        Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ)) * Real.exp (-(2 * α)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (-(2 * α)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hE : 0 < Real.exp (-(α * (σ - 1 / 2) ^ 2)) := Real.exp_pos _
    have hE4 : 0 < Real.exp (-(4 * α * σ)) := Real.exp_pos _
    have h1 : ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2)) ≤
        (C * σ ^ k * ‖ξ σ‖) ^ 2 *
          (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) := by
      calc ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))
          ≤ ‖ξ ((σ : ℂ) + 2)‖ ^ 2 * Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) := hm
        _ ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 * Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = (C * σ ^ k * ‖ξ σ‖) ^ 2 *
              (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) *
              Real.exp (-(2 * α)) := by rw [hexp]; ring
        _ ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 *
              (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) * 1 :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = _ := mul_one _
    have hpos' : 0 < ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2)) := by positivity
    have h2 : (C * σ ^ k * ‖ξ σ‖) ^ 2 *
          (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) =
        (C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ))) *
          (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) := by ring
    rw [h2] at h1
    by_contra hlt
    have hlt' := not_le.1 hlt
    have h3 : (C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ))) *
          (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) <
        1 * (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) :=
      mul_lt_mul_of_pos_right hlt' hpos'
    linarith
  have htend : Tendsto (fun σ : ℝ => C ^ 2 / (4 * α) ^ (2 * k) *
      ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ)))) atTop
      (𝓝 (C ^ 2 / (4 * α) ^ (2 * k) * 0)) := by
    refine Tendsto.const_mul _ ?_
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop (by positivity))
  rw [mul_zero] at htend
  have hev : ∀ᶠ σ : ℝ in atTop, C ^ 2 / (4 * α) ^ (2 * k) *
      ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ))) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨σ, hσ1, hσ2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  have h := hineq σ hσ2
  have h4 : (4 * α) ^ (2 * k) ≠ 0 := by positivity
  have heq : C ^ 2 / (4 * α) ^ (2 * k) * ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ))) =
      C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ)) := by
    rw [mul_pow (4 * α) σ]
    field_simp
  linarith

end Bach.PFA
