/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface T3b1: entire functions with sign-definite real part on both sides of a line

Main result: Bach.affineLemma : Bach.AffineLemma. An entire function G with Re G ≥ 0 on
Re s > 1/2 and Re G ≤ 0 on Re s < 1/2 is α (s - 1/2) + iβ with α ≥ 0, β real.

Steps (after the shift w = s - 1/2):
1. Affine.norm_mul_re_le_of_re_nonneg (Carathéodory/Harnack on a half-plane, via the Cayley
   transform and the Schwarz lemma): ‖F w‖ · Re w ≤ (‖F 1 + 1‖ + 1) (‖w‖ + 1)².
2. Affine.norm_le_linear: maximum modulus for H(v) (v² + R²) on ‖v‖ ≤ R gives linear growth.
3. Affine.exists_affine: linear growth implies affine (Liouville for polynomial growth).
4. The sign conditions pin down the coefficients (Affine.real_aux).
-/

noncomputable section

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Bach

namespace Affine

/-- The Cayley transform z ↦ (1 + z) / (1 - z) maps the unit disc into the right half-plane. -/
lemma cayley_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z) / (1 - z)).re := by
  have h1 : (1 - z) ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hz
    simp at hz
  have hn : 0 < normSq (1 - z) := normSq_pos.2 h1
  have hz2 : z.re * z.re + z.im * z.im < 1 := by
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [Complex.sq_norm, normSq_apply] at h2
  rw [Complex.div_re]
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
  rw [← add_div]
  apply div_pos _ hn
  nlinarith

/-- **Carathéodory/Harnack inequality on the right half-plane.** A holomorphic function with
non-negative real part on Re w > 0 satisfies ‖F w‖ · Re w ≤ (‖F 1 + 1‖ + 1) (‖w‖ + 1)². -/
theorem norm_mul_re_le_of_re_nonneg {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.re})
    (hre : ∀ w : ℂ, 0 < w.re → 0 ≤ (F w).re) (w : ℂ) (hw : 0 < w.re) :
    ‖F w‖ * w.re ≤ (‖F 1 + 1‖ + 1) * (‖w‖ + 1) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = F 1 + 1 := ⟨_, rfl⟩
  rw [← ha]
  have hare : 1 ≤ a.re := by
    have h := hre 1 (by simp)
    rw [ha, add_re, one_re]
    linarith
  have hden : ∀ v : ℂ, 0 < v.re → F v + 1 + conj a ≠ 0 := by
    intro v hv h
    have h' := congrArg Complex.re h
    simp only [add_re, one_re, conj_re, zero_re] at h'
    linarith [hre v hv]
  have hφd : DifferentiableOn ℂ (fun v : ℂ => (F v + 1 - a) / (F v + 1 + conj a))
      {v : ℂ | 0 < v.re} :=
    ((hF.add_const 1).sub_const a).div ((hF.add_const 1).add_const (conj a)) hden
  have hφle : ∀ v : ℂ, 0 < v.re → ‖(F v + 1 - a) / (F v + 1 + conj a)‖ ≤ 1 := by
    intro v hv
    have hpos : 0 < ‖F v + 1 + conj a‖ := norm_pos_iff.2 (hden v hv)
    rw [norm_div, div_le_one hpos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, conj_re, conj_im, add_zero]
    have h0 : 0 ≤ a.re * ((F v).re + 1) := mul_nonneg (by linarith) (by linarith [hre v hv])
    nlinarith
  have hmaps : MapsTo (fun z : ℂ => (1 + z) / (1 - z)) (ball (0 : ℂ) 1) {v : ℂ | 0 < v.re} := by
    intro z hz
    exact cayley_re_pos (by simpa using hz)
  have hcd : DifferentiableOn ℂ (fun z : ℂ => (1 + z) / (1 - z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hne : (1 - z) ≠ 0 := by
      intro h
      have hz' : ‖z‖ < 1 := by simpa using hz
      have hz1 : z = 1 := by linear_combination -h
      rw [hz1] at hz'
      simp at hz'
    have hnum : DifferentiableAt ℂ (fun z : ℂ => 1 + z) z := by fun_prop
    have hdn : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z := by fun_prop
    exact (hnum.div hdn hne).differentiableWithinAt
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z : ℂ =>
      (F ((1 + z) / (1 - z)) + 1 - a) / (F ((1 + z) / (1 - z)) + 1 + conj a) := ⟨_, rfl⟩
  have hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    rw [hψ]
    exact hφd.comp hcd hmaps
  have hψ0 : ψ 0 = 0 := by
    rw [hψ]
    simp [ha]
  have hψmaps : MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hψ]
    exact hφle _ (hmaps hz)
  -- the point z of the disc corresponding to w
  have hw1 : w + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at h'
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (w - 1) / (w + 1) := ⟨_, rfl⟩
  have hzw : (1 + z) / (1 - z) = w := by
    have e1 : 1 + z = 2 * w / (w + 1) := by
      rw [hz]; field_simp; ring
    have e2 : 1 - z = 2 / (w + 1) := by
      rw [hz]; field_simp; ring
    rw [e1, e2]
    field_simp
  have hwp : 0 < ‖w + 1‖ := norm_pos_iff.2 hw1
  have hsq : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, add_zero, sub_zero]
    ring
  have hr : ‖z‖ = ‖w - 1‖ / ‖w + 1‖ := by rw [hz, norm_div]
  have hzlt : ‖z‖ < 1 := by
    rw [hr, div_lt_one hwp]
    have h2 : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have hschwarz : ‖ψ z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hψd hψmaps hψ0 hzlt
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (F w + 1 - a) / (F w + 1 + conj a) := ⟨_, rfl⟩
  have hψz : ψ z = p := by
    rw [hψ, hp]
    show (F ((1 + z) / (1 - z)) + 1 - a) / (F ((1 + z) / (1 - z)) + 1 + conj a) = _
    rw [hzw]
  rw [hψz] at hschwarz
  have hrel : (F w + 1) * (1 - p) = a + conj a * p := by
    have hd := hden w hw
    rw [hp]
    field_simp
    ring
  have h1 : ‖F w + 1‖ * (1 - ‖z‖) ≤ 2 * ‖a‖ := by
    have h1p : 1 - ‖z‖ ≤ ‖1 - p‖ := by
      have h := norm_sub_norm_le (1 : ℂ) p
      rw [norm_one] at h
      linarith
    calc ‖F w + 1‖ * (1 - ‖z‖) ≤ ‖F w + 1‖ * ‖1 - p‖ := by gcongr
      _ = ‖a + conj a * p‖ := by rw [← norm_mul, hrel]
      _ ≤ ‖a‖ + ‖conj a * p‖ := norm_add_le _ _
      _ = ‖a‖ + ‖a‖ * ‖p‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ ‖a‖ + ‖a‖ * 1 := by
          gcongr
          linarith
      _ = 2 * ‖a‖ := by ring
  have h3 : ‖F w + 1‖ * (1 - ‖z‖ ^ 2) ≤ 4 * ‖a‖ := by
    have h : ‖F w + 1‖ * (1 - ‖z‖) * (1 + ‖z‖) ≤ 2 * ‖a‖ * 2 :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    calc ‖F w + 1‖ * (1 - ‖z‖ ^ 2) = ‖F w + 1‖ * (1 - ‖z‖) * (1 + ‖z‖) := by ring
      _ ≤ 2 * ‖a‖ * 2 := h
      _ = 4 * ‖a‖ := by ring
  have h2 : ‖F w + 1‖ * (4 * w.re) ≤ 4 * ‖a‖ * ‖w + 1‖ ^ 2 := by
    have hz2 : ‖z‖ ^ 2 * ‖w + 1‖ ^ 2 = ‖w - 1‖ ^ 2 := by
      rw [hr]; field_simp
    calc ‖F w + 1‖ * (4 * w.re) = ‖F w + 1‖ * (1 - ‖z‖ ^ 2) * ‖w + 1‖ ^ 2 := by
          rw [← hsq, ← hz2]; ring
      _ ≤ 4 * ‖a‖ * ‖w + 1‖ ^ 2 := by gcongr
  have hw1' : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  have hFw : ‖F w‖ ≤ ‖F w + 1‖ + 1 := by
    have h := norm_sub_le (F w + 1) 1
    rw [add_sub_cancel_right, norm_one] at h
    exact h
  have hrew : w.re ≤ (‖w‖ + 1) ^ 2 := by
    have h := Complex.re_le_norm w
    nlinarith [norm_nonneg w]
  have h4 : ‖F w + 1‖ * w.re ≤ ‖a‖ * (‖w‖ + 1) ^ 2 := by
    have h5 : ‖w + 1‖ ^ 2 ≤ (‖w‖ + 1) ^ 2 := by gcongr
    have h6 : 4 * ‖a‖ * ‖w + 1‖ ^ 2 ≤ 4 * ‖a‖ * (‖w‖ + 1) ^ 2 := by gcongr
    linarith
  calc ‖F w‖ * w.re ≤ (‖F w + 1‖ + 1) * w.re := by gcongr
    _ = ‖F w + 1‖ * w.re + w.re := by ring
    _ ≤ ‖a‖ * (‖w‖ + 1) ^ 2 + (‖w‖ + 1) ^ 2 := by linarith
    _ = (‖a‖ + 1) * (‖w‖ + 1) ^ 2 := by ring

/-- If ‖H w‖ · |Re w| ≤ C (‖w‖ + 1)² for an entire function H, then H has linear growth. -/
theorem norm_le_linear {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w : ℂ, ‖H w‖ * |w.re| ≤ C * (‖w‖ + 1) ^ 2) (w : ℂ) :
    ‖H w‖ ≤ 12 * C * (‖w‖ + 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖w‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg w
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * t + 2 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; positivity
  have hKd : Differentiable ℂ (fun v : ℂ => H v * (v ^ 2 + (R : ℂ) ^ 2)) :=
    hH.mul ((differentiable_id.pow 2).add_const _)
  have hsphere : ∀ v ∈ frontier (ball (0 : ℂ) R),
      ‖H v * (v ^ 2 + (R : ℂ) ^ 2)‖ ≤ 2 * R * (C * (R + 1) ^ 2) := by
    intro v hv
    rw [frontier_ball _ hRpos.ne', mem_sphere_zero_iff_norm] at hv
    have e : v ^ 2 + (R : ℂ) ^ 2 = v * ((2 * v.re : ℝ) : ℂ) := by
      have h : (R : ℂ) ^ 2 = v * conj v := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
        push_cast
        ring
      rw [h, ← Complex.add_conj]
      ring
    rw [e, norm_mul, norm_mul, hv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    have h := hb v
    rw [hv] at h
    calc ‖H v‖ * (R * (2 * |v.re|)) = 2 * R * (‖H v‖ * |v.re|) := by ring
      _ ≤ 2 * R * (C * (R + 1) ^ 2) := by gcongr
  have hwcl : w ∈ closure (ball (0 : ℂ) R) := by
    rw [closure_ball _ hRpos.ne', mem_closedBall_zero_iff, ← ht, hR]
    linarith
  have hKw : ‖H w * (w ^ 2 + (R : ℂ) ^ 2)‖ ≤ 2 * R * (C * (R + 1) ^ 2) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hKd.diffContOnCl hsphere hwcl
  have hlow : R ^ 2 - t ^ 2 ≤ ‖w ^ 2 + (R : ℂ) ^ 2‖ := by
    have h := norm_sub_le (w ^ 2 + (R : ℂ) ^ 2) (w ^ 2)
    have e1 : w ^ 2 + (R : ℂ) ^ 2 - w ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_pow,
      ← ht] at h
    linarith
  have hD : 0 < R ^ 2 - t ^ 2 := by
    rw [hR]
    nlinarith
  have hmain : ‖H w‖ * (R ^ 2 - t ^ 2) ≤ 12 * C * (t + 1) * (R ^ 2 - t ^ 2) := by
    calc ‖H w‖ * (R ^ 2 - t ^ 2) ≤ ‖H w‖ * ‖w ^ 2 + (R : ℂ) ^ 2‖ := by gcongr
      _ = ‖H w * (w ^ 2 + (R : ℂ) ^ 2)‖ := (norm_mul _ _).symm
      _ ≤ 2 * R * (C * (R + 1) ^ 2) := hKw
      _ ≤ 12 * C * (t + 1) * (R ^ 2 - t ^ 2) := by
          rw [hR]
          have h : 0 ≤ C * (t + 1) * (5 * t ^ 2 + 12 * t + 3) := by positivity
          nlinarith
  rw [← ht]
  exact le_of_mul_le_mul_right hmain hD

/-- An entire function of linear growth is affine. -/
theorem exists_affine {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C : ℝ}
    (hb : ∀ w : ℂ, ‖H w‖ ≤ C * (‖w‖ + 1)) : ∃ c α : ℂ, ∀ w : ℂ, H w = c + α * w := by
  have hC : 0 ≤ C := by
    have h := hb 0
    rw [norm_zero, zero_add, mul_one] at h
    exact (norm_nonneg _).trans h
  have hO : H =O[Bornology.cobounded ℂ] (fun w : ℂ => w ^ 1) := by
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    rw [pow_one]
    calc ‖H w‖ ≤ C * (‖w‖ + 1) := hb w
      _ ≤ C * (‖w‖ + ‖w‖) := by gcongr
      _ = 2 * C * ‖w‖ := by ring
  obtain ⟨p, hp, hHp⟩ := hH.exists_eq_polynomial_eval_of_isBigO_pow hO
  refine ⟨p.coeff 0, p.coeff 1, fun w => ?_⟩
  rw [hHp]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Elementary: p + q x ≥ 0 and p - q x ≤ 0 for all x > 0 force p = 0 and q ≥ 0. -/
lemma real_aux {p q : ℝ} (h1 : ∀ x : ℝ, 0 < x → 0 ≤ p + q * x)
    (h2 : ∀ x : ℝ, 0 < x → p - q * x ≤ 0) : p = 0 ∧ 0 ≤ q := by
  have hq : 0 ≤ q := by linarith [h1 1 one_pos, h2 1 one_pos]
  refine ⟨?_, hq⟩
  rcases hq.eq_or_lt with hq0 | hq0
  · have a := h1 1 one_pos
    have b := h2 1 one_pos
    rw [← hq0] at a b
    linarith
  · by_contra hp
    rcases lt_or_gt_of_ne hp with hp | hp
    · have h := h1 (-p / (2 * q)) (div_pos (by linarith) (by linarith))
      have e : q * (-p / (2 * q)) = -p / 2 := by field_simp
      rw [e] at h
      linarith
    · have h := h2 (p / (2 * q)) (div_pos hp (by linarith))
      have e : q * (p / (2 * q)) = p / 2 := by field_simp
      rw [e] at h
      linarith

lemma half_re : ((1 : ℂ) / 2).re = 1 / 2 := by simp

end Affine

open _root_.Bach.Affine in
/-- **Interface T3b1.** An entire function whose real part is ≥ 0 to the right of the critical
line and ≤ 0 to the left of it is α (s - 1/2) + iβ with α ≥ 0. -/
theorem affineLemma : AffineLemma := by
  intro G hG hpos hneg
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, H = fun w : ℂ => G (w + 1 / 2) := ⟨_, rfl⟩
  have hHapp : ∀ w : ℂ, H w = G (w + 1 / 2) := fun w => by rw [hHdef]
  have hH : Differentiable ℂ H := by
    rw [hHdef]
    exact hG.comp (differentiable_id.add_const _)
  have hHpos : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re := fun w hw => by
    rw [hHapp]
    exact hpos _ (by rw [add_re, half_re]; linarith)
  have hHneg : ∀ w : ℂ, w.re < 0 → (H w).re ≤ 0 := fun w hw => by
    rw [hHapp]
    exact hneg _ (by rw [add_re, half_re]; linarith)
  have hR := norm_mul_re_le_of_re_nonneg (F := H) hH.differentiableOn hHpos
  have hL : ∀ w : ℂ, 0 < w.re →
      ‖H (-w)‖ * w.re ≤ (‖-H (-1) + 1‖ + 1) * (‖w‖ + 1) ^ 2 := by
    intro w hw
    have h := norm_mul_re_le_of_re_nonneg (F := fun w : ℂ => -H (-w))
      ((hH.comp differentiable_neg).neg.differentiableOn) (fun v hv => by
        have h' := hHneg (-v) (by rw [neg_re]; linarith)
        show 0 ≤ (-H (-v)).re
        rw [neg_re]
        linarith) w hw
    simpa only [norm_neg] using h
  have hb : ∀ w : ℂ, ‖H w‖ * |w.re| ≤
      ((‖H 1 + 1‖ + 1) + (‖-H (-1) + 1‖ + 1)) * (‖w‖ + 1) ^ 2 := by
    intro w
    have hsq : 0 ≤ (‖w‖ + 1) ^ 2 := by positivity
    have hC₁ : 0 ≤ ‖H 1 + 1‖ + 1 := by positivity
    have hC₂ : 0 ≤ ‖-H (-1) + 1‖ + 1 := by positivity
    rcases lt_trichotomy w.re 0 with h | h | h
    · have h' := hL (-w) (by rw [neg_re]; linarith)
      rw [neg_neg, norm_neg, neg_re] at h'
      rw [abs_of_neg h]
      nlinarith [mul_nonneg hC₁ hsq]
    · rw [h, abs_zero, mul_zero]
      positivity
    · rw [abs_of_pos h]
      nlinarith [mul_nonneg hC₂ hsq, hR w h]
  have hlin := fun w : ℂ => norm_le_linear hH (by positivity) hb w
  obtain ⟨c, α, hcα⟩ := exists_affine hH hlin
  have key : ∀ t : ℝ, c.re - α.im * t = 0 ∧ 0 ≤ α.re := by
    intro t
    apply real_aux
    · intro x hx
      have h := hHpos ⟨x, t⟩ hx
      rw [hcα, add_re, mul_re] at h
      linarith
    · intro x hx
      have h := hHneg ⟨-x, t⟩ (by show -x < 0; linarith)
      rw [hcα, add_re, mul_re] at h
      linarith
  have hc : c.re = 0 := by
    have h := (key 0).1
    rw [mul_zero, sub_zero] at h
    exact h
  have hα : α.im = 0 := by
    have h := (key 1).1
    rw [hc, mul_one, zero_sub, neg_eq_zero] at h
    exact h
  refine ⟨α.re, c.im, (key 0).2, fun s => ?_⟩
  have hGs : G s = H (s - 1 / 2) := by
    rw [hHapp, sub_add_cancel]
  rw [hGs, hcα]
  apply Complex.ext
  · simp [hc, hα]
  · simp [hα]
    ring

end Bach

#print axioms Bach.affineLemma
