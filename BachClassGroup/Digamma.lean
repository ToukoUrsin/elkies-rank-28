/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# T6b: a digamma inequality

`Re (Γ_ℝ'/Γ_ℝ)(3/2) ≤ -(log π + γ)/2`.

Since `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`, we have `logDeriv Γ_ℝ (3/2) = -(log π)/2 + ψ(3/4)/2`, and
`ψ(3/4) ≤ ψ(1) = -γ` because `log Γ` is convex on `(0, ∞)`.
-/

namespace Bach

/-- `Γ'/Γ (3/4) ≤ -γ` for the real Gamma function: `log Γ` is convex, so its derivative is
monotone on `(0, ∞)`, and `Γ'(1)/Γ(1) = -γ`. -/
theorem real_digamma_three_quarters_le :
    deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) ≤ -Real.eulerMascheroniConstant := by
  have hG : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ Real.Gamma x := fun x hx =>
    Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith)
  have hL : ∀ x : ℝ, 0 < x → HasDerivAt (Real.log ∘ Real.Gamma)
      (deriv Real.Gamma x / Real.Gamma x) x := fun x hx =>
    (hG x hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  have hmono : MonotoneOn (deriv (Real.log ∘ Real.Gamma)) (Set.Ioi 0) :=
    Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx => (hL x hx).differentiableAt
  have h := hmono (a := 3 / 4) (b := 1) (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi])
    (by norm_num)
  rw [(hL _ (by norm_num)).deriv, (hL _ one_pos).deriv, Real.Gamma_one, div_one,
    Real.hasDerivAt_Gamma_one.deriv] at h
  exact h

/-- A complex-differentiable function which is real on the real axis has, at a real point, the
derivative of its restriction to `ℝ`. -/
theorem hasDerivAt_complex_of_real {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
    (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ s : ℝ, f ↑s = ↑(g s)) :
    HasDerivAt f ↑g' s := by
  refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
  rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
  exact hg.ofReal_comp.deriv

theorem ofReal_ne_neg_natCast {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- The complex digamma function at `3/4` is the real number `Γ'(3/4)/Γ(3/4)`. -/
theorem digamma_three_quarters :
    Complex.digamma (3 / 4 : ℂ) = ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, ((3 / 4 : ℝ) : ℂ) ≠ -(m : ℂ) := ofReal_ne_neg_natCast (by norm_num)
  have hd : DifferentiableAt ℂ Complex.Gamma ((3 / 4 : ℝ) : ℂ) :=
    Complex.differentiableAt_Gamma _ hne
  have hr : DifferentiableAt ℝ Real.Gamma (3 / 4) :=
    Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith)
  have h := hasDerivAt_complex_of_real hd hr.hasDerivAt Complex.Gamma_ofReal
  have e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.digamma_def, logDeriv_apply, h.deriv, Complex.Gamma_ofReal, ← Complex.ofReal_div]

theorem three_quarters_ne_neg_natCast (m : ℕ) : (3 / 4 : ℂ) ≠ -(m : ℂ) := by
  have e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact ofReal_ne_neg_natCast (by norm_num) m

/-- `(π^{-s/2})'/π^{-s/2} = -(log π)/2`. -/
theorem logDeriv_pi_cpow (s : ℂ) :
    logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Complex.log Real.pi) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_neg s).div_const 2).const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hpi h.1
  rw [logDeriv_apply, h1.deriv]
  field_simp

theorem differentiableAt_pi_cpow (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_neg s).div_const 2).const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
  exact h1.differentiableAt

theorem differentiableAt_Gamma_half {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
  have h2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  exact DifferentiableAt.comp (g := Complex.Gamma) (f := fun z : ℂ => z / 2) s
    (Complex.differentiableAt_Gamma _ h) h2

theorem logDeriv_Gamma_half {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2) * Complex.digamma (s / 2) :=
  ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma h

/-- `Γ_ℝ'/Γ_ℝ (s) = -(log π)/2 + ψ(s/2)/2` away from the poles of `Γ(s/2)`. -/
theorem logDeriv_Gammaℝ_eq {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s =
      -(Complex.log Real.pi) / 2 + (1 / 2) * Complex.digamma (s / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hpi h.1
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h
  have hmul : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2)) s hpow hG (differentiableAt_pi_cpow s)
      (differentiableAt_Gamma_half h)
  have hfun : Complex.Gammaℝ =
      fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := funext Complex.Gammaℝ_def
  rw [hfun, hmul, logDeriv_pi_cpow, logDeriv_Gamma_half h]

/-- `Γ_ℝ'/Γ_ℝ (3/2) = -(log π)/2 + ψ(3/4)/2`. -/
theorem logDeriv_Gammaℝ_three_halves :
    logDeriv Complex.Gammaℝ (3 / 2 : ℂ) =
      -(Complex.log Real.pi) / 2 + (1 / 2) * Complex.digamma (3 / 4) := by
  have e : (3 / 2 : ℂ) / 2 = 3 / 4 := by norm_num
  have h : ∀ m : ℕ, (3 / 2 : ℂ) / 2 ≠ -(m : ℂ) := by
    rw [e]; exact three_quarters_ne_neg_natCast
  rw [logDeriv_Gammaℝ_eq h, e]

/-- **T6b**: `Re (Γ_ℝ'/Γ_ℝ)(3/2) ≤ -(log π + γ)/2`. -/
theorem digammaBound : DigammaBound := by
  unfold DigammaBound
  rw [logDeriv_Gammaℝ_three_halves, digamma_three_quarters, ← Complex.ofReal_log Real.pi_pos.le]
  have hre : (-((Real.log Real.pi : ℝ) : ℂ) / 2 +
      (1 / 2) * ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ)).re =
      -(Real.log Real.pi) / 2 + (1 / 2) * (deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4)) := by
    have : (-((Real.log Real.pi : ℝ) : ℂ) / 2 +
        (1 / 2) * ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ)) =
        ((-(Real.log Real.pi) / 2 +
          (1 / 2) * (deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have := real_digamma_three_quarters_le
  linarith

end Bach

#print axioms Bach.digammaBound
