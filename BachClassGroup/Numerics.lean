/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Interface C: the final numerical step

Bach's inequality at `x = 6 log² |d_K|` is impossible once `|d_K| > 144`.
-/

noncomputable section

open NumberField DedekindZetaZeroFree

namespace Bach

/-- `e⁴ < 144`. -/
lemma exp_four_lt : Real.exp 4 < 144 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := pow_le_pow_left₀ h0 h1.le 4
    _ < 144 := by norm_num

/-- `log π > 1.1`. -/
lemma log_pi_gt : (1.1 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h11 : Real.exp (1.1 : ℝ) ^ 10 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (1.1 : ℝ) ^ 10 < Real.pi ^ 10 := by
    rw [h11]
    calc Real.exp 1 ^ 11 ≤ 2.72 ^ 11 := pow_le_pow_left₀ h0 h1.le 11
      _ < 3.14 ^ 10 := by norm_num
      _ ≤ Real.pi ^ 10 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 10
  exact lt_of_pow_lt_pow_left₀ 10 Real.pi_pos.le hlt

/-- `log y ≤ 0.37 y` for `y > 0` (from `log y ≤ y / e`). -/
lemma log_le_mul (y : ℝ) (hy : 0 < y) : Real.log y ≤ 0.37 * y := by
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hy hepos)
  rw [Real.log_div hy.ne' hepos.ne', Real.log_exp] at h
  have h2 : y / Real.exp 1 ≤ 0.37 * y := by
    rw [div_le_iff₀ hepos]
    nlinarith
  linarith

/-- The purely real-variable core of the numerical step. -/
theorem numeric_core (L n c : ℝ) (hL : 4 ≤ L) (hn : 2 ≤ n) (hc : 1.6 ≤ c) :
    ¬ (4 / 9 * (6 * L ^ 2) ≤ 4 / 9 / Real.sqrt (6 * L ^ 2) +
        (Real.sqrt (6 * L ^ 2) + 1 / Real.sqrt (6 * L ^ 2)) * (L - n * c + 8 / 3) +
        Real.log (6 * L ^ 2) / Real.sqrt (6 * L ^ 2) * (L + 16 / 3)) := by
  intro hB
  have hx : (0 : ℝ) < 6 * L ^ 2 := by positivity
  set s := Real.sqrt (6 * L ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hss : s * s = 6 * L ^ 2 := Real.mul_self_sqrt hx.le
  -- bounds on s
  have hs_up : s ≤ 2.45 * L := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.45 * L by linarith) hs0]
  have hs_lo : 2.44 * L ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.44 * L by linarith) hs0]
  have hs976 : (9.76 : ℝ) ≤ s := by linarith
  have ht : 1 / s ≤ 0.103 := by
    rw [div_le_iff₀ hs0]; nlinarith
  have ht0 : 0 < 1 / s := by positivity
  have h3 : 4 / 9 / s ≤ 0.05 := by
    rw [div_le_iff₀ hs0]; nlinarith
  -- the bracket
  have hnc : 3.2 ≤ n * c := by nlinarith
  have h1 : (s + 1 / s) * (L - n * c + 8 / 3) ≤ (s + 1 / s) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (s + 1 / s) * (L - 1 / 2) ≤ (2.45 * L + 0.103) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the logarithmic term
  have hlog : Real.log (6 * L ^ 2) = 2 * Real.log s := by
    rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
  have hq : Real.log (6 * L ^ 2) / s ≤ 0.74 := by
    rw [div_le_iff₀ hs0, hlog]
    have := log_le_mul s hs0
    linarith
  have h2 : Real.log (6 * L ^ 2) / s * (L + 16 / 3) ≤ 0.74 * (L + 16 / 3) :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 4 by linarith) (show (0 : ℝ) ≤ L by linarith)]

variable (K : Type) [Field K] [NumberField K]

/-- **Interface C**: Bach's inequality excludes a bad character at `x = 6 log² |d_K|` once
`|d_K| > 144`. -/
theorem noBadChar : NoBadChar K := by
  intro hBach _ hn hD χ hχ hnp htriv
  have hL : 4 ≤ Real.log (absDiscr K) := by
    have hpos : (0 : ℝ) < absDiscr K := by linarith
    have : (4 : ℝ) < Real.log (absDiscr K) := by
      rw [Real.lt_log_iff_exp_lt hpos]
      exact lt_trans exp_four_lt hD
    exact this.le
  have hx1 : (1 : ℝ) ≤ 6 * Real.log (absDiscr K) ^ 2 := by nlinarith
  have hB := hBach χ hχ hnp _ hx1 htriv
  have hn' : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hn
  have hc : (1.6 : ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
    have := log_pi_gt
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  exact numeric_core _ _ _ hL hn' hc hB

end Bach

#print axioms Bach.noBadChar
