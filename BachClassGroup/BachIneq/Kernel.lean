/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import BachClassGroup.Interfaces

/-!
# Kernel computations for Bach's inequality (kernel parameter `a = 1/2`)

Pure complex analysis: real parts of the kernels `kern`, `kernReg` on the critical line, the
resulting bound for zero sums, and the abstract inequality obtained from the explicit formula.
The parameter `a` is kept as a variable with a hypothesis `ha : a = 1/2` so that the casts
`(a : ℂ)` match the ones produced by instantiating `Bach.ExplicitFormula`.
-/

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Bach

lemma natCast_mul_re (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

lemma one_add_ofReal_re (a : ℝ) : ((1 : ℂ) + a).re = 1 + a := by simp

lemma cexp_neg_half (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    Complex.exp (-((a : ℂ) * u)) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) := by
  subst ha
  push_cast
  congr 1
  ring

lemma rexp_neg_half (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    Real.exp (-(a * u)) = Real.exp (-(u / 2)) := by
  subst ha
  congr 1
  ring

lemma kern_zero_eq (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    kern a 0 u = ((4 * (1 - Real.exp (-(u / 2)) * (1 + u / 2)) : ℝ) : ℂ) := by
  unfold kern
  rw [cexp_neg_half a ha u]
  subst ha
  push_cast
  simp only [zero_mul, Complex.exp_zero, zero_add]
  ring

lemma kern_one_eq (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    kern a 1 u =
      ((4 / 9 * (Real.exp u - Real.exp (-(u / 2)) * (1 + 3 / 2 * u)) : ℝ) : ℂ) := by
  unfold kern
  rw [cexp_neg_half a ha u]
  subst ha
  push_cast
  simp only [one_mul]
  ring

/-- For `Re ρ = 1/2`: `Re 1/(1 + a - ρ) = 1/|ρ + a|²` (with `a = 1/2`). -/
lemma re_one_div_sub (a : ℝ) (ha : a = 1 / 2) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    (1 / ((1 : ℂ) + a - ρ)).re = 1 / ‖ρ + a‖ ^ 2 := by
  have h1 : ((1 : ℂ) + a - ρ).re = 1 := by
    rw [Complex.sub_re, one_add_ofReal_re, hρ, ha]; norm_num
  have h2 : ‖(1 : ℂ) + a - ρ‖ = ‖ρ + a‖ := by
    have h3 : (1 : ℂ) + a - ρ = conj (ρ + a) := by
      apply Complex.ext
      · rw [h1, Complex.conj_re, Complex.add_re, Complex.ofReal_re, hρ, ha]; norm_num
      · simp
    rw [h3, Complex.norm_conj]
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, h1, h2]

/-- Real part of the regularised kernel at a point of the critical line. -/
lemma kernReg_re_bound (a : ℝ) (ha : a = 1 / 2) (ρ : ℂ) (hρ : ρ.re = 1 / 2) (u : ℝ) :
    |(kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2| ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + a‖ ^ 2 := by
  have hwre : (ρ + (a : ℂ)).re = 1 := by
    rw [Complex.add_re, Complex.ofReal_re, hρ, ha]; norm_num
  have hw0 : ρ + (a : ℂ) ≠ 0 := fun h => by rw [h] at hwre; simp at hwre
  have hcw0 : conj (ρ + (a : ℂ)) ≠ 0 := by
    intro h
    exact hw0 ((map_eq_zero _).1 h)
  have hc : (1 : ℂ) + a - ρ = conj (ρ + (a : ℂ)) := by
    apply Complex.ext
    · rw [Complex.sub_re, one_add_ofReal_re, Complex.conj_re, hwre, hρ, ha]; norm_num
    · simp
  have hN : (ρ + (a : ℂ)) * conj (ρ + (a : ℂ)) = ((‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs : (ρ + (a : ℂ)) + conj (ρ + (a : ℂ)) = 2 := by
    rw [Complex.add_conj, hwre]; norm_num
  have hid : kernReg a ρ u =
      (Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2 -
        ((2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ((2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ((ρ + (a : ℂ)) + conj (ρ + (a : ℂ))) * u * ((Real.exp (-(u / 2)) : ℝ) : ℂ) /
          ((ρ + (a : ℂ)) * conj (ρ + (a : ℂ))) := by
      rw [hN, hs]; push_cast; ring
    rw [h2]
    unfold kernReg kern
    rw [hc, cexp_neg_half a ha u]
    generalize conj (ρ + (a : ℂ)) = c at hcw0 ⊢
    generalize ρ + (a : ℂ) = w at hw0 ⊢
    field_simp
    ring
  have hre : (kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 =
      ((Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2).re := by
    rw [hid, Complex.sub_re, Complex.ofReal_re]; ring
  rw [hre]
  have h1 : ‖Complex.exp (ρ * u)‖ = Real.exp (u / 2) := by
    rw [Complex.norm_exp]
    congr 1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hρ]; ring
  have h2 : ‖((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ = Real.exp (-(u / 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc |((Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2).re|
      ≤ ‖(Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2‖ :=
        Complex.abs_re_le_norm _
    _ = ‖Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ / ‖ρ + (a : ℂ)‖ ^ 2 := by
        rw [norm_div, norm_pow]
    _ ≤ (Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + (a : ℂ)‖ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc ‖Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)‖
            ≤ ‖Complex.exp (ρ * u)‖ + ‖((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp (u / 2) + Real.exp (-(u / 2)) := by rw [h1, h2]

/-- A point of positive vanishing order of `ξ` lies on the critical line. -/
lemma order_ne_zero_re (ξ : ℂ → ℂ) (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) (ρ : ℂ)
    (h : analyticOrderNatAt ξ ρ ≠ 0) : ρ.re = 1 / 2 := by
  by_contra hne
  apply h
  have h0 : analyticOrderAt ξ ρ = 0 := analyticOrderAt_eq_zero.2 (Or.inr (hz ρ hne))
  simp [analyticOrderNatAt, h0]

/-- `∑ m(ρ)/|ρ+a|² = Re ξ'/ξ(1+a)`. -/
lemma hasSum_order_div (a : ℝ) (ha : a = 1 / 2) (ξ : ℂ → ℂ) (hPF : PartialFractions ξ)
    (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) :
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2)
      (logDeriv ξ (1 + a)).re := by
  have h := hPF.1 (1 + a) (by rw [one_add_ofReal_re, ha]; norm_num)
  have hfun : (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) =
      fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / ((1 : ℂ) + a - ρ)).re := by
    funext ρ
    by_cases hm : analyticOrderNatAt ξ ρ = 0
    · simp [hm]
    · rw [re_one_div_sub a ha ρ (order_ne_zero_re ξ hz ρ hm)]; ring
  rw [hfun]
  exact h

/-- Bound for the real part of the sum over zeros of the regularised kernel. -/
lemma abs_zeroSum_le (a : ℝ) (ha : a = 1 / 2) (ξ : ℂ → ℂ) (hPF : PartialFractions ξ)
    (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) (u : ℝ)
    (hS : Summable (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u)) :
    |(∑' ρ : ℂ, (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u).re +
        2 * u * Real.exp (-(u / 2)) * (logDeriv ξ (1 + a)).re| ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) * (logDeriv ξ (1 + a)).re := by
  have hE := hasSum_order_div a ha ξ hPF hz
  have hT : HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re)
      (∑' ρ : ℂ, (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u).re := by
    have h := Complex.hasSum_re hS.hasSum
    simpa only [natCast_mul_re] using h
  have hsum := hT.add (hE.mul_left (2 * u * Real.exp (-(u / 2))))
  have hA := hE.mul_left (Real.exp (u / 2) + Real.exp (-(u / 2)))
  have hpt : ∀ ρ : ℂ,
      |(analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re +
          2 * u * Real.exp (-(u / 2)) * ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2)| ≤
        (Real.exp (u / 2) + Real.exp (-(u / 2))) *
          ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) := by
    intro ρ
    by_cases hm : analyticOrderNatAt ξ ρ = 0
    · simp [hm]
    · have hb := kernReg_re_bound a ha ρ (order_ne_zero_re ξ hz ρ hm) u
      have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt ξ ρ : ℝ) := Nat.cast_nonneg _
      have e1 : (analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re +
          2 * u * Real.exp (-(u / 2)) * ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) =
          (analyticOrderNatAt ξ ρ : ℝ) *
            ((kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2) := by ring
      rw [e1, abs_mul, abs_of_nonneg hm0]
      calc (analyticOrderNatAt ξ ρ : ℝ) *
            |(kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2|
          ≤ (analyticOrderNatAt ξ ρ : ℝ) *
            ((Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb hm0
        _ = _ := by ring
  rw [abs_le]
  constructor
  · have h := hasSum_le (fun ρ => (abs_le.1 (hpt ρ)).1) hA.neg hsum
    linarith
  · have h := hasSum_le (fun ρ => (abs_le.1 (hpt ρ)).2) hsum hA
    linarith

/-- The explicit formula with kernel parameter `a = 1/2`, real parts, for a Dirichlet series
whose coefficients vanish up to `e^u`. -/
theorem abstract_bach (h9 : ExplicitFormula) (a : ℝ) (ha : a = 1 / 2) (c : ℕ → ℂ)
    (ξ₁ ξ₂ : ℂ → ℂ) (hPF1 : PartialFractions ξ₁) (hPF2 : PartialFractions ξ₂)
    (hz1 : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ₁ s ≠ 0) (hz2 : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ₂ s ≠ 0)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable c s)
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries c s = 1 / s + 1 / (s - 1) - logDeriv ξ₁ s + logDeriv ξ₂ s)
    (u : ℝ) (hu : 0 ≤ u) (hc : ∀ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, c n = 0) :
    4 / 9 * (Real.exp u - Real.exp (-(u / 2)) * (1 + 3 / 2 * u)) +
        4 * (1 - Real.exp (-(u / 2)) * (1 + u / 2)) ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) *
          ((logDeriv ξ₁ (1 + a)).re + (logDeriv ξ₂ (1 + a)).re) -
        u * Real.exp (-(u / 2)) * ((logDeriv ξ₁ (1 + a)).re - (logDeriv ξ₂ (1 + a)).re) := by
  have hs0 : (1 : ℝ) / 2 < ((1 : ℂ) + a).re := by rw [one_add_ofReal_re, ha]; norm_num
  obtain ⟨hS1, hS2, heq⟩ := h9 a c (analyticOrderNatAt ξ₁) (analyticOrderNatAt ξ₂)
    (logDeriv ξ₁) (logDeriv ξ₂) (by rw [ha]; norm_num) hsum
    (order_ne_zero_re ξ₁ hz1) (order_ne_zero_re ξ₂ hz2)
    (hasSum_order_div a ha ξ₁ hPF1 hz1).summable (hasSum_order_div a ha ξ₂ hPF2 hz2).summable
    (fun s hs => hPF1.2 s (1 + a) (by linarith) hs0)
    (fun s hs => hPF2.2 s (1 + a) (by linarith) hs0) hL u hu
  have hB1 := abs_zeroSum_le a ha ξ₁ hPF1 hz1 u hS1
  have hB2 := abs_zeroSum_le a ha ξ₂ hPF2 hz2 u hS2
  have h0 : ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
      c n * (((n : ℝ) ^ a * Real.exp (-(a * u)) * (u - Real.log n) : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero (fun n hn => by rw [hc n hn, zero_mul])
  rw [h0] at heq
  have hre := congrArg Complex.re heq
  rw [kern_zero_eq a ha, kern_one_eq a ha, rexp_neg_half a ha] at hre
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [abs_le] at hB1 hB2
  linarith [hB1.2, hB2.1]

end Bach
