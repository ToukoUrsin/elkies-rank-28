/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Hook
import Elkies28.BadKD.P2
import Elkies28.BadKD.P3
import Elkies28.BadKD.P5
import Elkies28.BadKD.P7
import Elkies28.BadKD.P11
import Elkies28.BadKD.P13
import Elkies28.BadKD.P17
import Elkies28.BadKD.P19
import Elkies28.BadKD.P48463

/-!
# Local classes at the bad primes

For each bad prime p: the local class localClass p (GoodPrimes.lean) of the principal ideals (A + B θ') and (m), m ∈ ℤ, as an
explicit product of powers of the classes of the primes Q1, Q2 (, Q3) over p. The exponents are
p-adic valuations of the integers A + B * Rk and Nlin A B (resp. m), given through divisibility
hypotheses that a checker can decide.
-/

open NumberField

namespace Elkies28.BadKD

attribute [local instance] P2.fact P3.fact P5.fact P7.fact P11.fact P13.fact P17.fact P19.fact P48463.fact

/-! Sanity checks for the definitions of Basic.lean. -/

theorem el_one : el 1 0 0 = 1 := by simp [el]

theorem Nlin_int (A : ℤ) : Nlin A 0 = A ^ 3 := by simp [Nlin]

theorem Nlin_neg_one (R : ℤ) : Nlin (-R) 1 = -gI R := by
  simp only [Nlin, gI]
  ring

/-- The precisions p^k of the roots Rk exceed 2^64. -/
theorem precision : 2 ^ 64 < 2 ^ 65 ∧ 2 ^ 64 < 3 ^ 41 ∧ 2 ^ 64 < 5 ^ 28 ∧ 2 ^ 64 < 7 ^ 23 ∧
    2 ^ 64 < 11 ^ 19 ∧ 2 ^ 64 < 13 ^ 18 ∧ 2 ^ 64 < 17 ^ 16 ∧ 2 ^ 64 < 19 ^ 16 ∧
    2 ^ 64 < 48463 ^ 5 := by
  norm_num

/-- Local class at 2 of (A + B θ'): j = v_2(A + B * Rk) < 65, n = v_2(Nlin A B). -/
theorem P2.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 65)
    (h1 : (2 : ℤ) ^ j ∣ A + B * P2.Rk) (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * P2.Rk)
    (h3 : (2 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (2 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P2.Q1 ^ j * idealClass P2.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P2.mult_Q1 A B hj h1 h2
  have b := P2.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P2.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P2.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 2 of a nonzero rational integer m with v = v_2(m). -/
theorem P2.localClass_int {m : ℤ} {v : ℕ} (h1 : (2 : ℤ) ^ v ∣ m)
    (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ m) :
    localClass 2 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P2.Q1 ^ v * idealClass P2.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P2.dec.localClass_eq (span_singleton_ne_bot h0), P2.mult_int_Q1 h1 h2,
    P2.mult_int_Q2 h1 h2]

/-- Local class at 3 of (A + B θ'): j_i = v_3(A + B * Rk_i) < 41 for i = 1, 2, 3. -/
theorem P3.localClass_linear (A B : ℤ) {j1 j2 j3 : ℕ} (hj1 : j1 < 41) (hj2 : j2 < 41)
    (hj3 : j3 < 41) (hN : Nlin A B ≠ 0)
    (a1 : (3 : ℤ) ^ j1 ∣ A + B * P3.Rk1) (a2 : ¬ (3 : ℤ) ^ (j1 + 1) ∣ A + B * P3.Rk1)
    (b1 : (3 : ℤ) ^ j2 ∣ A + B * P3.Rk2) (b2 : ¬ (3 : ℤ) ^ (j2 + 1) ∣ A + B * P3.Rk2)
    (c1 : (3 : ℤ) ^ j3 ∣ A + B * P3.Rk3) (c2 : ¬ (3 : ℤ) ^ (j3 + 1) ∣ A + B * P3.Rk3) :
    localClass 3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P3.Q1 ^ j1 * (idealClass P3.Q2 ^ j2 * idealClass P3.Q3 ^ j3) := by
  rw [P3.dec.localClass_eq (span_linear_ne_bot hN), P3.mult_Q1 A B hj1 a1 a2,
    P3.mult_Q2 A B hj2 b1 b2, P3.mult_Q3 A B hj3 c1 c2]

/-- Local class at 3 of a nonzero rational integer m with v = v_3(m). -/
theorem P3.localClass_int {m : ℤ} {v : ℕ} (h1 : (3 : ℤ) ^ v ∣ m)
    (h2 : ¬ (3 : ℤ) ^ (v + 1) ∣ m) :
    localClass 3 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P3.Q1 ^ v * (idealClass P3.Q2 ^ v * idealClass P3.Q3 ^ v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P3.dec.localClass_eq (span_singleton_ne_bot h0), P3.mult_int_Q1 h1 h2,
    P3.mult_int_Q2 h1 h2, P3.mult_int_Q3 h1 h2]

/-- Local class at 5 of (A + B θ'): j_i = v_5(A + B * Rk_i) < 28 for i = 1, 2, 3. -/
theorem P5.localClass_linear (A B : ℤ) {j1 j2 j3 : ℕ} (hj1 : j1 < 28) (hj2 : j2 < 28)
    (hj3 : j3 < 28) (hN : Nlin A B ≠ 0)
    (a1 : (5 : ℤ) ^ j1 ∣ A + B * P5.Rk1) (a2 : ¬ (5 : ℤ) ^ (j1 + 1) ∣ A + B * P5.Rk1)
    (b1 : (5 : ℤ) ^ j2 ∣ A + B * P5.Rk2) (b2 : ¬ (5 : ℤ) ^ (j2 + 1) ∣ A + B * P5.Rk2)
    (c1 : (5 : ℤ) ^ j3 ∣ A + B * P5.Rk3) (c2 : ¬ (5 : ℤ) ^ (j3 + 1) ∣ A + B * P5.Rk3) :
    localClass 5 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P5.Q1 ^ j1 * (idealClass P5.Q2 ^ j2 * idealClass P5.Q3 ^ j3) := by
  rw [P5.dec.localClass_eq (span_linear_ne_bot hN), P5.mult_Q1 A B hj1 a1 a2,
    P5.mult_Q2 A B hj2 b1 b2, P5.mult_Q3 A B hj3 c1 c2]

/-- Local class at 5 of a nonzero rational integer m with v = v_5(m). -/
theorem P5.localClass_int {m : ℤ} {v : ℕ} (h1 : (5 : ℤ) ^ v ∣ m)
    (h2 : ¬ (5 : ℤ) ^ (v + 1) ∣ m) :
    localClass 5 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P5.Q1 ^ v * (idealClass P5.Q2 ^ v * idealClass P5.Q3 ^ v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P5.dec.localClass_eq (span_singleton_ne_bot h0), P5.mult_int_Q1 h1 h2,
    P5.mult_int_Q2 h1 h2, P5.mult_int_Q3 h1 h2]

/-- Local class at 7 of (A + B θ'): j = v_7(A + B * Rk) < 23, n = v_7(Nlin A B). -/
theorem P7.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 23)
    (h1 : (7 : ℤ) ^ j ∣ A + B * P7.Rk) (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * P7.Rk)
    (h3 : (7 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (7 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 7 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P7.Q1 ^ j * idealClass P7.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P7.mult_Q1 A B hj h1 h2
  have b := P7.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P7.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P7.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 7 of a nonzero rational integer m with v = v_7(m). -/
theorem P7.localClass_int {m : ℤ} {v : ℕ} (h1 : (7 : ℤ) ^ v ∣ m)
    (h2 : ¬ (7 : ℤ) ^ (v + 1) ∣ m) :
    localClass 7 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P7.Q1 ^ v * idealClass P7.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P7.dec.localClass_eq (span_singleton_ne_bot h0), P7.mult_int_Q1 h1 h2,
    P7.mult_int_Q2 h1 h2]

/-- Local class at 11 of (A + B θ'): j = v_11(A + B * Rk) < 19, n = v_11(Nlin A B). -/
theorem P11.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 19)
    (h1 : (11 : ℤ) ^ j ∣ A + B * P11.Rk) (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * P11.Rk)
    (h3 : (11 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (11 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 11 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P11.Q1 ^ j * idealClass P11.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P11.mult_Q1 A B hj h1 h2
  have b := P11.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P11.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P11.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 11 of a nonzero rational integer m with v = v_11(m). -/
theorem P11.localClass_int {m : ℤ} {v : ℕ} (h1 : (11 : ℤ) ^ v ∣ m)
    (h2 : ¬ (11 : ℤ) ^ (v + 1) ∣ m) :
    localClass 11 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P11.Q1 ^ v * idealClass P11.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P11.dec.localClass_eq (span_singleton_ne_bot h0), P11.mult_int_Q1 h1 h2,
    P11.mult_int_Q2 h1 h2]

/-- Local class at 13 of (A + B θ'): j = v_13(A + B * Rk) < 18, n = v_13(Nlin A B). -/
theorem P13.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 18)
    (h1 : (13 : ℤ) ^ j ∣ A + B * P13.Rk) (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * P13.Rk)
    (h3 : (13 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (13 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 13 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P13.Q1 ^ j * idealClass P13.Q2 ^ ((n - j) / 2) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P13.mult_Q1 A B hj h1 h2
  have b := P13.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P13.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = (n - j) / 2 := by
    omega
  rw [P13.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 13 of a nonzero rational integer m with v = v_13(m). -/
theorem P13.localClass_int {m : ℤ} {v : ℕ} (h1 : (13 : ℤ) ^ v ∣ m)
    (h2 : ¬ (13 : ℤ) ^ (v + 1) ∣ m) :
    localClass 13 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P13.Q1 ^ v * idealClass P13.Q2 ^ v := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P13.dec.localClass_eq (span_singleton_ne_bot h0), P13.mult_int_Q1 h1 h2,
    P13.mult_int_Q2 h1 h2]

/-- Local class at 17 of (A + B θ'): j = v_17(A + B * Rk) < 16, n = v_17(Nlin A B). -/
theorem P17.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 16)
    (h1 : (17 : ℤ) ^ j ∣ A + B * P17.Rk) (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * P17.Rk)
    (h3 : (17 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (17 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 17 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P17.Q1 ^ j * idealClass P17.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P17.mult_Q1 A B hj h1 h2
  have b := P17.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P17.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P17.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 17 of a nonzero rational integer m with v = v_17(m). -/
theorem P17.localClass_int {m : ℤ} {v : ℕ} (h1 : (17 : ℤ) ^ v ∣ m)
    (h2 : ¬ (17 : ℤ) ^ (v + 1) ∣ m) :
    localClass 17 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P17.Q1 ^ v * idealClass P17.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P17.dec.localClass_eq (span_singleton_ne_bot h0), P17.mult_int_Q1 h1 h2,
    P17.mult_int_Q2 h1 h2]

/-- Local class at 19 of (A + B θ'): j = v_19(A + B * Rk) < 16, n = v_19(Nlin A B). -/
theorem P19.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 16)
    (h1 : (19 : ℤ) ^ j ∣ A + B * P19.Rk) (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * P19.Rk)
    (h3 : (19 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (19 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 19 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P19.Q1 ^ j * idealClass P19.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P19.mult_Q1 A B hj h1 h2
  have b := P19.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P19.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P19.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 19 of a nonzero rational integer m with v = v_19(m). -/
theorem P19.localClass_int {m : ℤ} {v : ℕ} (h1 : (19 : ℤ) ^ v ∣ m)
    (h2 : ¬ (19 : ℤ) ^ (v + 1) ∣ m) :
    localClass 19 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P19.Q1 ^ v * idealClass P19.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P19.dec.localClass_eq (span_singleton_ne_bot h0), P19.mult_int_Q1 h1 h2,
    P19.mult_int_Q2 h1 h2]

/-- Local class at 48463 of (A + B θ'): j = v_48463(A + B * Rk) < 5, n = v_48463(Nlin A B). -/
theorem P48463.localClass_linear (A B : ℤ) {j n : ℕ} (hj : j < 5)
    (h1 : (48463 : ℤ) ^ j ∣ A + B * P48463.Rk) (h2 : ¬ (48463 : ℤ) ^ (j + 1) ∣ A + B * P48463.Rk)
    (h3 : (48463 : ℤ) ^ n ∣ Nlin A B) (h4 : ¬ (48463 : ℤ) ^ (n + 1) ∣ Nlin A B) :
    localClass 48463 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) =
      idealClass P48463.Q1 ^ j * idealClass P48463.Q2 ^ (n - j) := by
  have h0 : Nlin A B ≠ 0 := fun h => h4 (by rw [h]; exact dvd_zero _)
  have a := P48463.mult_Q1 A B hj h1 h2
  have b := P48463.mult_Q2 A B hj h1 h2 h3 h4
  have b' : multiplicity P48463.Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n - j := by
    omega
  rw [P48463.dec.localClass_eq (span_linear_ne_bot h0), a, b']

/-- Local class at 48463 of a nonzero rational integer m with v = v_48463(m). -/
theorem P48463.localClass_int {m : ℤ} {v : ℕ} (h1 : (48463 : ℤ) ^ v ∣ m)
    (h2 : ¬ (48463 : ℤ) ^ (v + 1) ∣ m) :
    localClass 48463 (Ideal.span {(m : 𝓞 K)}) =
      idealClass P48463.Q1 ^ v * idealClass P48463.Q2 ^ (2 * v) := by
  have h0 : (m : 𝓞 K) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h => h2 (by rw [h]; exact dvd_zero _)
  rw [P48463.dec.localClass_eq (span_singleton_ne_bot h0), P48463.mult_int_Q1 h1 h2,
    P48463.mult_int_Q2 h1 h2]

end Elkies28.BadKD
