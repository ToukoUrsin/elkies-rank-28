/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Elkies' rank-28 curve: primality certificates.

The cofactor `48463 * 20650099 * P45 * P78` of `disc g` is squarefree: its four factors are
distinct primes.  Primality is proved by Lucas/Pratt certificates (`lucas_primality`): the
modular exponentiations are evaluated by the kernel (`decide +kernel`) through a fuel-based
square-and-multiply `powMod` that is proved correct below.  Certificates computed with PARI/GP.
-/
import Mathlib

namespace Elkies28

/-- Square-and-multiply modular exponentiation with fuel:
`powModAux fuel b e m acc = acc * b ^ e mod m` as soon as `e < 2 ^ fuel`. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `powMod a e m ≡ a ^ e` modulo `m` (not necessarily reduced). -/
def powMod (a e m : ℕ) : ℕ := powModAux e a e m 1

theorem powModAux_modEq (m : ℕ) : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powModAux fuel b e m acc ≡ acc * b ^ e [MOD m] := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by simpa using h
    subst he
    simp [powModAux, Nat.ModEq]
  | succ n ih =>
    intro b e acc h
    simp only [powModAux]
    split_ifs with h0 h1
    · subst h0
      simp [Nat.ModEq]
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) * b := by
        rw [← pow_two, ← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hpow, ← mul_assoc, mul_right_comm]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul]
        congr 1
        omega
      rw [hpow]
      exact (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow _)

theorem powMod_modEq (a e m : ℕ) : powMod a e m ≡ a ^ e [MOD m] := by
  have h := powModAux_modEq m e a e 1 Nat.lt_two_pow_self
  rw [one_mul] at h
  exact h

/-- **Lucas/Pratt primality certificate**, with the modular exponentiations computed by
`powMod`: `a` has order exactly `p - 1` modulo `p`, where `fs` is the prime factorisation
of `p - 1`. -/
theorem prime_of_cert (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 1 < p)
    (hprod : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (hprime : ∀ f ∈ fs, Nat.Prime f.1)
    (h1 : powMod a (p - 1) p % p = 1)
    (hq : ∀ f ∈ fs, powMod a ((p - 1) / f.1) p % p ≠ 1) : Nat.Prime p := by
  have key : ∀ e : ℕ, ((a : ZMod p) ^ e = 1) ↔ powMod a e p % p = 1 := by
    intro e
    have h0 : ((a : ZMod p) ^ e = 1) ↔ ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
    have h := powMod_modEq a e p
    unfold Nat.ModEq at h
    rw [h0, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp, h]
  refine lucas_primality p (a : ZMod p) ((key _).mpr h1) ?_
  intro q hqp hqd
  rw [← hprod] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hqp.prime).mp hqd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have hqf : q = f.1 := (Nat.prime_dvd_prime_iff_eq hqp (hprime f hf)).mp (hqp.dvd_of_dvd_pow hqx)
  subst hqf
  exact fun h => hq f hf ((key _).mp h)

/-! ### The certificates (smallest primes first; prime factors below `10^5` by `norm_num`) -/

theorem prime_110129 : Nat.Prime 110129 :=
  prime_of_cert 110129 3 [(2, 4), (6883, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 6883)])
    (by decide +kernel) (by decide +kernel)

theorem prime_133451 : Nat.Prime 133451 :=
  prime_of_cert 133451 10 [(2, 1), (5, 2), (17, 1), (157, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 17),
        (by norm_num : Nat.Prime 157)])
    (by decide +kernel) (by decide +kernel)

theorem prime_228913 : Nat.Prime 228913 :=
  prime_of_cert 228913 5 [(2, 4), (3, 1), (19, 1), (251, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 251)])
    (by decide +kernel) (by decide +kernel)

theorem prime_491669 : Nat.Prime 491669 :=
  prime_of_cert 491669 2 [(2, 2), (101, 1), (1217, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 101),
        (by norm_num : Nat.Prime 1217)])
    (by decide +kernel) (by decide +kernel)

theorem prime_557201 : Nat.Prime 557201 :=
  prime_of_cert 557201 13 [(2, 4), (5, 2), (7, 1), (199, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 199)])
    (by decide +kernel) (by decide +kernel)

theorem prime_20650099 : Nat.Prime 20650099 :=
  prime_of_cert 20650099 2 [(2, 1), (3, 1), (7, 1), (491669, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        prime_491669])
    (by decide +kernel) (by decide +kernel)

theorem prime_35021023 : Nat.Prime 35021023 :=
  prime_of_cert 35021023 6 [(2, 1), (3, 1), (53, 1), (110129, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 53),
        prime_110129])
    (by decide +kernel) (by decide +kernel)

theorem prime_66347009 : Nat.Prime 66347009 :=
  prime_of_cert 66347009 3 [(2, 13), (7, 1), (13, 1), (89, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 89)])
    (by decide +kernel) (by decide +kernel)

theorem prime_108121747 : Nat.Prime 108121747 :=
  prime_of_cert 108121747 5 [(2, 1), (3, 1), (1093, 1), (16487, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 1093),
        (by norm_num : Nat.Prime 16487)])
    (by decide +kernel) (by decide +kernel)

theorem prime_131642843 : Nat.Prime 131642843 :=
  prime_of_cert 131642843 2 [(2, 1), (2269, 1), (29009, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 2269),
        (by norm_num : Nat.Prime 29009)])
    (by decide +kernel) (by decide +kernel)

theorem prime_826993751 : Nat.Prime 826993751 :=
  prime_of_cert 826993751 11 [(2, 1), (5, 5), (11, 1), (23, 1), (523, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 23),
        (by norm_num : Nat.Prime 523)])
    (by decide +kernel) (by decide +kernel)

theorem prime_2126675137 : Nat.Prime 2126675137 :=
  prime_of_cert 2126675137 5 [(2, 6), (3, 1), (83, 1), (133451, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 83),
        prime_133451])
    (by decide +kernel) (by decide +kernel)

theorem prime_131906128687 : Nat.Prime 131906128687 :=
  prime_of_cert 131906128687 3 [(2, 1), (3, 1), (167, 1), (131642843, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 167),
        prime_131642843])
    (by decide +kernel) (by decide +kernel)

theorem prime_3165747088489 : Nat.Prime 3165747088489 :=
  prime_of_cert 3165747088489 11 [(2, 3), (3, 1), (131906128687, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        prime_131906128687])
    (by decide +kernel) (by decide +kernel)

theorem prime_5879072497091 : Nat.Prime 5879072497091 :=
  prime_of_cert 5879072497091 10 [(2, 1), (5, 1), (13, 1), (163, 1), (251, 1), (359, 1), (3079, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 163),
        (by norm_num : Nat.Prime 251),
        (by norm_num : Nat.Prime 359),
        (by norm_num : Nat.Prime 3079)])
    (by decide +kernel) (by decide +kernel)

theorem prime_21314039986111 : Nat.Prime 21314039986111 :=
  prime_of_cert 21314039986111 3 [(2, 1), (3, 1), (5, 1), (6571, 1), (108121747, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 6571),
        prime_108121747])
    (by decide +kernel) (by decide +kernel)

theorem prime_1534610878999993 : Nat.Prime 1534610878999993 :=
  prime_of_cert 1534610878999993 5 [(2, 3), (3, 2), (21314039986111, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        prime_21314039986111])
    (by decide +kernel) (by decide +kernel)

theorem prime_61585391959582189 : Nat.Prime 61585391959582189 :=
  prime_of_cert 61585391959582189 2 [(2, 2), (3, 1), (263, 1), (557201, 1), (35021023, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 263),
        prime_557201,
        prime_35021023])
    (by decide +kernel) (by decide +kernel)

theorem prime_246341567838328757 : Nat.Prime 246341567838328757 :=
  prime_of_cert 246341567838328757 2 [(2, 2), (61585391959582189, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_61585391959582189])
    (by decide +kernel) (by decide +kernel)

theorem prime_300056102106530459 : Nat.Prime 300056102106530459 :=
  prime_of_cert 300056102106530459 2 [(2, 1), (13, 2), (151, 1), (5879072497091, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 151),
        prime_5879072497091])
    (by decide +kernel) (by decide +kernel)

theorem prime_902952106431033941423 : Nat.Prime 902952106431033941423 :=
  prime_of_cert 902952106431033941423 5 [(2, 1), (7, 1), (89, 1), (228913, 1), (3165747088489, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 89),
        prime_228913,
        prime_3165747088489])
    (by decide +kernel) (by decide +kernel)

theorem prime_199078249069668953220471311 : Nat.Prime 199078249069668953220471311 :=
  prime_of_cert 199078249069668953220471311 13 [(2, 1), (5, 1), (66347009, 1), (300056102106530459, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        prime_66347009,
        prime_300056102106530459])
    (by decide +kernel) (by decide +kernel)

theorem prime_69579653504499553203099067411 : Nat.Prime 69579653504499553203099067411 :=
  prime_of_cert 69579653504499553203099067411 2 [(2, 1), (3, 2), (5, 1), (12917, 1), (34031, 1), (826993751, 1), (2126675137, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 12917),
        (by norm_num : Nat.Prime 34031),
        prime_826993751,
        prime_2126675137])
    (by decide +kernel) (by decide +kernel)

theorem prime_315574902691581877528345013999136728634663121 : Nat.Prime 315574902691581877528345013999136728634663121 :=
  prime_of_cert 315574902691581877528345013999136728634663121 14 [(2, 4), (3, 1), (5, 1), (19, 1), (49943, 1), (1534610878999993, 1), (902952106431033941423, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 49943),
        prime_1534610878999993,
        prime_902952106431033941423])
    (by decide +kernel) (by decide +kernel)

theorem prime_376018840263193489397987439236873583997122096511452343225772113000611087671413 : Nat.Prime 376018840263193489397987439236873583997122096511452343225772113000611087671413 :=
  prime_of_cert 376018840263193489397987439236873583997122096511452343225772113000611087671413 5 [(2, 2), (3, 2), (3061, 1), (246341567838328757, 1), (199078249069668953220471311, 1), (69579653504499553203099067411, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 3061),
        prime_246341567838328757,
        prime_199078249069668953220471311,
        prime_69579653504499553203099067411])
    (by decide +kernel) (by decide +kernel)

theorem prime_48463 : Nat.Prime 48463 := by norm_num

/-- The 45-digit prime factor of `disc g`. -/
theorem prime_P45 : Nat.Prime 315574902691581877528345013999136728634663121 := prime_315574902691581877528345013999136728634663121

/-- The 78-digit prime factor of `disc g`. -/
theorem prime_P78 : Nat.Prime 376018840263193489397987439236873583997122096511452343225772113000611087671413 := prime_376018840263193489397987439236873583997122096511452343225772113000611087671413

/-! ### Squarefreeness of the cofactor of the discriminant -/

theorem squarefree_cofactor_nat :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℕ) := by
  have c1 : Nat.Coprime 48463 20650099 := by norm_num
  have c2 : Nat.Coprime (48463 * 20650099) 315574902691581877528345013999136728634663121 := by norm_num
  have c3 : Nat.Coprime (48463 * 20650099 * 315574902691581877528345013999136728634663121)
      376018840263193489397987439236873583997122096511452343225772113000611087671413 := by norm_num
  have h12 : Squarefree (48463 * 20650099 : ℕ) :=
    (Nat.squarefree_mul c1).mpr
      ⟨prime_48463.prime.irreducible.squarefree, prime_20650099.prime.irreducible.squarefree⟩
  have h123 : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 : ℕ) :=
    (Nat.squarefree_mul c2).mpr ⟨h12, prime_P45.prime.irreducible.squarefree⟩
  exact (Nat.squarefree_mul c3).mpr ⟨h123, prime_P78.prime.irreducible.squarefree⟩

/-- **The cofactor `48463 * 20650099 * P45 * P78` of `disc g` is squarefree** (over `ℤ`):
literally the hypothesis `hsqf` of `Elkies28/Upper.lean`. -/
theorem squarefree_cofactor_int :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ) := by
  have h := Int.squarefree_natCast.mpr squarefree_cofactor_nat
  push_cast at h
  exact h

end Elkies28

#print axioms Elkies28.prime_P45
#print axioms Elkies28.prime_P78
#print axioms Elkies28.squarefree_cofactor_int
