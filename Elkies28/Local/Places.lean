/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Elkies' rank-28 curve: the finite places of ℚ.

`vp p` is the height-one prime of `𝓞 ℚ` attached to a prime number `p`; every height-one prime
is of this form for a unique `p`, and the `vp p`-adic valuation of an integer is computed by
divisibility by `p` / by `padicValInt`.
-/
import Mathlib
import EllipticCurves.SelmerGroup

open IsDedekindDomain NumberField WithZero

namespace Elkies28

/-- The finite place of `ℚ` attached to the prime number `p`. -/
noncomputable def vp (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩

lemma vp_asIdeal (p : ℕ) [Fact p.Prime] : (vp p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  show Ideal.map _ (Ideal.span {(p : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton]
  simp

/-- Every finite place of `ℚ` is `vp p` for a prime number `p`. -/
lemma exists_eq_vp (v : HeightOneSpectrum (𝓞 ℚ)) : ∃ (p : ℕ) (_ : Fact p.Prime), v = vp p :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).1, ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩,
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm⟩

/-- The prime number `p` is determined by the place `vp p`. -/
lemma vp_injective {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : vp p = vp q) : p = q :=
  congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)

lemma vp_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) : vp p ≠ vp q :=
  fun h' ↦ h (vp_injective h')

lemma intCast_mem_vp_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ (p : ℤ) ∣ n := by
  rw [vp_asIdeal, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast,
    map_intCast, Int.cast_id]

lemma natCast_mem_vp_iff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ p ∣ n := by
  have h := intCast_mem_vp_iff p (n : ℤ)
  rwa [Int.cast_natCast, Int.natCast_dvd_natCast] at h

/-- `vp p` is an even place exactly for `p = 2`. -/
lemma two_mem_vp_iff (p : ℕ) [hp : Fact p.Prime] : (2 : 𝓞 ℚ) ∈ (vp p).asIdeal ↔ p = 2 := by
  have h := natCast_mem_vp_iff p 2
  rw [Nat.cast_ofNat] at h
  rw [h, Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]

lemma two_notMem_vp {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : 𝓞 ℚ) ∉ (vp p).asIdeal :=
  fun h ↦ hp ((two_mem_vp_iff p).mp h)

lemma valuation_intCast_le_one (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) n]
  exact (vp p).valuation_le_one _

lemma valuation_intCast_lt_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) < 1 ↔ (p : ℤ) ∣ n := by
  have h := (vp p).valuation_lt_one_iff_mem (K := ℚ) (n : 𝓞 ℚ)
  rw [intCast_mem_vp_iff] at h
  rw [← h]
  exact iff_of_eq (congrArg (fun x : ℚ ↦ (vp p).valuation ℚ x < 1)
    (map_intCast (algebraMap (𝓞 ℚ) ℚ) n).symm)

lemma valuation_intCast_eq_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (vp p).valuation ℚ (n : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ n := by
  rw [← valuation_intCast_lt_one_iff, not_lt]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (valuation_intCast_le_one p n) h⟩

lemma valuation_natCast_self (p : ℕ) [hp : Fact p.Prime] :
    (vp p).valuation ℚ (p : ℚ) = exp (-1 : ℤ) := by
  have h := (vp p).valuation_of_algebraMap (K := ℚ) (p : 𝓞 ℚ)
  rw [(vp p).intValuation_singleton (Nat.cast_ne_zero.mpr hp.out.ne_zero) (vp_asIdeal p)] at h
  rw [← h]
  exact congrArg _ (map_natCast (algebraMap (𝓞 ℚ) ℚ) p).symm

/-- The `vp p`-adic valuation of an integer `p ^ k * m` with `p ∤ m`. -/
lemma valuation_intCast_of_eq_pow_mul (p : ℕ) [Fact p.Prime] {n m : ℤ} {k : ℕ}
    (h : n = (p : ℤ) ^ k * m) (hm : ¬ (p : ℤ) ∣ m) :
    (vp p).valuation ℚ (n : ℚ) = exp (-(k : ℤ)) := by
  rw [h, Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow, valuation_natCast_self,
    (valuation_intCast_eq_one_iff p m).mpr hm, mul_one, ← exp_nsmul]
  simp

/-- The `vp p`-adic valuation of a nonzero integer. -/
lemma valuation_intCast (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    (vp p).valuation ℚ (n : ℚ) = exp (-(padicValInt p n : ℤ)) := by
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := p) n
  refine valuation_intCast_of_eq_pow_mul p hm fun ⟨c, hc⟩ ↦ ?_
  have h1 : (p : ℤ) ^ (padicValInt p n + 1) ∣ n :=
    ⟨c, hm.trans (by rw [hc, pow_succ, mul_assoc])⟩
  rcases (padicValInt_dvd_iff _ _).mp h1 with h0 | h0
  · exact hn h0
  · lia

end Elkies28
