/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Soundness of the kernel-evaluable checker of Elkies28/PTable/Check.lean:
a successful walk over a range proves that a list is exactly the sorted table of all pairs (p, r),
p prime in the range, r < p a root of x^3 - S x^2 - A x + C modulo p.
Generic in the cubic (S A C : ℕ) and in the table (entry : ℕ → ℕ × ℕ).
-/
import Mathlib
import Elkies28.PTable.Check

namespace Elkies28.PTable

/-- r is a root of x^3 - S x^2 - A x + C modulo p (stated in ℕ). -/
def IsRootMod (S A C p r : ℕ) : Prop := (r ^ 3 + C) % p = (S * r ^ 2 + A * r) % p

/-- s is a root of x^3 - S x^2 - A x + C in ZMod p. -/
def ZRoot (S A C : ℕ) {p : ℕ} (s : ZMod p) : Prop := s ^ 3 = S * s ^ 2 + A * s - C

theorem isRootMod_iff (S A C : ℕ) {p : ℕ} (r : ℕ) :
    IsRootMod S A C p r ↔ ZRoot S A C (r : ZMod p) := by
  unfold IsRootMod ZRoot
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem cast_sub_mod {p : ℕ} [Fact p.Prime] (a : ℕ) : ((p - a % p : ℕ) : ZMod p) = -(a : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem cast_inj_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) : (a : ZMod p) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eq_of_nbeq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem not_beq_true {a b : ℕ} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  intro hab
  subst hab
  rw [Nat.beq_refl] at h
  exact absurd h (by decide)

theorem coprimeB_iff {n Q : ℕ} : coprimeB n Q = true ↔ Nat.gcd n Q = 1 := by
  unfold coprimeB
  rw [Nat.beq_eq]

/-! ### Three roots -/

theorem check3_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] {r1 r2 r3 : ℕ}
    (h : check3 S A C p r1 r2 r3 = true) (s : ZMod p) :
    ZRoot S A C s ↔ s = r1 ∨ s = r2 ∨ s = r3 := by
  unfold check3 at h
  obtain ⟨h1, h23⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h23
  replace h1 := eq_of_nbeq h1
  replace h2 := eq_of_nbeq h2
  replace h3 := eq_of_nbeq h3
  have e1 : ((r1 : ZMod p) + r2 + r3) = S := by
    have := (ZMod.natCast_eq_natCast_iff' (r1 + r2 + r3) S p).2 h1
    push_cast at this
    exact this
  have e2 : ((r1 : ZMod p) * r2 + r1 * r3 + r2 * r3 + A) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r1 * r2 + r1 * r3 + r2 * r3 + A) p).2 (Nat.dvd_of_mod_eq_zero h2)
    push_cast at this
    exact this
  have e3 : ((r1 : ZMod p) * r2 * r3 + C) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r1 * r2 * r3 + C) p).2 (Nat.dvd_of_mod_eq_zero h3)
    push_cast at this
    exact this
  have key : (s - r1) * (s - r2) * (s - r3) = s ^ 3 - (S * s ^ 2 + A * s - C) := by
    linear_combination (-s ^ 2) * e1 + s * e2 - e3
  constructor
  · intro hs
    have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
    have h0 : (s - r1) * (s - r2) * (s - r3) = 0 := by rw [key, hs', sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  · intro hs
    have h0 : (s - r1) * (s - r2) * (s - r3) = 0 := by
      rcases hs with h | h | h <;> rw [h] <;> ring
    rw [key] at h0
    exact sub_eq_zero.1 h0

/-! ### One root -/

theorem powMod_eq (D e p : ℕ) : powMod D e p = D ^ e % p := by
  have h : D ^ e = (D ^ (e / 1024)) ^ 1024 * D ^ (e % 1024) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  unfold powMod
  rw [h, Nat.mul_mod ((D ^ (e / 1024)) ^ 1024) (D ^ (e % 1024)) p, Nat.pow_mod (D ^ (e / 1024)) 1024 p]

theorem qb_cast (S : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) : ((qb S p r : ℕ) : ZMod p) = r - S := by
  unfold qb
  rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod]
  ring

theorem qc_cast (S A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qc S A p r : ℕ) : ZMod p) = r * (r - S) - A := by
  unfold qc
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, qb_cast, cast_sub_mod]
  ring

theorem qD_cast (S A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qD S A p r : ℕ) : ZMod p) = ((r : ZMod p) - S) ^ 2 - 4 * (r * (r - S) - A) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : qc S A p r ≤ p := by unfold qc; exact (Nat.mod_lt _ hp).le
  unfold qD
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self,
    qb_cast, qc_cast, Nat.cast_ofNat]
  ring

theorem check1_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {r : ℕ}
    (h : check1 S A C p r = true) (s : ZMod p) : ZRoot S A C s ↔ s = r := by
  have hpp : p.Prime := Fact.out
  have : Fact (2 < p) := ⟨hp2⟩
  unfold check1 at h
  obtain ⟨hroot, heuler⟩ := Bool.and_eq_true_iff.mp h
  replace hroot := eq_of_nbeq hroot
  replace heuler := eq_of_nbeq heuler
  rw [powMod_eq] at heuler
  have hr0 : (r : ZMod p) * (r * (r - S) - A) + C = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r * qc S A p r + C) p).2 (Nat.dvd_of_mod_eq_zero hroot)
    rw [Nat.cast_add, Nat.cast_mul, qc_cast] at this
    exact this
  have hr : (r : ZMod p) ^ 3 = S * (r : ZMod p) ^ 2 + A * r - C := by linear_combination hr0
  have he : ((qD S A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) heuler
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hpp.one_lt.le, ZMod.natCast_self, Nat.cast_one,
      zero_sub] at this
    exact this
  constructor
  · intro hs
    have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
    have hfac : (s - r) * (s ^ 2 + ((r : ZMod p) - S) * s + (r * (r - S) - A)) = 0 := by
      linear_combination hs' - hr
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hsq : (2 * s + ((r : ZMod p) - S)) ^ 2 = ((qD S A p r : ℕ) : ZMod p) := by
        rw [qD_cast]
        linear_combination 4 * h
      have hodd : 2 * ((p - 1) / 2) = p - 1 := by
        have := hpp.eq_two_or_odd
        omega
      have hpow : ((qD S A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = (2 * s + ((r : ZMod p) - S)) ^ (p - 1) := by
        rw [← hsq, ← pow_mul, hodd]
      rw [he] at hpow
      by_cases hz : 2 * s + ((r : ZMod p) - S) = 0
      · rw [hz, zero_pow (by omega : p - 1 ≠ 0)] at hpow
        exact one_ne_zero (neg_eq_zero.1 hpow)
      · rw [ZMod.pow_card_sub_one_eq_one hz] at hpow
        exact ZMod.neg_one_ne_one hpow
  · intro hs
    rw [hs]
    exact hr

/-! ### No root -/

/-- Evaluation at s of the polynomial c0 + c1 x + c2 x^2 given by a coefficient triple. -/
def ev {p : ℕ} (s : ZMod p) (c : ℕ × ℕ × ℕ) : ZMod p := c.1 + c.2.1 * s + c.2.2 * s ^ 2

theorem mulX_def (p t0 t1 t2 : ℕ) (c : ℕ × ℕ × ℕ) :
    mulX p t0 t1 t2 c = ((c.2.2 * t0) % p, (c.1 + c.2.2 * t1) % p, (c.2.1 + c.2.2 * t2) % p) := rfl

theorem sqr_def (p t0 t1 t2 : ℕ) (c : ℕ × ℕ × ℕ) :
    sqr p t0 t1 t2 c =
      ((c.1 * c.1 + 2 * c.2.1 * c.2.2 * t0 + c.2.2 * c.2.2 * t2 * t0) % p,
       (2 * c.1 * c.2.1 + 2 * c.2.1 * c.2.2 * t1 + c.2.2 * c.2.2 * t0 + c.2.2 * c.2.2 * t2 * t1) % p,
       (2 * c.1 * c.2.2 + c.2.1 * c.2.1 + 2 * c.2.1 * c.2.2 * t2 + c.2.2 * c.2.2 * t1
          + c.2.2 * c.2.2 * t2 * t2) % p) := rfl

theorem mulX_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) (c : ℕ × ℕ × ℕ) :
    ev s (mulX p t0 t1 t2 c) = s * ev s c := by
  rw [mulX_def]
  obtain ⟨c0, c1, c2⟩ := c
  simp only [ev, ZMod.natCast_mod]
  push_cast
  linear_combination (-(c2 : ZMod p)) * ht

theorem sqr_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) (c : ℕ × ℕ × ℕ) :
    ev s (sqr p t0 t1 t2 c) = ev s c ^ 2 := by
  rw [sqr_def]
  obtain ⟨c0, c1, c2⟩ := c
  simp only [ev, ZMod.natCast_mod]
  push_cast
  linear_combination (-(2 * (c1 : ZMod p) * c2 + c2 * c2 * s + c2 * c2 * t2)) * ht

theorem powX_step (p t0 t1 t2 k e : ℕ) :
    powX p t0 t1 t2 (k + 1) e =
      (bif Nat.beq (e % 2) 1 then mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))
       else sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))) := rfl

theorem powX_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) :
    ∀ k e : ℕ, e < 2 ^ k → ev s (powX p t0 t1 t2 k e) = s ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by
      rw [pow_zero] at he
      omega
    subst he0
    show ev s ((1 : ℕ), (0 : ℕ), (0 : ℕ)) = s ^ 0
    simp [ev]
  | succ k ih =>
    intro e he
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have ih' := ih (e / 2) h2
    rw [powX_step]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [h]
      show ev s (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))) = s ^ e
      rw [sqr_ev ht, ih', ← pow_mul]
      congr 1
      omega
    · rw [h]
      show ev s (mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))) = s ^ e
      rw [mulX_ev ht, sqr_ev ht, ih', ← pow_mul, ← pow_succ']
      congr 1
      omega

theorem hsubx_ev {p : ℕ} [Fact p.Prime] (s : ZMod p) (h : ℕ × ℕ × ℕ) :
    ev s (hsubx p h) = ev s h - s := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨h0, h1, h2⟩ := h
  simp only [ev, hsubx, ZMod.natCast_mod]
  rw [Nat.cast_add, Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one]
  ring

theorem detNZ_aux {p : ℕ} {a b c d e f g h i : ℕ}
    (hd : detNZ p (a, b, c) (d, e, f) (g, h, i) = true) (s : ZMod p)
    (e0 : (a : ZMod p) + b * s + c * s ^ 2 = 0) (e1 : (d : ZMod p) + e * s + f * s ^ 2 = 0)
    (e2 : (g : ZMod p) + h * s + i * s ^ 2 = 0) : False := by
  have hne : (a * e * i + b * f * g + c * d * h) % p ≠ (c * e * g + b * d * i + a * f * h) % p :=
    not_beq_true hd
  apply hne
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  linear_combination ((e : ZMod p) * i - f * h) * e0 + ((c : ZMod p) * h - b * i) * e1
    + ((b : ZMod p) * f - c * e) * e2

theorem detNZ_sound {p : ℕ} {q q1 q2 : ℕ × ℕ × ℕ} (hd : detNZ p q q1 q2 = true) (s : ZMod p)
    (e0 : ev s q = 0) (e1 : ev s q1 = 0) (e2 : ev s q2 = 0) : False := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨d, e, f⟩ := q1
  obtain ⟨g, h, i⟩ := q2
  exact detNZ_aux hd s e0 e1 e2

theorem check0_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] (h : check0 S A C p = true) (s : ZMod p) :
    ¬ ZRoot S A C s := by
  intro hs
  have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
  unfold check0 at h
  obtain ⟨hlt, hdet⟩ := Bool.and_eq_true_iff.mp h
  have hlt' : p < 1048576 := lt_of_blt hlt
  have h20 : p < 2 ^ 20 := lt_of_lt_of_eq hlt' (by norm_num)
  have ht : s ^ 3 = (((p - C % p) % p : ℕ) : ZMod p) + ((A % p : ℕ) : ZMod p) * s
      + ((S % p : ℕ) : ZMod p) * s ^ 2 := by
    simp only [ZMod.natCast_mod, cast_sub_mod]
    linear_combination hs'
  have hH : ev s (powX p ((p - C % p) % p) (A % p) (S % p) 20 p) = s := by
    rw [powX_ev ht 20 p h20, ZMod.pow_card]
  have e0 : ev s (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p)) = 0 := by
    rw [hsubx_ev, hH, sub_self]
  have e1 : ev s (mulX p ((p - C % p) % p) (A % p) (S % p)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p))) = 0 := by
    rw [mulX_ev ht, e0, mul_zero]
  have e2 : ev s (mulX p ((p - C % p) % p) (A % p) (S % p) (mulX p ((p - C % p) % p) (A % p) (S % p)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p)))) = 0 := by
    rw [mulX_ev ht, e1, mul_zero]
  exact detNZ_sound hdet s e0 e1 e2

/-! ### The list of roots modulo a prime -/

/-- rs is the strictly increasing list of all r < p that are roots modulo p. -/
def RootsSpec (S A C p : ℕ) (rs : List ℕ) : Prop :=
  rs.Pairwise (· < ·) ∧ ∀ r, r ∈ rs ↔ r < p ∧ IsRootMod S A C p r

theorem spec_of_zroot (S A C : ℕ) {p : ℕ} {rs : List ℕ} (hpw : rs.Pairwise (· < ·))
    (hlt : ∀ r ∈ rs, r < p)
    (hz : ∀ s : ZMod p, ZRoot S A C s ↔ ∃ r ∈ rs, s = (r : ZMod p)) : RootsSpec S A C p rs := by
  refine ⟨hpw, fun r => ⟨fun hr => ⟨hlt r hr, (isRootMod_iff S A C r).2 ((hz _).2 ⟨r, hr, rfl⟩)⟩, ?_⟩⟩
  rintro ⟨hrp, hr⟩
  obtain ⟨r', hr', he⟩ := (hz _).1 ((isRootMod_iff S A C r).1 hr)
  rw [(cast_inj_of_lt hrp (hlt r' hr')).1 he]
  exact hr'

theorem pw2 {a b : ℕ} (h1 : a < b) : [a, b].Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
  · intro x hx
    simp at hx
    subst hx
    exact h1
  · intro x hx
    simp at hx

theorem pw3 {a b c : ℕ} (h1 : a < b) (h2 : b < c) : [a, b, c].Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (pw2 h2)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact h1
  · exact lt_trans h1 h2

/-- **P1.** Soundness of rootsCheck at a prime p > 2. -/
theorem rootsCheck_sound (S A C : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {rs : List ℕ}
    (h : rootsCheck S A C p rs = true) : RootsSpec S A C p rs := by
  have : Fact p.Prime := ⟨hp⟩
  match rs, h with
  | [], h =>
    have h' : check0 S A C p = true := h
    refine ⟨List.Pairwise.nil, fun r => ⟨fun hr => by simp at hr, ?_⟩⟩
    rintro ⟨_, hr⟩
    exact absurd ((isRootMod_iff S A C r).1 hr) (check0_sound S A C h' _)
  | [r1], h =>
    have h' : (Nat.blt r1 p && check1 S A C p r1) = true := h
    obtain ⟨hlt, hc⟩ := Bool.and_eq_true_iff.mp h'
    have hlt' : r1 < p := lt_of_blt hlt
    refine spec_of_zroot S A C (List.pairwise_singleton _ _) ?_ ?_
    · intro r hr
      simp at hr
      subst hr
      exact hlt'
    · intro s
      rw [check1_sound S A C hp2 hc s]
      constructor
      · intro hs
        exact ⟨r1, by simp, hs⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        subst hr
        exact hs
  | [r1, r2], h =>
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 S A C p r1 r1 r2 || check3 S A C p r1 r2 r2))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h2p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h2p' : r2 < p := lt_of_blt h2p
    refine spec_of_zroot S A C (pw2 h12') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact lt_trans h12' h2p'
      · exact h2p'
    · intro s
      have hiff : ZRoot S A C s ↔ s = (r1 : ZMod p) ∨ s = (r2 : ZMod p) := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · rw [check3_sound S A C hc s]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rw [check3_sound S A C hc s]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
      rw [hiff]
      constructor
      · rintro (h | h)
        · exact ⟨r1, by simp, h⟩
        · exact ⟨r2, by simp, h⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        rcases hr with rfl | rfl
        · exact Or.inl hs
        · exact Or.inr hs
  | [r1, r2, r3], h =>
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 S A C p r1 r2 r3))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h23, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h3p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h23' : r2 < r3 := lt_of_blt h23
    have h3p' : r3 < p := lt_of_blt h3p
    refine spec_of_zroot S A C (pw3 h12' h23') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl | rfl
      · exact lt_trans h12' (lt_trans h23' h3p')
      · exact lt_trans h23' h3p'
      · exact h3p'
    · intro s
      rw [check3_sound S A C hc s]
      constructor
      · rintro (h | h | h)
        · exact ⟨r1, by simp, h⟩
        · exact ⟨r2, by simp, h⟩
        · exact ⟨r3, by simp, h⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
  | _ :: _ :: _ :: _ :: _, h => exact absurd (show false = true from h) (by decide)

/-! ### Tables over a range -/

/-- Lexicographic order on pairs (p, r). -/
def LexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- es is exactly the strictly sorted (by p, then r) list of all pairs (p, r) with p prime,
a ≤ p < b, r < p and r a root of the cubic modulo p. -/
def TableSpec (S A C a b : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Pairwise LexLt ∧
    ∀ e : ℕ × ℕ, e ∈ es ↔ (a ≤ e.1 ∧ e.1 < b ∧ e.1.Prime ∧ e.2 < e.1 ∧ IsRootMod S A C e.1 e.2)

theorem tableSpec_empty (S A C a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    TableSpec S A C a b [] := by
  refine ⟨List.Pairwise.nil, fun e => ⟨fun he => by simp at he, ?_⟩⟩
  rintro ⟨h1, h2, h3, _⟩
  exact absurd h3 (h _ h1 h2)

theorem tableSpec_append {S A C a b c : ℕ} {l1 l2 : List (ℕ × ℕ)} (h1 : TableSpec S A C a b l1)
    (h2 : TableSpec S A C b c l2) (hab : a ≤ b) (hbc : b ≤ c) : TableSpec S A C a c (l1 ++ l2) := by
  refine ⟨List.pairwise_append.2 ⟨h1.1, h2.1, fun x hx y hy => ?_⟩, fun e => ?_⟩
  · have hx' := (h1.2 x).1 hx
    have hy' := (h2.2 y).1 hy
    exact Or.inl (lt_of_lt_of_le hx'.2.1 hy'.1)
  · rw [List.mem_append, h1.2 e, h2.2 e]
    constructor
    · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
      · exact ⟨e1, lt_of_lt_of_le e2 hbc, e3⟩
      · exact ⟨le_trans hab e1, e2, e3⟩
    · rintro ⟨e1, e2, e3⟩
      by_cases hb : e.1 < b
      · exact Or.inl ⟨e1, hb, e3⟩
      · exact Or.inr ⟨not_lt.1 hb, e2, e3⟩

/-- The entries with first component n (a prime), given the list of roots modulo n. -/
theorem tableSpec_prime {S A C n : ℕ} (hn : n.Prime) {tw : List (ℕ × ℕ)} (htw : ∀ e ∈ tw, e.1 = n)
    (hrs : RootsSpec S A C n (tw.map Prod.snd)) : TableSpec S A C n (n + 1) tw := by
  refine ⟨?_, ?_⟩
  · have hp := List.pairwise_map.1 hrs.1
    refine List.Pairwise.imp_of_mem ?_ hp
    intro x y hx hy hxy
    exact Or.inr ⟨(htw x hx).trans (htw y hy).symm, hxy⟩
  · intro e
    constructor
    · intro he
      have h1 := htw e he
      have h2 := (hrs.2 e.2).1 (List.mem_map.2 ⟨e, he, rfl⟩)
      rw [h1]
      exact ⟨le_rfl, Nat.lt_succ_self n, hn, h2.1, h2.2⟩
    · rintro ⟨e1, e2, _, e4, e5⟩
      have h1 : e.1 = n := by omega
      rw [h1] at e4 e5
      obtain ⟨e', he', hs⟩ := List.mem_map.1 ((hrs.2 e.2).2 ⟨e4, e5⟩)
      have : e' = e := Prod.ext ((htw e' he').trans h1.symm) hs
      rw [← this]
      exact he'

theorem walk_succ (S A C Q fuel n : ℕ) (es : List (ℕ × ℕ)) :
    walk S A C Q (fuel + 1) n es =
      (bif coprimeB n Q then
        (rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n)))
      else walk S A C Q fuel (n + 2) es) := rfl

/-- **Soundness of the walk** (P1 + P2 combined): if primality in the range is characterised by coprimality
to Q, a successful walk from the odd number n proves that es is the complete sorted table for the primes
in [n, n + 2 * fuel). -/
theorem walk_sound (S A C Q : ℕ) (fuel : ℕ) : ∀ (n : ℕ) (es : List (ℕ × ℕ)), n % 2 = 1 → 2 < n →
    (∀ x, n ≤ x → x < n + 2 * fuel → (x.Prime ↔ Nat.gcd x Q = 1)) →
    walk S A C Q fuel n es = true → TableSpec S A C n (n + 2 * fuel) es := by
  induction fuel with
  | zero =>
    intro n es _ _ _ h
    have hes : es = [] := by
      cases es with
      | nil => rfl
      | cons a l => exact absurd (show false = true from h) (by decide)
    subst hes
    exact tableSpec_empty S A C _ _ (fun x h1 h2 => by omega)
  | succ fuel ih =>
    intro n es hodd hn hpr h
    rw [walk_succ] at h
    have hpr' : ∀ x, n + 2 ≤ x → x < n + 2 + 2 * fuel → (x.Prime ↔ Nat.gcd x Q = 1) :=
      fun x h1 h2 => hpr x (by omega) (by omega)
    have hn1 : ¬ (n + 1).Prime := by
      intro hp
      have := hp.eq_two_or_odd
      omega
    have hmid : TableSpec S A C (n + 1) (n + 2) [] :=
      tableSpec_empty S A C _ _ (fun x h1 h2 => by
        have : x = n + 1 := by omega
        rw [this]
        exact hn1)
    have hend : n + 2 * (fuel + 1) = n + 2 + 2 * fuel := by omega
    rw [hend]
    cases hcb : coprimeB n Q with
    | true =>
      rw [hcb] at h
      have h' : (rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))) = true := h
      obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp h'
      have hprime : n.Prime := (hpr n le_rfl (by omega)).2 (coprimeB_iff.1 hcb)
      have hrs := rootsCheck_sound S A C hprime hn hr
      have hrest := ih (n + 2) _ (by omega) (by omega) hpr' hw
      have htw : ∀ e ∈ es.takeWhile (fun e => Nat.beq e.1 n), e.1 = n := by
        intro e he
        have hb := List.mem_takeWhile_imp he
        exact eq_of_nbeq hb
      have h1 := tableSpec_prime hprime htw hrs
      have h2 := tableSpec_append hmid hrest (by omega) (by omega)
      have h3 := tableSpec_append h1 h2 (by omega) (by omega)
      rw [List.nil_append, List.takeWhile_append_dropWhile] at h3
      exact h3
    | false =>
      rw [hcb] at h
      have h' : walk S A C Q fuel (n + 2) es = true := h
      have hnp : ¬ n.Prime := by
        intro hp
        have := coprimeB_iff.2 ((hpr n le_rfl (by omega)).1 hp)
        rw [hcb] at this
        exact absurd this (by decide)
      have hrest := ih (n + 2) es (by omega) (by omega) hpr' h'
      have h0 : TableSpec S A C n (n + 1) [] :=
        tableSpec_empty S A C _ _ (fun x h1 h2 => by
          have : x = n := by omega
          rw [this]
          exact hnp)
      have h2 := tableSpec_append hmid hrest (by omega) (by omega)
      have h3 := tableSpec_append h0 h2 (by omega) (by omega)
      exact h3

/-! ### Primality by coprimality to a product of small primes -/

/-- **P2, generic form.** If Q is divisible by every prime < m and all its prime factors are < m',
then for m' ≤ x < m^2: x is prime iff gcd(x, Q) = 1. -/
theorem prime_iff_gcd {Q m m' : ℕ} (hm : ∀ q, q.Prime → q < m → q ∣ Q)
    (hQ : ∀ q, q.Prime → q ∣ Q → q < m') {x : ℕ} (h1 : m' ≤ x) (h2 : x < m * m) (hx : 2 ≤ x) :
    x.Prime ↔ Nat.gcd x Q = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hdvd : x ∣ Q := by
      rcases Nat.coprime_or_dvd_of_prime hp Q with h | h
      · exact absurd h hg
      · exact h
    have := hQ x hp hdvd
    omega
  · intro hg
    by_contra hnp
    have hq := Nat.minFac_prime (by omega : x ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
    have hlt : x.minFac < m := by
      by_contra hge
      have hge' : m ≤ x.minFac := not_lt.1 hge
      have : m * m ≤ x.minFac ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hge' hge'
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans this hsq) h2)
    have hd1 := hm _ hq hlt
    have hd2 := Nat.minFac_dvd x
    have hd := Nat.dvd_gcd hd2 hd1
    rw [hg] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.1 hd)

theorem tier_aux (L : List ℕ) (Q m m' b : ℕ) (hQ : Q = L.prod) (hL : ∀ a ∈ L, 0 < a ∧ a < m')
    (hall : ∀ q < m, 2 ≤ q → Q % q = 0 ∨ ∃ d < b, 2 ≤ d ∧ d < q ∧ q % d = 0) :
    (∀ q, q.Prime → q < m → q ∣ Q) ∧ (∀ q, q.Prime → q ∣ Q → q < m') := by
  constructor
  · intro q hq hqm
    rcases hall q hqm hq.two_le with h | ⟨d, _, hd2, hdq, hd⟩
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      rcases (Nat.dvd_prime hq).1 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · intro q hq hqQ
    rw [hQ] at hqQ
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hqQ
    have := hL a ha
    exact lt_of_le_of_lt (Nat.le_of_dvd this.1 hqa) this.2

/-- The primes ≤ 773. -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]

theorem tier19 : (∀ q, q.Prime → q < 23 → q ∣ Q19) ∧ (∀ q, q.Prime → q ∣ Q19 → q < 20) :=
  tier_aux [2, 3, 5, 7, 11, 13, 17, 19] Q19 23 20 23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem tier23 : (∀ q, q.Prime → q < 29 → q ∣ Q23) ∧ (∀ q, q.Prime → q ∣ Q23 → q < 24) :=
  tier_aux [2, 3, 5, 7, 11, 13, 17, 19, 23] Q23 29 24 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem tier773 : (∀ q, q.Prime → q < 787 → q ∣ Q773) ∧ (∀ q, q.Prime → q ∣ Q773 → q < 774) :=
  tier_aux smallPrimes Q773 787 774 29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The range of a chunk lies where coprimality to its Q characterises primality. -/
def TierOK (c : Chunk) : Prop :=
  (c.Q = Q19 ∧ 20 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 529) ∨
  (c.Q = Q23 ∧ 24 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 841) ∨
  (c.Q = Q773 ∧ 774 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 619369)

instance : DecidablePred TierOK := fun c => by
  unfold TierOK
  infer_instance

theorem tier_prime_iff {c : Chunk} (ht : TierOK c) {x : ℕ} (h1 : c.lo + 1 ≤ x)
    (h2 : x ≤ c.lo + 2 * c.len) : x.Prime ↔ Nat.gcd x c.Q = 1 := by
  rcases ht with ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩
  · rw [hQ]
    exact prime_iff_gcd tier19.1 tier19.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd tier23.1 tier23.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd tier773.1 tier773.2 (by omega) (by omega) (by omega)

/-! ### Gluing chunks -/

/-- The chunks are consecutive (numbers from lo, entry indices from s), start at even numbers and lie
in valid tiers. -/
def chainB : ℕ → ℕ → List Chunk → Bool
  | _, _, [] => true
  | lo, s, c :: cs =>
    decide (c.lo = lo ∧ c.s = s ∧ c.lo % 2 = 0 ∧ 2 < c.lo ∧ TierOK c) &&
      chainB (c.lo + 2 * c.len) (c.s + c.k) cs

def endLo : ℕ → List Chunk → ℕ
  | lo, [] => lo
  | _, c :: cs => endLo (c.lo + 2 * c.len) cs

def endS : ℕ → List Chunk → ℕ
  | s, [] => s
  | _, c :: cs => endS (c.s + c.k) cs

/-- **P3, generic form.** A chain of successfully checked chunks proves that the entries with indices in
[s, endS) are exactly the sorted table for the primes in (lo, endLo]. -/
theorem chain_sound (S A C : ℕ) (entry : ℕ → ℕ × ℕ) : ∀ (cs : List Chunk) (lo s : ℕ),
    chainB lo s cs = true → (∀ c ∈ cs, chunkCheck S A C entry c = true) →
    TableSpec S A C (lo + 1) (endLo lo cs + 1) ((List.range' s (endS s cs - s)).map entry) ∧
      lo ≤ endLo lo cs ∧ s ≤ endS s cs := by
  intro cs
  induction cs with
  | nil =>
    intro lo s _ _
    refine ⟨?_, le_rfl, le_rfl⟩
    show TableSpec S A C (lo + 1) (lo + 1) ((List.range' s (s - s)).map entry)
    rw [Nat.sub_self]
    exact tableSpec_empty S A C _ _ (fun x h1 h2 => by omega)
  | cons c cs ih =>
    intro lo s h hall
    have h' : (decide (c.lo = lo ∧ c.s = s ∧ c.lo % 2 = 0 ∧ 2 < c.lo ∧ TierOK c) &&
      chainB (c.lo + 2 * c.len) (c.s + c.k) cs) = true := h
    obtain ⟨hd, hrest⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨hlo, hs, hev, h2, ht⟩ := of_decide_eq_true hd
    subst hlo
    subst hs
    have hc : walk S A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry) = true :=
      hall c (by simp)
    have hw := walk_sound S A C c.Q c.len (c.lo + 1) _ (by omega) (by omega)
      (fun x h1 h2 => tier_prime_iff ht h1 (by omega)) hc
    obtain ⟨ih1, ih2, ih3⟩ := ih (c.lo + 2 * c.len) (c.s + c.k) hrest
      (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
    have e1 : c.lo + 1 + 2 * c.len = c.lo + 2 * c.len + 1 := by omega
    rw [e1] at hw
    refine ⟨?_, ?_, ?_⟩
    · show TableSpec S A C (c.lo + 1) (endLo (c.lo + 2 * c.len) cs + 1)
        ((List.range' c.s (endS (c.s + c.k) cs - c.s)).map entry)
      have hk : endS (c.s + c.k) cs - c.s = c.k + (endS (c.s + c.k) cs - (c.s + c.k)) := by omega
      rw [hk, ← List.range'_append_1, List.map_append]
      exact tableSpec_append hw ih1 (by omega) (by omega)
    · show c.lo ≤ endLo (c.lo + 2 * c.len) cs
      omega
    · show c.s ≤ endS (c.s + c.k) cs
      omega

end Elkies28.PTable
