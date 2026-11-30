/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib
import Elkies28.F2.Basic

/-!
# Soundness of the F_2 certificate checker

V is any commutative group of exponent 2 and cls : ℕ → V any map (column id ↦ class).  A row (a list of column ids) is
valid if the product of the classes of its entries is 1.  Main results: cls_eq_one_of_checks (phase 1: core + light
columns with core vectors), cls_eq_one_of_pivots (phase 2: plain triangular propagation), and the soundness lemmas for
the kernel-evaluated chunk checkers of Basic.lean.
-/

namespace Elkies28.F2

/-! ### Bool helpers -/

theorem bfalse_elim {P : Prop} (h : false = true) : P := Bool.noConfusion h

theorem brec_true {x b : Bool} (h : @Bool.rec (fun _ => Bool) false x b = true) : b = true ∧ x = true := by
  cases b
  · exact bfalse_elim h
  · exact ⟨rfl, h⟩

theorem bflip_false (p : Bool) : bflip p false = p := rfl
theorem bflip_tt : bflip true true = false := rfl
theorem bflip_ft : bflip false true = true := rfl

theorem beqb_true {a b : Bool} (h : beqb a b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact bfalse_elim h
  · exact bfalse_elim h
  · rfl

theorem fa_app {α : Type*} {P : α → Prop} {l1 l2 : List α} (h1 : ∀ x, x ∈ l1 → P x) (h2 : ∀ x, x ∈ l2 → P x) :
    ∀ x, x ∈ l1 ++ l2 → P x :=
  fun x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x)

variable {V : Type*} [CommGroup V]

/-- a row (list of column ids) is valid if its classes multiply to 1 -/
def RowValid (cls : ℕ → V) (r : List ℕ) : Prop := (r.map cls).prod = 1

theorem rowValid_singleton (cls : ℕ → V) (c : ℕ) : RowValid cls [c] ↔ cls c = 1 := by
  simp [RowValid]

/-- pw b x = x if b, else 1 -/
def pw (b : Bool) (x : V) : V := match b with
  | true => x
  | false => 1

theorem pw_true (x : V) : pw true x = x := rfl
theorem pw_false (x : V) : pw false x = 1 := rfl

/-- value of a core bit vector w: the product of the classes of the core columns j < k with bit j of w set -/
def val (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k w : ℕ) : V :=
  ∏ j ∈ Finset.range k, if w.testBit j = true then cls (g j).1 else 1

theorem val_zero (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k : ℕ) : val cls g k 0 = 1 := by
  unfold val
  exact Finset.prod_eq_one (fun j _ => by simp)

theorem val_xor (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k a b : ℕ) :
    val cls g k (Nat.xor a b) = val cls g k a * val cls g k b := by
  unfold val
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have hx : (Nat.xor a b).testBit j = (a.testBit j ^^ b.testBit j) := Nat.testBit_xor a b j
  rw [hx]
  cases a.testBit j <;> cases b.testBit j <;> simp [hV]

theorem val_two_pow (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k t : ℕ) (ht : t < k) : val cls g k (2 ^ t) = cls (g t).1 := by
  unfold val
  rw [Finset.prod_eq_single t]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr ht) h

theorem val_of_top (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k j : ℕ) (hj : j < k) (u : ℕ) (hu : Nat.shiftRight u j = 1)
    (hlow : ∀ i, i < j → cls (g i).1 = 1) : val cls g k u = cls (g j).1 := by
  have hu' : u >>> j = 1 := hu
  have hbit : ∀ i, u.testBit (j + i) = Nat.testBit 1 i := by
    intro i
    rw [← Nat.testBit_shiftRight, hu']
  unfold val
  rw [Finset.prod_eq_single j]
  · have h0 : u.testBit j = true := by
      have h1 := hbit 0
      rw [Nat.add_zero] at h1
      rw [h1]
      decide
    simp [h0]
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlow i hlt]
    · have hf : u.testBit i = false := by
        have h1 := hbit (i - j)
        rw [show j + (i - j) = i from by omega] at h1
        rw [h1]
        exact Bool.eq_false_iff.mpr (fun ht => by
          have h2 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
          omega)
      simp [hf]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

/-! ### the row check -/

theorem rowGo_nil (g : ℕ → ℕ × ℕ) (q : ℕ) (wp : Bool) (m tp : ℕ) (par : Bool) (acc : ℕ) :
    rowGo g q wp m [] tp par acc = @Bool.rec (fun _ => Bool) false (Nat.beq acc m) (beqb par wp) := rfl

theorem rowGo_cons (g : ℕ → ℕ × ℕ) (q : ℕ) (wp : Bool) (m c : ℕ) (row : List ℕ) (tp : ℕ) (par : Bool) (acc : ℕ) :
    rowGo g q wp m (c :: row) tp par acc =
      @Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false
          (rowGo g q wp m row (Nat.shiftRight tp 20) (bflip par (Nat.beq (Nat.land tp 1048575) q))
            (Nat.xor acc (g (Nat.land tp 1048575)).2))
          (Nat.beq (g (Nat.land tp 1048575)).1 c))
        (Nat.ble (Nat.land tp 1048575) q) := rfl

theorem aux1 (hV : ∀ x : V, x * x = 1) (c P A W : V) : c * P * A * (c * W) = P * (A * W) * 1 := by
  rw [mul_one]
  calc c * P * A * (c * W) = (c * c) * (P * (A * W)) := by ac_rfl
    _ = P * (A * W) := by rw [hV c, one_mul]

theorem aux2 (hV : ∀ x : V, x * x = 1) (c P A W : V) : c * P * A * 1 = P * (A * W) * (c * W) := by
  rw [mul_one]
  calc c * P * A = (W * W) * (c * P * A) := by rw [hV W, one_mul]
    _ = P * (A * W) * (c * W) := by ac_rfl

/-- Invariant of the row check.  v is the valuation of core vectors, X the defect of the claim for index q. -/
theorem rowGo_sound (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (v : ℕ → V)
    (hvx : ∀ a b : ℕ, v (Nat.xor a b) = v a * v b) (q : ℕ) (wp : Bool) (m : ℕ)
    (hcl : ∀ t : ℕ, t < q → cls (g t).1 = v (g t).2) :
    ∀ (row : List ℕ) (tp : ℕ) (par : Bool) (acc : ℕ), rowGo g q wp m row tp par acc = true →
      (row.map cls).prod * v acc * pw par (cls (g q).1 * v (g q).2)
        = v m * pw wp (cls (g q).1 * v (g q).2) := by
  intro row
  induction row with
  | nil =>
    intro tp par acc h
    rw [rowGo_nil] at h
    obtain ⟨h1, h2⟩ := brec_true h
    have hpar : par = wp := beqb_true h1
    have hacc : acc = m := Nat.eq_of_beq_eq_true h2
    rw [hpar, hacc]
    simp
  | cons c row ih =>
    intro tp par acc h
    rw [rowGo_cons] at h
    obtain ⟨hle, h1⟩ := brec_true h
    obtain ⟨hid, h2⟩ := brec_true h1
    have hid' : (g (Nat.land tp 1048575)).1 = c := Nat.eq_of_beq_eq_true hid
    have hle' : Nat.land tp 1048575 ≤ q := Nat.le_of_ble_eq_true hle
    have h3 := ih _ _ _ h2
    rw [hvx] at h3
    rw [List.map_cons, List.prod_cons, ← h3, ← hid']
    cases hb : Nat.beq (Nat.land tp 1048575) q with
    | true =>
      have htq : Nat.land tp 1048575 = q := Nat.eq_of_beq_eq_true hb
      rw [htq]
      cases par with
      | true =>
        rw [bflip_tt, pw_true, pw_false]
        exact aux1 hV _ _ _ _
      | false =>
        rw [bflip_ft, pw_true, pw_false]
        exact aux2 hV _ _ _ _
    | false =>
      have hlt : Nat.land tp 1048575 < q := lt_of_le_of_ne hle' (Nat.ne_of_beq_eq_false hb)
      rw [bflip_false, hcl _ hlt]
      ac_rfl

/-- index q has a pivot row: a valid row all of whose entries have index ≤ q, an odd number of them equal to q,
whose core vectors XOR to 0 -/
def PivotOK (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (q : ℕ) : Prop :=
  ∃ (row : List ℕ) (tp : ℕ), RowValid cls row ∧ rowGo g q true 0 row tp false 0 = true

/-- m is the core vector of a valid row with all entries of index < N -/
def RedOK (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (N m : ℕ) : Prop :=
  ∃ (row : List ℕ) (tp : ℕ), RowValid cls row ∧ rowGo g N false m row tp false 0 = true

/-- some combination of the rows of M has top bit j -/
def LUOK (M : List (List ℕ)) (j : ℕ) : Prop := ∃ x : ℕ, Nat.shiftRight (xorSel M x) j = 1

theorem claims_of_pivots (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (v : ℕ → V) (hv0 : v 0 = 1)
    (hvx : ∀ a b : ℕ, v (Nat.xor a b) = v a * v b) (k N : ℕ)
    (hbase : ∀ t, t < k → cls (g t).1 = v (g t).2)
    (hpiv : ∀ q, k ≤ q → q < N → PivotOK cls g q) : ∀ t, t < N → cls (g t).1 = v (g t).2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    by_cases hk : q < k
    · exact hbase q hk
    · obtain ⟨row, tp, hrow, hgo⟩ := hpiv q (not_lt.mp hk) hq
      have h := rowGo_sound hV cls g v hvx q true 0 (fun t ht => ih t ht (lt_trans ht hq)) row tp false 0 hgo
      rw [show (row.map cls).prod = 1 from hrow, hv0] at h
      simp only [pw_true, pw_false, one_mul, mul_one] at h
      calc cls (g q).1 = cls (g q).1 * (v (g q).2 * v (g q).2) := by rw [hV, mul_one]
        _ = (cls (g q).1 * v (g q).2) * v (g q).2 := by rw [mul_assoc]
        _ = v (g q).2 := by rw [← h, one_mul]

theorem red_sound (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (v : ℕ → V) (hv0 : v 0 = 1)
    (hvx : ∀ a b : ℕ, v (Nat.xor a b) = v a * v b) (N m : ℕ)
    (hcl : ∀ t, t < N → cls (g t).1 = v (g t).2) (h : RedOK cls g N m) : v m = 1 := by
  obtain ⟨row, tp, hrow, hgo⟩ := h
  have h := rowGo_sound hV cls g v hvx N false m hcl row tp false 0 hgo
  rw [show (row.map cls).prod = 1 from hrow, hv0] at h
  simp only [pw_false, mul_one] at h
  exact h.symm

theorem v_brec (v : ℕ → V) (a b : ℕ) (c : Bool) (ha : v a = 1) (hb : v b = 1) :
    v (@Bool.rec (fun _ => ℕ) a b c) = 1 := by
  cases c
  · exact ha
  · exact hb

theorem selBlock_cons (m : ℕ) (b : List ℕ) (w : ℕ) : selBlock (m :: b) w =
    @Bool.rec (fun _ => ℕ) (Nat.xor m (selBlock b (Nat.shiftRight w 1))) (selBlock b (Nat.shiftRight w 1))
      (Nat.beq (Nat.land w 1) 0) := rfl

theorem selBlock_sound (v : ℕ → V) (hv0 : v 0 = 1) (hvx : ∀ a b : ℕ, v (Nat.xor a b) = v a * v b) :
    ∀ (b : List ℕ), (∀ m, m ∈ b → v m = 1) → ∀ w : ℕ, v (selBlock b w) = 1 := by
  intro b
  induction b with
  | nil => intro _ w; exact hv0
  | cons m b ih =>
    intro h w
    have hm : v m = 1 := h m (List.Mem.head _)
    have ih' := ih (fun m' hm' => h m' (List.Mem.tail _ hm'))
    rw [selBlock_cons]
    exact v_brec v _ _ _ (by rw [hvx, hm, ih', one_mul]) (ih' _)

theorem xorSel_cons (b : List ℕ) (M : List (List ℕ)) (x : ℕ) : xorSel (b :: M) x =
    @Bool.rec (fun _ => ℕ)
      (Nat.xor (selBlock b (Nat.land x 18446744073709551615)) (xorSel M (Nat.shiftRight x 64))) 0 (Nat.beq x 0) := rfl

theorem xorSel_sound (v : ℕ → V) (hv0 : v 0 = 1) (hvx : ∀ a b : ℕ, v (Nat.xor a b) = v a * v b) :
    ∀ (M : List (List ℕ)), (∀ b, b ∈ M → ∀ m, m ∈ b → v m = 1) → ∀ x : ℕ, v (xorSel M x) = 1 := by
  intro M
  induction M with
  | nil => intro _ x; exact hv0
  | cons b M ih =>
    intro h x
    have hb := selBlock_sound v hv0 hvx b (h b (List.Mem.head _))
    have ih' := ih (fun b' hb' => h b' (List.Mem.tail _ hb'))
    rw [xorSel_cons]
    exact v_brec v _ _ _ (by rw [hvx, hb, ih', one_mul]) hv0

theorem core_one (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k : ℕ) (M : List (List ℕ))
    (hM : ∀ b, b ∈ M → ∀ m, m ∈ b → val cls g k m = 1) (hlu : ∀ j, j < k → LUOK M j) :
    ∀ j, j < k → cls (g j).1 = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    obtain ⟨x, hx⟩ := hlu j hj
    have hu : val cls g k (xorSel M x) = 1 :=
      xorSel_sound (val cls g k) (val_zero cls g k) (val_xor hV cls g k) M hM x
    rw [val_of_top cls g k j hj _ hx (fun i hi => ih i hi (lt_trans hi hj))] at hu
    exact hu

theorem coreCheck_sound (g : ℕ → ℕ × ℕ) : ∀ k : ℕ, coreCheck g k = true → ∀ t, t < k → (g t).2 = 2 ^ t := by
  intro k
  induction k with
  | zero => intro _ t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ k ih =>
    intro h t ht
    obtain ⟨h1, h2⟩ := brec_true (show @Bool.rec (fun _ => Bool) false (coreCheck g k)
      (Nat.beq (g k).2 (Nat.shiftLeft 1 k)) = true from h)
    rcases Nat.lt_or_ge t k with hlt | hge
    · exact ih h2 t hlt
    · have e : t = k := by omega
      rw [e, Nat.eq_of_beq_eq_true h1]
      exact Nat.one_shiftLeft k

/-- **Phase 1.**  Core columns t < k (w_t = 2^t), light columns k ≤ t < N with pivot rows, a list M of core vectors
of valid rows, and for every j < k a combination of M with top bit j: every column of the store has class 1. -/
theorem cls_eq_one_of_checks (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (k N : ℕ)
    (hcore : coreCheck g k = true)
    (hpiv : ∀ q, k ≤ q → q < N → PivotOK cls g q)
    (M : List (List ℕ)) (hM : ∀ b, b ∈ M → ∀ m, m ∈ b → RedOK cls g N m)
    (hlu : ∀ j, j < k → LUOK M j) : ∀ t, t < N → cls (g t).1 = 1 := by
  have hc := coreCheck_sound g k hcore
  have hbase : ∀ t, t < k → cls (g t).1 = val cls g k (g t).2 := fun t ht => by
    rw [hc t ht, val_two_pow cls g k t ht]
  have hcl := claims_of_pivots hV cls g (val cls g k) (val_zero cls g k) (val_xor hV cls g k) k N hbase hpiv
  have hMv : ∀ b, b ∈ M → ∀ m, m ∈ b → val cls g k m = 1 := fun b hb m hm =>
    red_sound hV cls g (val cls g k) (val_zero cls g k) (val_xor hV cls g k) N m hcl (hM b hb m hm)
  have hone := core_one hV cls g k M hMv hlu
  intro t ht
  rw [hcl t ht]
  unfold val
  exact Finset.prod_eq_one (fun j hj => by simp [hone j (Finset.mem_range.mp hj)])

/-- **Phase 2.**  Plain triangular propagation: columns t < N1 are known, every N1 ≤ q < N has a pivot row
(checked against the store with the core vectors forgotten). -/
theorem cls_eq_one_of_pivots (hV : ∀ x : V, x * x = 1) (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (N1 N : ℕ)
    (hbase : ∀ t, t < N1 → cls (g t).1 = 1)
    (hpiv : ∀ q, N1 ≤ q → q < N → PivotOK cls (idOnly g) q) : ∀ t, t < N → cls (g t).1 = 1 := by
  have h := claims_of_pivots hV cls (idOnly g) (fun _ => (1 : V)) rfl (fun _ _ => (one_mul (1 : V)).symm) N1 N
    (fun t ht => hbase t ht) hpiv
  intro t ht
  exact h t ht

/-! ### soundness of the chunk checkers -/

theorem rowStep_true {chk : List ℕ → ℕ → Bool} {ih : List (List ℕ) → List ℕ → Bool} {rows : List (List ℕ)}
    {trs : List ℕ} (h : rowStep chk ih rows trs = true) :
    ∃ r rs tp tps, rows = r :: rs ∧ trs = tp :: tps ∧ chk r tp = true ∧ ih rs tps = true := by
  cases rows with
  | nil => exact bfalse_elim h
  | cons r rs =>
    cases trs with
    | nil => exact bfalse_elim h
    | cons tp tps =>
      have h' := brec_true (show @Bool.rec (fun _ => Bool) false (ih rs tps) (chk r tp) = true from h)
      exact ⟨r, rs, tp, tps, rfl, rfl, h'.1, h'.2⟩

theorem pivChunk_sound (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (qLast : ℕ) :
    ∀ (len : ℕ) (rows : List (List ℕ)) (trs : List ℕ), (∀ r, r ∈ rows → RowValid cls r) →
      pivChunkCheck g qLast len rows trs = true → ∀ n, n < len → PivotOK cls g (qLast - n) := by
  intro len
  induction len with
  | zero => intro _ _ _ _ n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ len ih =>
    intro rows trs hrows h n hn
    have h1 : rowStep (fun r tp => rowGo g (Nat.sub qLast len) true 0 r tp false 0) (pivChunkCheck g qLast len)
        rows trs = true := h
    obtain ⟨r, rs, tp, tps, hr, _, hgo, hrest⟩ := rowStep_true h1
    subst hr
    rcases Nat.lt_or_ge n len with hlt | hge
    · exact ih rs tps (fun r' hr' => hrows r' (List.Mem.tail _ hr')) hrest n hlt
    · have e : n = len := by omega
      subst e
      exact Exists.intro r (Exists.intro tp (And.intro (hrows r (List.Mem.head _)) hgo))

theorem redBlock_sound (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (N : ℕ) :
    ∀ (b : List ℕ) (cont : List (List ℕ) → List ℕ → Bool) (rows : List (List ℕ)) (trs : List ℕ),
      (∀ r, r ∈ rows → RowValid cls r) → redBlock g N b cont rows trs = true →
      (∀ m, m ∈ b → RedOK cls g N m) ∧
        ∃ (rows' : List (List ℕ)) (trs' : List ℕ), (∀ r, r ∈ rows' → RowValid cls r) ∧ cont rows' trs' = true := by
  intro b
  induction b with
  | nil =>
    intro cont rows trs hrows h
    exact ⟨fun m hm => (by cases hm), rows, trs, hrows, h⟩
  | cons m b ih =>
    intro cont rows trs hrows h
    have h1 : rowStep (fun r tp => rowGo g N false m r tp false 0) (redBlock g N b cont) rows trs = true := h
    obtain ⟨r, rs, tp, tps, hr, _, hgo, hrest⟩ := rowStep_true h1
    subst hr
    obtain ⟨hb, rows', trs', hrows', hc⟩ := ih cont rs tps (fun r' hr' => hrows r' (List.Mem.tail _ hr')) hrest
    refine ⟨fun m' hm' => ?_, rows', trs', hrows', hc⟩
    rcases List.mem_cons.mp hm' with e | hm''
    · rw [e]
      exact Exists.intro r (Exists.intro tp (And.intro (hrows r (List.Mem.head _)) hgo))
    · exact hb m' hm''

theorem redChunk_sound (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (N : ℕ) :
    ∀ (bs : List (List ℕ)) (rows : List (List ℕ)) (trs : List ℕ), (∀ r, r ∈ rows → RowValid cls r) →
      redChunkCheck g N bs rows trs = true → ∀ b, b ∈ bs → ∀ m, m ∈ b → RedOK cls g N m := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ b hb; cases hb
  | cons b bs ih =>
    intro rows trs hrows h b' hb'
    have h1 : redBlock g N b (redChunkCheck g N bs) rows trs = true := h
    obtain ⟨hb, rows', trs', hrows', hc⟩ := redBlock_sound cls g N b _ rows trs hrows h1
    rcases List.mem_cons.mp hb' with e | hb''
    · rw [e]; exact hb
    · exact ih rows' trs' hrows' hc b' hb''

theorem luChunk_sound (M : List (List ℕ)) (jLast : ℕ) :
    ∀ (len : ℕ) (xs : List ℕ), luChunkCheck M jLast len xs = true → ∀ n, n < len → LUOK M (jLast - n) := by
  intro len
  induction len with
  | zero => intro _ _ n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ len ih =>
    intro xs h n hn
    have h1 : luStep M (Nat.sub jLast len) (luChunkCheck M jLast len) xs = true := h
    cases xs with
    | nil => exact bfalse_elim h1
    | cons x xt =>
      obtain ⟨hb, hrest⟩ := brec_true (show @Bool.rec (fun _ => Bool) false (luChunkCheck M jLast len xt)
        (Nat.beq (Nat.shiftRight (xorSel M x) (Nat.sub jLast len)) 1) = true from h1)
      rcases Nat.lt_or_ge n len with hlt | hge
      · exact ih xt hrest n hlt
      · have e : n = len := by omega
        subst e
        exact Exists.intro x (Nat.eq_of_beq_eq_true hb)

theorem covEntry_true {f : ℕ → ℕ} {g : ℕ → ℕ × ℕ} {N i : ℕ} {ih : ℕ → List ℕ → Bool} {tp : ℕ} {tps : List ℕ}
    (h : covEntry f g N i ih tp tps = true) :
    (∃ t, t < N ∧ (g t).1 = f i) ∧ ih (Nat.shiftRight tp 20) tps = true := by
  obtain ⟨h1, h2⟩ := brec_true (show @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false (ih (Nat.shiftRight tp 20) tps)
      (Nat.beq (g (Nat.land tp 1048575)).1 (f i)))
    (Nat.ble (Nat.succ (Nat.land tp 1048575)) N) = true from h)
  obtain ⟨h3, h4⟩ := brec_true h2
  exact ⟨⟨Nat.land tp 1048575, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h1), Nat.eq_of_beq_eq_true h3⟩, h4⟩

theorem covStep_true {f : ℕ → ℕ} {g : ℕ → ℕ × ℕ} {N i : ℕ} {ih : ℕ → List ℕ → Bool} {tp : ℕ} {tps : List ℕ}
    (h : covStep f g N i ih tp tps = true) :
    (∃ t, t < N ∧ (g t).1 = f i) ∧ ∃ (tp' : ℕ) (tps' : List ℕ), ih tp' tps' = true := by
  have h1 : @Bool.rec (fun _ => Bool) (covEntry f g N i ih tp tps)
      (@List.rec ℕ (fun _ => Bool) false (fun tp' tps' _ => covEntry f g N i ih tp' tps') tps)
      (Nat.beq tp 1) = true := h
  cases hb : Nat.beq tp 1 with
  | false =>
    rw [hb] at h1
    obtain ⟨a, b⟩ := covEntry_true (show covEntry f g N i ih tp tps = true from h1)
    exact ⟨a, _, _, b⟩
  | true =>
    rw [hb] at h1
    cases tps with
    | nil => exact bfalse_elim h1
    | cons tp' tps' =>
      obtain ⟨a, b⟩ := covEntry_true (show covEntry f g N i ih tp' tps' = true from h1)
      exact ⟨a, _, _, b⟩

theorem coverCheck_sound (f : ℕ → ℕ) (g : ℕ → ℕ × ℕ) (N iLast : ℕ) :
    ∀ (len tp : ℕ) (tps : List ℕ), coverCheck f g N iLast len tp tps = true →
      ∀ n, n < len → ∃ t, t < N ∧ (g t).1 = f (iLast - n) := by
  intro len
  induction len with
  | zero => intro _ _ _ n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ len ih =>
    intro tp tps h n hn
    have h1 : covStep f g N (Nat.sub iLast len) (coverCheck f g N iLast len) tp tps = true := h
    obtain ⟨a, tp', tps', hrest⟩ := covStep_true h1
    rcases Nat.lt_or_ge n len with hlt | hge
    · exact ih tp' tps' hrest n hlt
    · have e : n = len := by omega
      subst e
      exact a

theorem cover_one (cls : ℕ → V) (g : ℕ → ℕ × ℕ) (N c : ℕ) (hall : ∀ t, t < N → cls (g t).1 = 1)
    (h : ∃ t, t < N ∧ (g t).1 = c) : cls c = 1 := by
  obtain ⟨t, ht, e⟩ := h
  rw [← e]
  exact hall t ht

end Elkies28.F2

#print axioms Elkies28.F2.cls_eq_one_of_checks
#print axioms Elkies28.F2.cls_eq_one_of_pivots
#print axioms Elkies28.F2.pivChunk_sound
#print axioms Elkies28.F2.redChunk_sound
#print axioms Elkies28.F2.luChunk_sound
#print axioms Elkies28.F2.coverCheck_sound
