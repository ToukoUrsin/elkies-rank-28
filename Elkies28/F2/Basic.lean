/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Kernel-evaluable checker for the F_2 linear-algebra certificate ("claims + local checks").
No Mathlib.  Everything is written with explicit recursors: structural recursion costs twice as much in the kernel,
every long loop has a named step function (one delta step per iteration), no long chains of unevaluated terms.
-/
namespace Elkies28.F2

/-- The store: a binary trie, index bits consumed from the least significant one.  A leaf holds (column id, core vector). -/
inductive Store where
  | leaf (id w : Nat)
  | node (l r : Store)

noncomputable def Store.get (S : Store) : Nat → Nat × Nat :=
  @Store.rec (fun _ => Nat → Nat × Nat) (fun id w _ => (id, w))
    (fun _ _ ihl ihr i => @Bool.rec (fun _ => Nat × Nat) (ihr (Nat.shiftRight i 1)) (ihl (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)) S

/-- the same store with all core vectors forgotten (phase 2: plain triangular propagation) -/
noncomputable def idOnly (g : Nat → Nat × Nat) (t : Nat) : Nat × Nat := ((g t).1, 0)

/-- bflip par b = par if b = false, not par if b = true -/
noncomputable def bflip (par b : Bool) : Bool :=
  @Bool.rec (fun _ => Bool) par (@Bool.rec (fun _ => Bool) true false par) b

/-- Bool equality -/
noncomputable def beqb (a b : Bool) : Bool :=
  @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false b) b a

/-- Row check.  row = column ids; tp = the store indices of the entries, 20 bits each, first entry lowest.
Checks for every entry (c, t): t ≤ q and id_t = c; at the end: (number of entries with t = q is odd) = wp and
the XOR of all w_t equals m. -/
noncomputable def rowGo (g : Nat → Nat × Nat) (q : Nat) (wp : Bool) (m : Nat) (row : List Nat) : Nat → Bool → Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool → Nat → Bool)
    (fun _ par acc => @Bool.rec (fun _ => Bool) false (Nat.beq acc m) (beqb par wp))
    (fun c _ ih tp par acc =>
      @Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false
          (ih (Nat.shiftRight tp 20) (bflip par (Nat.beq (Nat.land tp 1048575) q))
            (Nat.xor acc (g (Nat.land tp 1048575)).2))
          (Nat.beq (g (Nat.land tp 1048575)).1 c))
        (Nat.ble (Nat.land tp 1048575) q))
    row

/-- one step of a loop over (row, packed indices) pairs -/
noncomputable def rowStep (chk : List Nat → Nat → Bool) (ih : List (List Nat) → List Nat → Bool)
    (rows : List (List Nat)) (trs : List Nat) : Bool :=
  @List.rec (List Nat) (fun _ => Bool) false
    (fun r rs _ => @List.rec Nat (fun _ => Bool) false
      (fun tp tps _ => @Bool.rec (fun _ => Bool) false (ih rs tps) (chk r tp)) trs) rows

noncomputable def pivStep (g : Nat → Nat × Nat) (q : Nat) (ih : List (List Nat) → List Nat → Bool)
    (rows : List (List Nat)) (trs : List Nat) : Bool :=
  rowStep (fun r tp => rowGo g q true 0 r tp false 0) ih rows trs

/-- pivot rows: the i-th row (i = 0 .. len-1) is the pivot row of store index qLast - (len - 1 - i) -/
noncomputable def pivChunkCheck (g : Nat → Nat × Nat) (qLast len : Nat) : List (List Nat) → List Nat → Bool :=
  @Nat.rec (fun _ => List (List Nat) → List Nat → Bool) (fun _ _ => true)
    (fun n ih rows trs => pivStep g (Nat.sub qLast n) ih rows trs) len

noncomputable def redStep (g : Nat → Nat × Nat) (N m : Nat) (ih : List (List Nat) → List Nat → Bool)
    (rows : List (List Nat)) (trs : List Nat) : Bool :=
  rowStep (fun r tp => rowGo g N false m r tp false 0) ih rows trs

noncomputable def redBlock (g : Nat → Nat × Nat) (N : Nat) (b : List Nat) (cont : List (List Nat) → List Nat → Bool) :
    List (List Nat) → List Nat → Bool :=
  @List.rec Nat (fun _ => List (List Nat) → List Nat → Bool) cont
    (fun m _ ih rows trs => redStep g N m ih rows trs) b

/-- basis rows: bs = blocks of expected core vectors m; the j-th row must reduce to the j-th m -/
noncomputable def redChunkCheck (g : Nat → Nat × Nat) (N : Nat) (bs : List (List Nat)) : List (List Nat) → List Nat → Bool :=
  @List.rec (List Nat) (fun _ => List (List Nat) → List Nat → Bool) (fun _ _ => true)
    (fun b _ ih rows trs => redBlock g N b ih rows trs) bs

/-- XOR of the elements of b selected by the bits of w (element e ↔ bit e) -/
noncomputable def selBlock (b : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => 0)
    (fun m _ ih w => @Bool.rec (fun _ => Nat) (Nat.xor m (ih (Nat.shiftRight w 1))) (ih (Nat.shiftRight w 1))
      (Nat.beq (Nat.land w 1) 0)) b

/-- XOR of the rows of M (blocks of at most 64) selected by x: block number b uses bits 64 b .. 64 b + 63 of x -/
noncomputable def xorSel (M : List (List Nat)) : Nat → Nat :=
  @List.rec (List Nat) (fun _ => Nat → Nat) (fun _ => 0)
    (fun b _ ih x => @Bool.rec (fun _ => Nat)
      (Nat.xor (selBlock b (Nat.land x 18446744073709551615)) (ih (Nat.shiftRight x 64))) 0 (Nat.beq x 0)) M

noncomputable def luStep (M : List (List Nat)) (j : Nat) (ih : List Nat → Bool) (xs : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) false
    (fun x xt _ => @Bool.rec (fun _ => Bool) false (ih xt) (Nat.beq (Nat.shiftRight (xorSel M x) j) 1)) xs

/-- LU rows: the i-th selector x gives a combination of rows of M with top bit qLast - (len - 1 - i) -/
noncomputable def luChunkCheck (M : List (List Nat)) (jLast len : Nat) : List Nat → Bool :=
  @Nat.rec (fun _ => List Nat → Bool) (fun _ => true) (fun n ih xs => luStep M (Nat.sub jLast n) ih xs) len

noncomputable def coreStep (g : Nat → Nat × Nat) (t : Nat) (ih : Bool) : Bool :=
  @Bool.rec (fun _ => Bool) false ih (Nat.beq (g t).2 (Nat.shiftLeft 1 t))

/-- core columns: w_t = 2^t for t < k -/
noncomputable def coreCheck (g : Nat → Nat × Nat) (k : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun t ih => coreStep g t ih) k

noncomputable def covEntry (f : Nat → Nat) (g : Nat → Nat × Nat) (N i : Nat) (ih : Nat → List Nat → Bool)
    (tp : Nat) (tps : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false (ih (Nat.shiftRight tp 20) tps)
      (Nat.beq (g (Nat.land tp 1048575)).1 (f i)))
    (Nat.ble (Nat.succ (Nat.land tp 1048575)) N)

noncomputable def covStep (f : Nat → Nat) (g : Nat → Nat × Nat) (N i : Nat) (ih : Nat → List Nat → Bool)
    (tp : Nat) (tps : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (covEntry f g N i ih tp tps)
    (@List.rec Nat (fun _ => Bool) false (fun tp' tps' _ => covEntry f g N i ih tp' tps') tps)
    (Nat.beq tp 1)

/-- cover: for i = iLast - (len-1) .. iLast the column id f i sits in the store at an index < N.
Indices are packed 20 bits each with a sentinel 1 above the last one; start with tp = 1. -/
noncomputable def coverCheck (f : Nat → Nat) (g : Nat → Nat × Nat) (N iLast len : Nat) : Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → Bool) (fun _ _ => true)
    (fun n ih tp tps => covStep f g N (Nat.sub iLast n) ih tp tps) len

/-! ### demo row format: one packed literal per row, 42-bit column ids, first entry lowest, ids nonzero -/

noncomputable def unpackRow (x : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih x => @Bool.rec (fun _ => List Nat) (Nat.land x 4398046511103 :: ih (Nat.shiftRight x 42)) []
      (Nat.beq x 0)) 64 x

noncomputable def rowsOf (lits : List Nat) : List (List Nat) :=
  @List.rec Nat (fun _ => List (List Nat)) [] (fun x _ ih => unpackRow x :: ih) lits

noncomputable def lstGet (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun n _ => ih n) i) l

/-- i-th 42-bit field of a table of literals holding 64 fields each (tests only) -/
noncomputable def tblGet (tbl : List Nat) (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (lstGet tbl (Nat.shiftRight i 6)) (Nat.mul 42 (Nat.land i 63))) 4398046511103

end Elkies28.F2
