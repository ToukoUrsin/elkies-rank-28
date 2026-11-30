/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
The concrete bad-prime specification (primes over 2, 3, 5, 7, 11, 13, 17, 19) for the row checker of
Elkies28/Rel/Check.lean.  Core Lean only (kernel-evaluable).  Soundness: Elkies28/Rel/BadSound.lean (+ BadAdapter.lean).

Column ids: 32 p + j, for the prime Q_j = Elkies28.BadKD.P<p>.Q<j>.
* p = 2, 17, 19 ((p) = Q1 Q2^2) and p = 7, 11, 13 ((p) = Q1 Q2, N Q2 = p^2): j = 1 for Q1 (the prime of the root R_p of the
  cubic in Z_p), j = 2 for Q2.
* p = 3, 5 ((p) = Q1 Q2 Q3): j = 1, 2, 3 for the three roots of the cubic in Z_p, in the order
  3: 568, 382, 511 mod 3^6;  5: 6007, 12248, 12998 mod 5^6   (= BadKD's Rk1, Rk2, Rk3).
The hint of a linear relation B θ - a is the list of the twelve valuations n = v_p(B R - a), 8 bits each, in the order
2, 3 (three roots), 5 (three roots), 7, 11, 13, 17, 19.  The multiplicity of the prime of the root R in (B θ - a) is n; the
multiplicity of Q2 is (v_p(N) - n) / f2.
-/
import Elkies28.Rel.Check

namespace Elkies28.Rel

/-- The roots of the cubic in Z_p, to the precision of Elkies28.BadKD (2^65, 3^41, 5^28, 7^23, 11^19, 13^18, 17^16, 19^16):
R2 = BadKD.P2.Rk, R30, R31, R32 = BadKD.P3.Rk1, Rk2, Rk3, R50, R51, R52 = BadKD.P5.Rk1, Rk2, Rk3, R7 = BadKD.P7.Rk, ... -/
def R2 : Nat := 15649476776909805755
def R30 : Nat := 13306619612655781471
def R31 : Nat := 35598089547300133651
def R32 : Nat := 24041283594385657687
def R50 : Nat := 8941145729883271632
def R51 : Nat := 6485751300080262248
def R52 : Nat := 21826005954655606748
def R7 : Nat := 23524941289186963216
def R11 : Nat := 4655775633160384797
def R13 : Nat := 83837371153057441511
def R17 : Nat := 24937201059539394084
def R19 : Nat := 157150132915535378396

def odd (n : Nat) : Bool := Nat.beq (Nat.land n 1) 1

def consIf (b : Bool) (c : Nat) (t : List Nat) : List Nat := bif b then c :: t else t

/-- (B R - a) mod p^(n+1), as a natural number. -/
def resid (p R a B n : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul B R) (Nat.sub (Nat.pow p (Nat.succ n)) (Nat.mod a (Nat.pow p (Nat.succ n)))))
    (Nat.pow p (Nat.succ n))

/-- n < k and v_p(B R - a) = n. -/
def valOK (p R k a B n : Nat) : Bool :=
  Nat.blt n k && (Nat.blt 0 (resid p R a B n) && Nat.beq (Nat.mod (resid p R a B n) (Nat.pow p n)) 0)

/-- The 8-bit field of the hint at bit offset i. -/
def hf (h i : Nat) : Nat := Nat.land (Nat.shiftRight h i) 255

def badOKc (a B : Nat) (_fs : List Nat) (h : Nat) : Bool :=
  valOK 2 R2 65 a B (hf h 0) && (valOK 3 R30 41 a B (hf h 8) && (valOK 3 R31 41 a B (hf h 16) &&
  (valOK 3 R32 41 a B (hf h 24) && (valOK 5 R50 28 a B (hf h 32) && (valOK 5 R51 28 a B (hf h 40) &&
  (valOK 5 R52 28 a B (hf h 48) && (valOK 7 R7 23 a B (hf h 56) && (valOK 11 R11 19 a B (hf h 64) &&
  (valOK 13 R13 18 a B (hf h 72) && (valOK 17 R17 16 a B (hf h 80) && valOK 19 R19 16 a B (hf h 88)))))))))))

/-- Columns of a prime with (p) = Q1 Q2^2: multiplicities n and f - n. -/
def rowTwo1 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.sub f n)) c2 t)

/-- Columns of a prime with (p) = Q1 Q2, N Q2 = p^2: multiplicities n and (f - n) / 2. -/
def rowTwo2 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.div (Nat.sub f n) 2)) c2 t)

/-- Columns of a prime with (p) = Q1 Q2 Q3 (three roots). -/
def rowThree (n0 n1 n2 c0 c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n0) c0 (consIf (odd n1) c1 (consIf (odd n2) c2 t))

def badRowAux (n2 n30 n31 n32 n50 n51 n52 n7 n11 n13 n17 n19 : Nat) : List Nat → List Nat
  | [f2, _, _, f7, f11, f13, f17, f19] =>
    rowTwo1 n2 f2 65 66 (rowThree n30 n31 n32 97 98 99 (rowThree n50 n51 n52 161 162 163
      (rowTwo2 n7 f7 225 226 (rowTwo2 n11 f11 353 354 (rowTwo2 n13 f13 417 418
        (rowTwo1 n17 f17 545 546 (rowTwo1 n19 f19 609 610 [])))))))
  | _ => []

def badRowc (_a _B : Nat) (fs : List Nat) (h : Nat) : List Nat :=
  badRowAux (hf h 0) (hf h 8) (hf h 16) (hf h 24) (hf h 32) (hf h 40) (hf h 48) (hf h 56) (hf h 64) (hf h 72)
    (hf h 80) (hf h 88) fs

/-- The rational relations: (2) = Q1 Q2^2, (3) = Q1 Q2 Q3, (5) = Q1 Q2 Q3, (7) = Q1 Q2, (11) = Q1 Q2, (13) = Q1 Q2,
(17) = Q1 Q2^2, (19) = Q1 Q2^2, and (48463) = P1 P2^2 with P1 = (48463, θ - 35737) (column id 48463 * 2^21 + 35737). -/
def ratRows : List (List Nat) :=
  [[65], [97, 98, 99], [161, 162, 163], [225, 226], [353, 354], [417, 418], [545], [609], [101634313113]]

/-- All bad-prime columns. -/
def badCols : List Nat :=
  [65, 66, 97, 98, 99, 161, 162, 163, 225, 226, 353, 354, 417, 418, 545, 546, 609, 610]

def badSpec : BadSpec := ⟨badOKc, badRowc, ratRows⟩

end Elkies28.Rel
