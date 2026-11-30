/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Kernel-evaluable checker for the complete table of roots of a cubic
`x^3 - S x^2 - A x + C` modulo all primes in a range.

This file deliberately imports nothing (core Lean only), so that the data/check files load fast.
All functions are Bool/Nat valued and only use GMP-accelerated `Nat` operations.
Soundness is proved in `Elkies28/PTable/Soundness.lean`.
-/

namespace Elkies28.PTable

/-- `D ^ e % p`, computed with three `Nat.pow` calls whose exponents are `≤ 1024` when `e < 2^20`. -/
def powMod (D e p : Nat) : Nat :=
  ((D ^ (e / 1024) % p) ^ 1024 % p * (D ^ (e % 1024) % p)) % p

/-- `gcd n Q = 1` as a Bool. -/
def coprimeB (n Q : Nat) : Bool := Nat.beq (Nat.gcd n Q) 1

/-- `x^3 - S x^2 - A x + C ≡ (x - r1)(x - r2)(x - r3) mod p`, coefficientwise. -/
def check3 (S A C p r1 r2 r3 : Nat) : Bool :=
  Nat.beq ((r1 + r2 + r3) % p) (S % p) &&
  (Nat.beq ((r1 * r2 + r1 * r3 + r2 * r3 + A) % p) 0 &&
   Nat.beq ((r1 * r2 * r3 + C) % p) 0)

/-- `b ≡ r - S`: the cofactor of `x - r` is `x^2 + b x + c`. -/
def qb (S p r : Nat) : Nat := (r + (p - S % p)) % p
/-- `c ≡ r b - A`. -/
def qc (S A p r : Nat) : Nat := (r * qb S p r + (p - A % p)) % p
/-- `D ≡ b^2 - 4 c`, the discriminant of the cofactor. -/
def qD (S A p r : Nat) : Nat := (qb S p r * qb S p r + 4 * (p - qc S A p r)) % p

/-- `r` is a root mod `p` (`r c + C ≡ 0`) and the discriminant of the quadratic cofactor satisfies
Euler's criterion `D^((p-1)/2) ≡ -1`, so `r` is the only root. -/
def check1 (S A C p r : Nat) : Bool :=
  Nat.beq ((r * qc S A p r + C) % p) 0 && Nat.beq (powMod (qD S A p r) ((p - 1) / 2) p) (p - 1)

/-- Multiplication by `x` in `(ℤ/p)[x]/(x^3 - t2 x^2 - t1 x - t0)` on coefficient triples `(c0, c1, c2)`.
(Written with `Nat.mul` etc. directly: about 2.5 times fewer kernel steps than through the notation classes.) -/
def mulX (p t0 t1 t2 : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (Nat.mod (Nat.mul c.2.2 t0) p, Nat.mod (Nat.add c.1 (Nat.mul c.2.2 t1)) p,
   Nat.mod (Nat.add c.2.1 (Nat.mul c.2.2 t2)) p)

/-- Squaring in `(ℤ/p)[x]/(x^3 - t2 x^2 - t1 x - t0)` on coefficient triples. -/
def sqr (p t0 t1 t2 : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let c0 := c.1
  let c1 := c.2.1
  let c2 := c.2.2
  let d3 := Nat.mul (Nat.mul 2 c1) c2
  let d4 := Nat.mul c2 c2
  let w := Nat.mul d4 t2
  (Nat.mod (Nat.add (Nat.add (Nat.mul c0 c0) (Nat.mul d3 t0)) (Nat.mul w t0)) p,
   Nat.mod (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 2 c0) c1) (Nat.mul d3 t1)) (Nat.mul d4 t0)) (Nat.mul w t1)) p,
   Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 2 c0) c2) (Nat.mul c1 c1)) (Nat.mul d3 t2))
     (Nat.mul d4 t1)) (Nat.mul w t2)) p)

/-- `x ^ e` in `(ℤ/p)[x]/(x^3 - t2 x^2 - t1 x - t0)` for `e < 2 ^ k` (binary, most significant bit first). -/
def powX (p t0 t1 t2 : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (1, 0, 0)
  | k + 1, e =>
    bif Nat.beq (e % 2) 1 then mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))
    else sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))

/-- `h - x` on coefficient triples. -/
def hsubx (p : Nat) (h : Nat × Nat × Nat) : Nat × Nat × Nat := (h.1, (h.2.1 + (p - 1)) % p, h.2.2)

/-- The `3 × 3` matrix with rows `q, q1, q2` has nonzero determinant mod `p`. -/
def detNZ (p : Nat) (q q1 q2 : Nat × Nat × Nat) : Bool :=
  !(Nat.beq ((q.1 * q1.2.1 * q2.2.2 + q.2.1 * q1.2.2 * q2.1 + q.2.2 * q1.1 * q2.2.1) % p)
            ((q.2.2 * q1.2.1 * q2.1 + q.2.1 * q1.1 * q2.2.2 + q.1 * q1.2.2 * q2.2.1) % p))

/-- With `q = x^p - x` in `(ℤ/p)[x]/(x^3 - t2 x^2 - t1 x - t0)`: the matrix with rows `q, x q, x^2 q` is invertible
mod `p` (so the cubic and `x^p - x` have no common root). -/
def check0t (p t0 t1 t2 : Nat) : Bool :=
  let q := hsubx p (powX p t0 t1 t2 20 p)
  let q1 := mulX p t0 t1 t2 q
  let q2 := mulX p t0 t1 t2 q1
  detNZ p q q1 q2

/-- The cubic `x^3 - S x^2 - A x + C` has no root mod the prime `p < 2^20`. -/
def check0 (S A C p : Nat) : Bool :=
  Nat.blt p 1048576 && check0t p ((p - C % p) % p) (A % p) (S % p)

/-- `rs` is the strictly increasing list of all roots `< p` of the cubic mod the prime `p`
(two roots: one of them is a double root). -/
def rootsCheck (S A C p : Nat) : List Nat → Bool
  | [] => check0 S A C p
  | [r] => Nat.blt r p && check1 S A C p r
  | [r1, r2] => Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 S A C p r1 r1 r2 || check3 S A C p r1 r2 r2))
  | [r1, r2, r3] => Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 S A C p r1 r2 r3))
  | _ => false

/-- Walk the odd numbers `n, n+2, …, n+2(fuel-1)` against the list `es` of pairs `(p, r)` sorted by `p`
then `r`: a number coprime to `Q` (a prime, in the range where the walk is used) must have exactly the roots
listed for it; all entries must be consumed. -/
def walk (S A C Q : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, es => es.isEmpty
  | fuel + 1, n, es =>
    bif coprimeB n Q then
      rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
        walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))
    else walk S A C Q fuel (n + 2) es

/-- A chunk: the numbers `lo < n ≤ lo + 2 * len` (`lo` even) are walked against the table entries with
indices `s ≤ i < s + k`, primality being tested by coprimality to `Q`. -/
structure Chunk where
  Q : Nat
  lo : Nat
  len : Nat
  s : Nat
  k : Nat

def chunkCheck (S A C : Nat) (entry : Nat → Nat × Nat) (c : Chunk) : Bool :=
  walk S A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry)

/-- The coefficients of `g = x^3 - 3x^2 - A4 x + A6` (Elkies' curve, `Elkies28.gZ`). -/
def A4 : Nat := 321084198649208425360531331349416684014883684994863304024
def A6 : Nat := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

/-- Product of the primes `≤ 19`. -/
def Q19 : Nat := 9699690
/-- Product of the primes `≤ 23`. -/
def Q23 : Nat := 223092870
/-- Product of the primes `≤ 773`. -/
def Q773 : Nat := 746774268964828593379161937487578291264399479746271584034218603910133666828369500695498718331779495118418455509590351974136341922446114938262510506167002342268631595703536109127451442926407460402397724985027850558831146615511416018374372190214503867381430896948719480916952070580148611940833097956362404941084190998904644290

end Elkies28.PTable
