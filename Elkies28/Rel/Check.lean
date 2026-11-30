/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Kernel-evaluable checker for the rows of the class-group relation matrix of Elkies' cubic field
`K = ℚ[x]/(x^3 - 3x^2 - A4 x + A6)`.

This file deliberately imports nothing (core Lean only), so that the generated data files load fast.
All functions are Bool/Nat valued and use only GMP-accelerated `Nat` operations; there are no table lookups.
Soundness is proved in `Elkies28/Rel/Arith.lean` (arithmetic) and `Elkies28/Rel/Sound.lean` (class group).

A row of the matrix is one packed natural number `w`; `w % 4` is its kind:
* 0: linear relation `β = B·θ - a` (`a`, `B` naturals). Bits 2..9: `B`; bits 10..73: the exponents of
  2, 3, 5, 7, 11, 13, 17, 19 in `|N(β)|` (8 bits each); bits 74..185: `a`; bits 186..281: a 96-bit hint for the
  bad-prime specification (valuations of `B·R - a` at the roots `R` of the cubic in `ℤ_p`); from bit 282 on, 48-bit fields
  `(p : 21, r : 21, e : 6)`, `p` strictly increasing: the primes `p > 19` dividing `N(β)`, `r ≡ a/B mod p`, `e = v_p(N β)`.
* 1: rational prime `p` with three roots `r1 < r2 < r3` of the cubic mod `p` (21 bits each from bit 2).
* 2: unit row for the exceptional column with id `w / 4`.
* 3: the `w / 4`-th rational relation among the primes over the bad primes.
The column of the prime ideal `(p, θ - r)` has id `p * 2^21 + r`.
-/

namespace Elkies28.Rel

/-- `-a₄` and `a₆` of the cubic `g = x^3 - 3x^2 - A4 x + A6` (`Elkies28.gZ`). -/
def A4 : Nat := 321084198649208425360531331349416684014883684994863304024
def A6 : Nat := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

/-- Column id of the degree-one prime `(p, θ - r)`. -/
def colId (p r : Nat) : Nat := Nat.add (Nat.mul p 2097152) r

/-- The treatment of the primes over 2, 3, 5, 7, 11, 13, 17, 19 (supplied by the integration). -/
structure BadSpec where
  /-- side conditions for the relation `B·θ - a` with bad-prime exponents `fs` of its norm and hint `h` -/
  ok : Nat → Nat → List Nat → Nat → Bool
  /-- ids of the bad-prime columns with odd multiplicity in `(B·θ - a)` -/
  row : Nat → Nat → List Nat → Nat → List Nat
  /-- valid rows among the bad-prime columns -/
  rat : List (List Nat)

/-! ### Primality -/

/-- Bit `p` is set iff `p` is prime, for `p < 2048`. -/
def smallMask : Nat := 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

/-- The product of the primes below 1151. -/
def Qbig : Nat := 75480823857048409973398594986541540568221035025405866183705674268457088625746096712022027712003027131402289449595078944716428686648257774651936326894005676415358559489478903809774235619850927145745438439350812859952917977373427810150825087622122094595104311103882425632728489547098960311385376439274317293911387364623757559235114648976830541851317798861004532524024899417150378010013227617257941292822419154292066072061899738529488980574507003373732151880494737924490774988462130

/-- `∀ i < n, f i`. -/
def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allLt f n

/-- Trial division by all `d < 46` (a primality test for `p < 2116`). -/
def trialOK (p : Nat) : Bool :=
  Nat.ble 2 p && allLt (fun d => Nat.blt d 2 || (Nat.blt p (Nat.mul d d) || !(Nat.beq (Nat.mod p d) 0))) 46

def smallBit (p : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight smallMask p) 1) 1

/-- Primality test for `p < 1324801 = 1151^2`. -/
def primeOK (p : Nat) : Bool :=
  bif Nat.blt p 2048 then smallBit p else (Nat.blt p 1324801 && Nat.beq (Nat.gcd p Qbig) 1)

/-- Every set bit of `smallMask` below 2048 passes trial division. -/
def smallMaskOK : Bool := allLt (fun p => !(smallBit p) || trialOK p) 2048

/-- `q` has a divisor `d` with `2 ≤ d < q`, `d < 35`. -/
def hasDiv (q : Nat) : Bool :=
  !(allLt (fun d => Nat.blt d 2 || (Nat.ble q d || !(Nat.beq (Nat.mod q d) 0))) 35)

/-- Every `q < 1151` is `< 2`, divides `Qbig`, or has a small proper divisor. -/
def QbigOK : Bool := allLt (fun q => Nat.blt q 2 || (Nat.beq (Nat.mod Qbig q) 0 || hasDiv q)) 1151

/-! ### Linear relations -/

/-- The 48-bit fields `(p, r, e)` of `w`, until `w = 0`. -/
def decFacs : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, w =>
    bif Nat.beq w 0 then [] else
      (Nat.land w 2097151, Nat.land (Nat.shiftRight w 21) 2097151, Nat.land (Nat.shiftRight w 42) 63) ::
        decFacs fuel (Nat.shiftRight w 48)

/-- The eight 8-bit exponents of the bad primes. -/
def decBad (w : Nat) : List Nat :=
  [Nat.land w 255, Nat.land (Nat.shiftRight w 8) 255, Nat.land (Nat.shiftRight w 16) 255,
   Nat.land (Nat.shiftRight w 24) 255, Nat.land (Nat.shiftRight w 32) 255, Nat.land (Nat.shiftRight w 40) 255,
   Nat.land (Nat.shiftRight w 48) 255, Nat.land (Nat.shiftRight w 56) 255]

/-- `∏ p_i ^ f_i` over two lists zipped. -/
def prodPowZ : List Nat → List Nat → Nat
  | p :: ps, f :: fs => Nat.mul (Nat.pow p f) (prodPowZ ps fs)
  | _, _ => 1

def badPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19]

def fldA (w : Nat) : Nat := Nat.land (Nat.shiftRight w 74) 5192296858534827628530496329220095
def fldB (w : Nat) : Nat := Nat.land (Nat.shiftRight w 2) 255
def fldH (w : Nat) : Nat := Nat.land (Nat.shiftRight w 186) 79228162514264337593543950335

/-- `N(B·θ - a) = posPart - negPart`. -/
def posPart (a B : Nat) : Nat :=
  Nat.add (Nat.mul 3 (Nat.mul (Nat.mul a a) B)) (Nat.mul A4 (Nat.mul a (Nat.mul B B)))
def negPart (a B : Nat) : Nat :=
  Nat.add (Nat.mul a (Nat.mul a a)) (Nat.mul A6 (Nat.mul B (Nat.mul B B)))

/-- Checks the good-prime factors: strictly increasing primes `p > prev`, `r < p`, `B r ≡ a mod p`, `p ∤ B`,
and finally `|P - Ng| = acc · ∏ p^e`. -/
def facsOK (a B : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, acc, P, Ng => Nat.beq (Nat.add Ng acc) P || Nat.beq (Nat.add P acc) Ng
  | (p, r, e) :: l, prev, acc, P, Ng =>
    Nat.blt prev p && (primeOK p && (Nat.blt r p && (Nat.beq (Nat.mod (Nat.mul B r) p) (Nat.mod a p) &&
      (Nat.blt 0 (Nat.mod B p) && facsOK a B l p (Nat.mul acc (Nat.pow p e)) P Ng))))

def linOK (w : Nat) : Bool :=
  facsOK (fldA w) (fldB w) (decFacs 64 (Nat.shiftRight w 282)) 19
    (prodPowZ badPrimes (decBad (Nat.shiftRight w 10))) (posPart (fldA w) (fldB w)) (negPart (fldA w) (fldB w))

/-- The columns of the good primes with odd exponent, followed by `t`. -/
def rowFac : List (Nat × Nat × Nat) → List Nat → List Nat
  | [], t => t
  | (p, r, e) :: l, t => bif Nat.beq (Nat.land e 1) 1 then colId p r :: rowFac l t else rowFac l t

/-! ### Rational split primes -/

/-- `r^3 + A6 ≡ 3 r^2 + A4 r mod p`. -/
def rootOK (p r : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.add (Nat.mul r (Nat.mul r r)) A6) p)
    (Nat.mod (Nat.add (Nat.mul 3 (Nat.mul r r)) (Nat.mul A4 r)) p)

def fldP (w : Nat) : Nat := Nat.land (Nat.shiftRight w 2) 2097151
def fldR1 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 23) 2097151
def fldR2 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 44) 2097151
def fldR3 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 65) 2097151

def splitOK (w : Nat) : Bool :=
  Nat.blt 19 (fldP w) && (primeOK (fldP w) && (Nat.blt (fldR1 w) (fldR2 w) && (Nat.blt (fldR2 w) (fldR3 w) &&
    (Nat.blt (fldR3 w) (fldP w) && (rootOK (fldP w) (fldR1 w) && (rootOK (fldP w) (fldR2 w) && rootOK (fldP w) (fldR3 w)))))))

/-! ### All rows -/

def elemB (c : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq c x || elemB c xs

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRow rs n

/-- The part of the row check that does not depend on the bad-prime specification. -/
def goodOK (exc : List Nat) (w : Nat) : Bool :=
  bif Nat.beq (Nat.land w 3) 0 then linOK w
  else bif Nat.beq (Nat.land w 3) 1 then splitOK w
  else bif Nat.beq (Nat.land w 3) 2 then elemB (Nat.shiftRight w 2) exc
  else true

/-- The side conditions of the bad-prime specification (linear relations only). -/
def badOK (bs : BadSpec) (w : Nat) : Bool :=
  bif Nat.beq (Nat.land w 3) 0 then bs.ok (fldA w) (fldB w) (decBad (Nat.shiftRight w 10)) (fldH w) else true

/-- The row (list of column ids) encoded by `w`: bad-prime columns first, then the good ones (ascending ids). -/
def rowOf (bs : BadSpec) (w : Nat) : List Nat :=
  bif Nat.beq (Nat.land w 3) 0 then
    List.append (bs.row (fldA w) (fldB w) (decBad (Nat.shiftRight w 10)) (fldH w))
      (rowFac (decFacs 64 (Nat.shiftRight w 282)) [])
  else bif Nat.beq (Nat.land w 3) 1 then
    [colId (fldP w) (fldR1 w), colId (fldP w) (fldR2 w), colId (fldP w) (fldR3 w)]
  else bif Nat.beq (Nat.land w 3) 2 then [Nat.shiftRight w 2]
  else getRow bs.rat (Nat.shiftRight w 2)

def chunkGoodOK (exc : List Nat) (ws : List Nat) : Bool := ws.all (goodOK exc)
def chunkBadOK (bs : BadSpec) (ws : List Nat) : Bool := ws.all (badOK bs)

end Elkies28.Rel
