/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Elkies28.BadKD.Generic
import Elkies28.BadKD.Basic
import Elkies28.BadKD.Hook
import Elkies28.BadKD.LocalClass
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
# Prime ideals of 𝓞 K above the bad primes 2, 3, 5, 7, 11, 13, 17, 19, 48463

Route: explicit two-generator ideals and norm counting (no p-adic embeddings).
For each bad p, the namespace Elkies28.BadKD.P<p> contains: the primes Q1, Q2 (, Q3), the
decomposition dec (TwoPrimes / ThreePrimes: primality, norms, distinctness, factorisation of p),
completeness eq_of_mem, and the multiplicities of the primes in A + B θ' and in rational integers.
-/

namespace Elkies28.BadKD

/-- All nine decompositions at once. -/
theorem bad_primes_decomposition :
    TwoPrimes 2 P2.Q1 P2.Q2 1 1 1 2 ∧ ThreePrimes 3 P3.Q1 P3.Q2 P3.Q3 ∧
    ThreePrimes 5 P5.Q1 P5.Q2 P5.Q3 ∧ TwoPrimes 7 P7.Q1 P7.Q2 1 2 1 1 ∧
    TwoPrimes 11 P11.Q1 P11.Q2 1 2 1 1 ∧ TwoPrimes 13 P13.Q1 P13.Q2 1 2 1 1 ∧
    TwoPrimes 17 P17.Q1 P17.Q2 1 1 1 2 ∧ TwoPrimes 19 P19.Q1 P19.Q2 1 1 1 2 ∧
    TwoPrimes 48463 P48463.Q1 P48463.Q2 1 1 1 2 :=
  ⟨P2.dec, P3.dec, P5.dec, P7.dec, P11.dec, P13.dec, P17.dec, P19.dec, P48463.dec⟩

end Elkies28.BadKD

#print axioms Elkies28.BadKD.bad_primes_decomposition
#print axioms Elkies28.BadKD.TwoPrimes.localClass_eq
#print axioms Elkies28.BadKD.ThreePrimes.localClass_eq
#print axioms Elkies28.BadKD.span_linear_ne_bot
#print axioms Elkies28.BadKD.P2.dec
#print axioms Elkies28.BadKD.P2.eq_of_mem
#print axioms Elkies28.BadKD.P2.mult_Q1
#print axioms Elkies28.BadKD.P2.mult_Q2
#print axioms Elkies28.BadKD.P2.mult_sum
#print axioms Elkies28.BadKD.P2.mult_int_Q1
#print axioms Elkies28.BadKD.P2.mult_int_Q2
#print axioms Elkies28.BadKD.P7.dec
#print axioms Elkies28.BadKD.P7.eq_of_mem
#print axioms Elkies28.BadKD.P7.mult_Q1
#print axioms Elkies28.BadKD.P7.mult_Q2
#print axioms Elkies28.BadKD.P7.mult_sum
#print axioms Elkies28.BadKD.P7.mult_int_Q1
#print axioms Elkies28.BadKD.P7.mult_int_Q2
#print axioms Elkies28.BadKD.P11.dec
#print axioms Elkies28.BadKD.P11.eq_of_mem
#print axioms Elkies28.BadKD.P11.mult_Q1
#print axioms Elkies28.BadKD.P11.mult_Q2
#print axioms Elkies28.BadKD.P11.mult_sum
#print axioms Elkies28.BadKD.P11.mult_int_Q1
#print axioms Elkies28.BadKD.P11.mult_int_Q2
#print axioms Elkies28.BadKD.P13.dec
#print axioms Elkies28.BadKD.P13.eq_of_mem
#print axioms Elkies28.BadKD.P13.mult_Q1
#print axioms Elkies28.BadKD.P13.mult_Q2
#print axioms Elkies28.BadKD.P13.mult_sum
#print axioms Elkies28.BadKD.P13.mult_int_Q1
#print axioms Elkies28.BadKD.P13.mult_int_Q2
#print axioms Elkies28.BadKD.P17.dec
#print axioms Elkies28.BadKD.P17.eq_of_mem
#print axioms Elkies28.BadKD.P17.mult_Q1
#print axioms Elkies28.BadKD.P17.mult_Q2
#print axioms Elkies28.BadKD.P17.mult_sum
#print axioms Elkies28.BadKD.P17.mult_int_Q1
#print axioms Elkies28.BadKD.P17.mult_int_Q2
#print axioms Elkies28.BadKD.P19.dec
#print axioms Elkies28.BadKD.P19.eq_of_mem
#print axioms Elkies28.BadKD.P19.mult_Q1
#print axioms Elkies28.BadKD.P19.mult_Q2
#print axioms Elkies28.BadKD.P19.mult_sum
#print axioms Elkies28.BadKD.P19.mult_int_Q1
#print axioms Elkies28.BadKD.P19.mult_int_Q2
#print axioms Elkies28.BadKD.P48463.dec
#print axioms Elkies28.BadKD.P48463.eq_of_mem
#print axioms Elkies28.BadKD.P48463.mult_Q1
#print axioms Elkies28.BadKD.P48463.mult_Q2
#print axioms Elkies28.BadKD.P48463.mult_sum
#print axioms Elkies28.BadKD.P48463.mult_int_Q1
#print axioms Elkies28.BadKD.P48463.mult_int_Q2
#print axioms Elkies28.BadKD.P3.dec
#print axioms Elkies28.BadKD.P3.eq_of_mem
#print axioms Elkies28.BadKD.P3.mult_Q1
#print axioms Elkies28.BadKD.P3.mult_Q2
#print axioms Elkies28.BadKD.P3.mult_Q3
#print axioms Elkies28.BadKD.P3.mult_sum
#print axioms Elkies28.BadKD.P3.mult_int_Q1
#print axioms Elkies28.BadKD.P3.mult_int_Q2
#print axioms Elkies28.BadKD.P3.mult_int_Q3
#print axioms Elkies28.BadKD.P5.dec
#print axioms Elkies28.BadKD.P5.eq_of_mem
#print axioms Elkies28.BadKD.P5.mult_Q1
#print axioms Elkies28.BadKD.P5.mult_Q2
#print axioms Elkies28.BadKD.P5.mult_Q3
#print axioms Elkies28.BadKD.P5.mult_sum
#print axioms Elkies28.BadKD.P5.mult_int_Q1
#print axioms Elkies28.BadKD.P5.mult_int_Q2
#print axioms Elkies28.BadKD.P5.mult_int_Q3
#print axioms Elkies28.BadKD.P2.localClass_linear
#print axioms Elkies28.BadKD.P2.localClass_int
#print axioms Elkies28.BadKD.P3.localClass_linear
#print axioms Elkies28.BadKD.P3.localClass_int
#print axioms Elkies28.BadKD.P5.localClass_linear
#print axioms Elkies28.BadKD.P5.localClass_int
#print axioms Elkies28.BadKD.P7.localClass_linear
#print axioms Elkies28.BadKD.P7.localClass_int
#print axioms Elkies28.BadKD.P11.localClass_linear
#print axioms Elkies28.BadKD.P11.localClass_int
#print axioms Elkies28.BadKD.P13.localClass_linear
#print axioms Elkies28.BadKD.P13.localClass_int
#print axioms Elkies28.BadKD.P17.localClass_linear
#print axioms Elkies28.BadKD.P17.localClass_int
#print axioms Elkies28.BadKD.P19.localClass_linear
#print axioms Elkies28.BadKD.P19.localClass_int
#print axioms Elkies28.BadKD.P48463.localClass_linear
#print axioms Elkies28.BadKD.P48463.localClass_int
#print axioms Elkies28.BadKD.precision
