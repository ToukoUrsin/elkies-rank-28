/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.

MODIFIED COPY.  The definitions and the statements in this file are copied from the files
main.lean, lean/Lib/Analytic/HeckeHalfPlane.lean, lean/Lib/Adelic/Adeles/Basic.lean,
lean/Lib/General/NumberTheory/TotallyRealBase.lean, lean/New/Reduction/Zeros/PrimeError.lean,
lean/New/Reduction/Zeros/HeckeLogDeriv.lean, lean/New/Reduction/Zeros/HeckeConvexity.lean and
lean/New/Reduction/UniformSign.lean of
AxiomMath/erh-totally-real (https://github.com/AxiomMath/erh-totally-real),
commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301, licensed under the Apache License, Version 2.0.
The upstream NOTICE is reproduced in the file NOTICE.
Changes made here, 29-30 November 2026: four upstream theorems are restated as axioms, without their
proofs; `variable` binders are written inline for three definitions and one instance argument of
`New.FinPlace` is dropped; docstrings and the module text are new.
-/
import Mathlib
import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

/-!
# Upstream results assumed by this project

This is the only file with axioms.  It restates, as axioms, four theorems of
`AxiomMath/erh-totally-real` (commit `c578e9b`), a Lean 4 proof of GRH for the Hecke
`L`-functions of uniform-sign ray-class characters of totally real fields that is conditional on
three theorems from the literature; and it copies the upstream definitions that those statements
mention, under the same fully-qualified names.  The upstream files are not imported (their import
closure is about 1.4M lines).  `DedekindZetaZeroFree.RayClassCharacter` is not a copy:
`AxiomMath/DedekindZetaZeroFree` (rev `15f9d0d`) is a real dependency.

Status upstream of the four statements:

* `LiteratureERH.totallyReal_uniformSign` (GRH) is **conditional** upstream: its proof uses the
  three axioms of upstream's `external.lean`, each stating a theorem from the literature:
  `External.averagedColmez` (Yuan–Zhang, Ann. of Math. 2018), `External.dasguptaKakde`
  (Dasgupta–Kakde, Ann. of Math. 2023) and `External.dkswDyadicUnits`
  (Dasgupta–Kakde–Silliman–Wang, arXiv:2310.16399v1).
* The other three are proved upstream without those axioms.  This was checked on the upstream
  source by import closure: the files that prove them import neither `external.lean` nor
  `main.lean` nor any `LiteratureInputs` file, and the upstream tree has no other `axiom` and no
  `sorry`.  The upstream repository was not built for this project.

So every theorem of this project that depends on these axioms is conditional: on upstream being
correct, and on those three theorems.

The axiom statements and the definitions are token-for-token copies of upstream (comments and
whitespace aside), with these exceptions: `New.FinPlace`, `New.FinPlace.q` and
`New.vonMangoldtRay` have upstream's `variable` binders written inline, and `New.FinPlace` drops
the instance argument `[NumberField E]` that upstream's `variable` line gives it.  On both sides
`New.FinPlace E` is an `abbrev` for `IsDedekindDomain.HeightOneSpectrum (𝓞 E)`, so the statements
here are definitionally equal to upstream's, not syntactically equal.  `New.finite_finPlacesAbove`
is copied with its proof.

| name here | upstream file |
|---|---|
| `New.IsEntireRayHeckeL`, `New.entireRayHeckeL` | `lean/Lib/Analytic/HeckeHalfPlane.lean` |
| `New.FinPlace`, `New.FinPlace.q` | `lean/Lib/Adelic/Adeles/Basic.lean` |
| `New.finite_finPlacesAbove`, `New.finPlacesAbove` | `lean/Lib/General/NumberTheory/TotallyRealBase.lean` |
| `New.vonMangoldtRay`, axiom `New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay` | `lean/New/Reduction/Zeros/PrimeError.lean` |
| axiom `New.norm_logDeriv_entireRayHeckeL_le_of_re_ge` | `lean/New/Reduction/Zeros/HeckeLogDeriv.lean` |
| axiom `New.norm_entireRayHeckeL_le_poly_uniform` | `lean/New/Reduction/Zeros/HeckeConvexity.lean` |
| `ERH.IsEvenRayChar`, `ERH.IsOddRayChar`, `ERH.IsUniformSign` | `lean/New/Reduction/UniformSign.lean` |
| axiom `LiteratureERH.totallyReal_uniformSign` | `main.lean` |
-/

noncomputable section

namespace New

open NumberField
open scoped NumberField Classical

/-- Verbatim copy of `New.IsEntireRayHeckeL` (`Lib/Analytic/HeckeHalfPlane.lean`). -/
def IsEntireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
  ∀ s : ℂ, 1 < s.re →
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)

/-- Verbatim copy of `New.entireRayHeckeL` (`Lib/Analytic/HeckeHalfPlane.lean`). -/
def entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) : ℂ → ℂ :=
  if h : ∃ L : ℂ → ℂ, IsEntireRayHeckeL k χ L then h.choose else 0

/-- Copy of `New.FinPlace` (`Lib/Adelic/Adeles/Basic.lean`), not literal: upstream's `variable`
binders are written inline and the instance argument `[NumberField E]` is dropped. -/
abbrev FinPlace (E : Type*) [Field E] : Type _ :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 E)

/-- Copy of `New.FinPlace.q` (`Lib/Adelic/Adeles/Basic.lean`), with upstream's `variable` binders
written inline. -/
abbrev FinPlace.q {E : Type*} [Field E] [NumberField E] (w : FinPlace E) : ℕ :=
  w.asIdeal.absNorm

/-- Copy of `New.finite_finPlacesAbove` (`Lib/General/NumberTheory/TotallyRealBase.lean`),
statement and proof (it is needed to define `New.finPlacesAbove`). -/
lemma finite_finPlacesAbove (k : Type) [Field k] [NumberField k] {p : ℕ} (hp : p.Prime) :
    {w : FinPlace k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hfin : ((UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(p : 𝓞 k)})).toFinset : Set (Ideal (𝓞 k))).Finite :=
    Finset.finite_toSet _
  refine (hfin.preimage (fun a _ b _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro w hw
  have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 k)} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
  have hne : Ideal.span {(p : 𝓞 k)} ≠ 0 := by simp [hp0]
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne w.irreducible hdvd
  have h_eq : q = w.asIdeal := (associated_iff_eq.1 hq_assoc).symm
  subst h_eq
  exact Multiset.mem_toFinset.2 hq_mem

/-- Verbatim copy of `New.finPlacesAbove` (`Lib/General/NumberTheory/TotallyRealBase.lean`). -/
def finPlacesAbove (k : Type) [Field k] [NumberField k] (p : ℕ) : Finset (FinPlace k) :=
  if hp : p.Prime then (finite_finPlacesAbove k hp).toFinset else ∅

/-- Copy of `New.vonMangoldtRay` (`New/Reduction/Zeros/PrimeError.lean`), with upstream's
`variable` binders written inline. -/
def vonMangoldtRay (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ finPlacesAbove k n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
        (χ 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) * (Real.log 𝔮.q : ℂ)
      else 0

/-- **Upstream theorem (axiom here).** Verbatim statement of
`New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay` (`New/Reduction/Zeros/PrimeError.lean`):
Euler product and logarithmic derivative on `Re s > 1`. -/
axiom IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay
    {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (vonMangoldtRay k χ) s
      ((if χ.IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s)

/-- **Upstream theorem (axiom here).** Verbatim statement of
`New.norm_logDeriv_entireRayHeckeL_le_of_re_ge` (`New/Reduction/Zeros/HeckeLogDeriv.lean`):
Borel–Carathéodory logarithmic-derivative bound in a zero-free half-plane. -/
axiom norm_logDeriv_entireRayHeckeL_le_of_re_ge {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L)
    {σ_zf : ℝ} (hσ_zf : 0 ≤ σ_zf) (hσ_zf_lt : σ_zf < 2)
    (h_nz : ∀ s : ℂ, σ_zf < s.re → L s ≠ 0)
    (h_poly : ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
      ∀ w : ℂ, σ_zf ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A)
    {σ₀ : ℝ} (hσ₀ : σ_zf < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      L s ≠ 0 ∧ ‖logDeriv L s‖ ≤ C * Real.log (2 + |s.im|)

open DedekindZetaZeroFree in
/-- **Upstream theorem (axiom here).** Verbatim statement of
`New.norm_entireRayHeckeL_le_poly_uniform` (`New/Reduction/Zeros/HeckeConvexity.lean`):
polynomial growth in the strip `-1/10 ≤ Re w ≤ 4`. -/
axiom norm_entireRayHeckeL_le_poly_uniform (k : Type) [Field k] [NumberField k] :
    ∃ A₀ : ℕ, ∀ (m : Ideal (𝓞 k)) (_ : m ≠ ⊥) (η : RayClassCharacter k m) (L : ℂ → ℂ),
      IsEntireRayHeckeL k η L →
        ∀ w : ℂ, -1 / 10 ≤ w.re → w.re ≤ 4 →
          ‖L w‖ ≤ ((m.absNorm : ℝ) + 3 + |w.im|) ^ A₀

end New

namespace ERH

open Complex NumberField Finset Filter Topology
open scoped Classical

/-- Verbatim copy of `ERH.IsEvenRayChar` (`New/Reduction/UniformSign.lean`). -/
def IsEvenRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → χ (Ideal.span {α}) = 1

/-- Verbatim copy of `ERH.IsOddRayChar` (`New/Reduction/UniformSign.lean`). -/
def IsOddRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m →
    χ (Ideal.span {α}) = if 0 < Algebra.norm ℤ α then 1 else -1

/-- Verbatim copy of `ERH.IsUniformSign` (`New/Reduction/UniformSign.lean`). -/
def IsUniformSign {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  IsEvenRayChar χ ∨ IsOddRayChar χ

end ERH

open New NumberField

namespace LiteratureERH

/-- **Upstream theorem (axiom here), conditional upstream.** Verbatim statement of
`LiteratureERH.totallyReal_uniformSign` (`main.lean` of `AxiomMath/erh-totally-real`):
GRH for the Hecke `L`-function of every uniform-sign narrow ray-class character of a totally
real field.  Upstream proves it from three axioms that state theorems from the literature
(`External.averagedColmez`, `External.dasguptaKakde`, `External.dkswDyadicUnits`). -/
axiom totallyReal_uniformSign
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0

end LiteratureERH
