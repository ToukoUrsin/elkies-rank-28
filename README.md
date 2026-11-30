# The Elkies curve has rank exactly 28 (Lean 4), conditional on GRH for the class-group L-functions of K, in the form of four theorem statements of AxiomMath/erh-totally-real

**Status (30 Nov 2026): complete and conditional.** The Lean build passes with no `sorry` and no
`native_decide`. The main theorem has no hypothesis, and it depends on four statements that this project takes as
axioms. They restate theorems of [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real)
(commit `c578e9b`, published 29 Nov 2026). One of the four is GRH for the Hecke L-functions used here; upstream
derives it from three theorems of the literature that it takes as axioms, and nobody in this project checked
those three axioms against the papers. The other three are classical analytic facts that upstream proves
outright. So this is **not an unconditional proof**. See "What is assumed".

Versions: Lean 4.36.0, Mathlib `fc4f59e`, DedekindZetaZeroFree `15f9d0d`. These are the pins of
erh-totally-real.

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

Companion projects named in this README: [bach-classgroup](https://github.com/ToukoUrsin/bach-classgroup).

## The theorem

Let E28 be the elliptic curve over ℚ found by Elkies in 2006,

    y² + xy + y = x³ − x² − 20067762415575526585033208209338542750930230312178956502·x
                  + 34481611795030556467032985690390720374855944359319180361266008296291939448732243429.

**Theorem** (under the assumptions above). The Mordell–Weil group E28(ℚ) has rank exactly 28.

Elkies exhibited 28 independent points, so the rank is at least 28. Klagsbrun, Sherman and Weigandt proved
rank ≤ 28 under GRH (*The Elkies curve has rank 28 subject only to GRH*, Math. Comp. 88 (2019),
arXiv:1606.07178) by a 2-descent. Its only conditional input is class-group data of the totally real cubic
field K = ℚ[x]/(g), where y² = g(x) = x³ − 3x² + a₄x + a₆ is a model of E28. This project formalises that
proof, with the differences listed under "Differences from the paper".

## Exact Lean statements

`Elkies28/Main.lean`:

```lean
theorem Elkies28.rank_elkies28 : Module.finrank ℤ elkies28.Point = 28
```

where (`Elkies28/Defs.lean`)

```lean
def elkies28 : WeierstrassCurve.Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429
```

The definition and the statement are those of `EllipticCurveRank.WeierstrassCurve.elkies28` and `rank_elkies28`
in google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/EllipticCurveRank.lean`, commit `d0fda09`),
where the statement is marked as an open research problem and has no proof. `Point` is Mathlib's
`WeierstrassCurve.Affine.Point`, and `Module.finrank ℤ` of it is the Mordell–Weil rank.

The other theorems of interest:

```lean
-- Elkies28/Lower.lean: the lower bound. Standard axioms only.
theorem Elkies28.twentyeight_le_finrank_elkies28 : 28 ≤ Module.finrank ℤ elkies28.Point

-- Elkies28/MainCond.lean: the whole descent, with the class-group bound as a hypothesis. Standard axioms only.
theorem Elkies28.rank_elkies28_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ elkies28.Point = 28

-- Elkies28/ClassGroupBound.lean: the class-group bound. Uses the four axioms.
theorem Elkies28.card_classGroup_two_torsion_le :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20

-- Elkies28/Bach.lean: generators of the class group of K. Uses the four axioms.
theorem Elkies28.classGroup_closure_primes_le :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 601319 ∧ ClassGroup.mk0 P = c} = ⊤
```

Here `K` is `AdjoinRoot E.f`, the cubic field ℚ[x]/(g), and `𝓞 K` is its ring of integers.

## What is assumed

`BachClassGroup/Upstream.lean` is the only file with axioms (`Elkies28/Upstream.lean` only imports it). It
restates four theorems of erh-totally-real as axioms and copies the upstream definitions that their
statements mention.

| axiom | content | upstream file | status upstream |
|---|---|---|---|
| `LiteratureERH.totallyReal_uniformSign` | GRH: the entire Hecke L-function of a uniform-sign ray-class character of a totally real field has no zero with Re s > 1/2 | `main.lean` | proved from three literature axioms (checked on a full build of upstream) |
| `New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay` | −L′/L as a Dirichlet series over prime powers, Re s > 1 | `lean/New/Reduction/Zeros/PrimeError.lean` | proved outright (rebuilt: standard axioms only) |
| `New.norm_logDeriv_entireRayHeckeL_le_of_re_ge` | ‖L′/L‖ ≤ C·log(2+\|Im s\|) to the right of a zero-free line | `lean/New/Reduction/Zeros/HeckeLogDeriv.lean` | proved outright (rebuilt: standard axioms only) |
| `New.norm_entireRayHeckeL_le_poly_uniform` | polynomial growth of L in vertical strips | `lean/New/Reduction/Zeros/HeckeConvexity.lean` | proved outright (rebuilt: standard axioms only) |

- **What "conditional" means here.** The paper assumes GRH as a hypothesis. The Lean theorem has no hypothesis
  and four axioms instead. It is therefore not a proof of the open statement `rank_elkies28` of
  formal-conjectures in the usual sense, and it does not qualify where axioms are not allowed (for example the
  listing of this problem on lefttosolve.com, whose rule is "No sorry, no axiom, no native_decide").
- **The three literature axioms of upstream** (its `external.lean`) state: Yuan–Zhang, *On the averaged Colmez
  conjecture*, Ann. of Math. 187 (2018), Theorem 1.1 (`External.averagedColmez`); Dasgupta–Kakde, *On the
  Brumer–Stark conjecture*, Ann. of Math. 197 (2023), Theorem 1.3 (`External.dasguptaKakde`);
  Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark Conjecture over Z*, arXiv:2310.16399v1, Theorem 1.1
  (`External.dkswDyadicUnits`). Whether those axioms state the published theorems faithfully was not checked
  by anyone in this project. From the same three axioms upstream also derives the Riemann Hypothesis, so this
  is a strong claim of upstream's, and it is one day old at the time of writing.
- **What survives if upstream is wrong.** The first axiom says GRH for certain Hecke L-functions and nothing
  more; the other three are classical unconditional facts. In this project they are applied only to the
  class-group characters of K. So the theorem reads "GRH for the class-group L-functions of K implies rank 28",
  which is the theorem of Klagsbrun, Sherman and Weigandt, whatever becomes of upstream's derivation of GRH.
- **What was checked about upstream.** Only the first axiom depends on the literature axioms; the other three
  are proved outright upstream. For those three this was checked in two ways. By import closure on the upstream
  source: the files that prove them import neither `external.lean` nor `main.lean`, and the upstream tree has no
  other `axiom` and no `sorry`. And by a clean build of those files on 30 Nov 2026 (Mathlib from its cache,
  5,717 modules compiled from source, no error): `#print axioms` there gives
  `[propext, Classical.choice, Quot.sound]` for each of the three, each copied definition is equal to upstream's
  by `rfl`, and each of the three statements as written here is proved by the upstream theorem with no
  adaptation. For the first axiom, the GRH statement, the same check was made on a full build of upstream
  (30 Nov 2026, clean checkout of `c578e9b`, Mathlib from its cache, 8,120 modules compiled from source, last
  line `Build completed successfully (34492 jobs).`, no error, no `sorry`): the statement as written here is
  proved by upstream's `LiteratureERH.totallyReal_uniformSign` with no adaptation, and `#print axioms` gives
  `propext`, `Classical.choice`, `Quot.sound`, `External.averagedColmez`, `External.dasguptaKakde`,
  `External.dkswDyadicUnits`. Outside Lean's standard axioms the whole upstream build has these three axioms
  and no other.
  To rebuild upstream on Linux, raise `vm.max_map_count` first (`sudo sysctl -w vm.max_map_count=1048576`);
  with the default 65530 two of its modules fail to load. The full upstream build took about 4 hours on
  16 vCPU, with about 125 GB of memory at its peak.
- The axiom statements and the copied definitions are token-for-token upstream's, except that `New.FinPlace`,
  `New.FinPlace.q` and `New.vonMangoldtRay` have upstream's `variable` binders written inline and
  `New.FinPlace` drops the instance argument `[NumberField E]`.
- The upstream repository is not imported, so `#print axioms` shows these four names and not upstream's three.
- **Where the axioms enter.** In one place: `classGroup_generators_six_of_totallyReal` (root namespace,
  `BachClassGroup/Main.lean`): the class group of a totally real number field is generated by the prime ideals of
  norm ≤ 6·log²|d_K|. For K this gives norm ≤ 601,319 (`Elkies28.classGroup_closure_primes_le`).
- **Everything else is unconditional.** `Elkies28.rank_elkies28_of_classGroup` proves rank = 28 from the single
  hypothesis #Cl(𝓞 K)[2] ≤ 2²⁰ with Lean's three standard axioms only. The lower bound needs no hypothesis.
- No `sorry`, no `native_decide`: all computations are checked by the Lean kernel (`decide +kernel`,
  `norm_num`).

### The generator bound is not Bach's published bound

Bach (*Explicit bounds for primality testing and related problems*, Math. Comp. 55 (1990)) states, under ERH,
that the class group of a number field is generated by the prime ideals of norm at most 12·log²|d_K|, and with
the constant 6 only for quadratic fields. Klagsbrun, Sherman and Weigandt used Bach's 12: 12·log² d_K gives
1,202,639 for K (93,121 primes), and their relation data covers the primes up to the Belabas bound 200,439.

This project uses 6·log²|d_K| ≤ 601,319. The constant 6 for every totally real field is not a citation of
Bach. It is a theorem of the bach-classgroup library, whose files are included in `BachClassGroup/`, and it is
machine-checked there from the same four axioms. With it the factor base is the 49,110 degree-one primes over
19 < p ≤ 601,319 and 18 primes over 2, …, 19.

## Proof path

1. **rank ≥ 28** (`Lower.lean`, unconditional): 28 explicit points whose images x − θ are independent in
   K×/K×², shown by quadratic characters at 28 auxiliary primes ℓ ≤ 251 (Hensel embeddings K → ℚ_ℓ, Legendre
   symbols checked by the kernel).
2. **Model change** (`Model.lean`): E28 ≅ E : y² = g(x) by X = 4x, Y = 4(2y + x + 1).
3. **2-descent** (`Descent.lean`, `Units.lean`, `Upper.lean`, on Stoll's Selmer-group library):
   2^rank ≤ #Sel₂(E) ≤ (∏ local indices) · #(units mod squares, norm condition) · #Cl(𝓞 K)[2] ≤ 2⁶ · 4 · 2²⁰.
4. **Local images** (`Local/*.lean`, `UpperLocal.lean`): index of the unramified classes ≤ 1, 4, 2, 2, 2, 2, 1, 1
   at p = 2, 3, 5, 7, 11, 13, 17, 19; the rest of disc g is 48463 · 20650099 · P45 · P78, squarefree
   (`Primes.lean`, Pratt certificates).
5. **#Cl(𝓞 K)[2] ≤ 2²⁰** (`ClassGroupBound.lean`; the only step that uses the axioms):
   * Generators: Cl(𝓞 K) is generated by the primes of norm ≤ 601,319 (`Field.lean`, `Bach.lean`). The field
     discriminant d_K is not computed; only an upper bound for |d_K| is proved and needed.
   * These are the 49,110 degree-one primes (p, θ − r), 19 < p ≤ 601,319 (`PTable`: complete root table of g
     mod p, kernel-checked; ℤ[θ] is p-maximal there, `GoodPrimes.lean`), and 18 explicit primes over 2, …, 19
     (`BadKD`, Kummer–Dedekind with Hensel roots).
   * 62,295 relation rows (`Rel/Data`): for β = Bθ − a with smooth norm, the kernel checks the factorisation
     of the norm, the roots mod p and the valuations at the primes over 2, …, 19; `Rel.chunk_rowValid` turns
     each row into a relation in Cl(𝓞 K) modulo squares.
   * Linear algebra over F₂ (`F2/Basic.lean`, `F2/Sound.lean`, certificate `Rel/F2D`, link `Rel/Link`): a
     kernel-checked elimination certificate (dense core 9,265, store 62,295) shows that all 49,128 generators
     are trivial in Cl / ⟨squares, 20 classes⟩. Hence Cl/Cl² has at most 2²⁰ elements, and so has Cl[2].

## Relation data

The relations are not this project's computation, apart from a few. They come from the data that Klagsbrun,
Sherman and Weigandt put at https://github.com/zevklagsbrun/ElkiesCurve (files `Rels28.mag`, 53,140 of the pairs used, and `ExtraRels28.mag`, 3 of them; commit `1139b56`,
6 Nov 2017). **That repository states no licence, and this project claims none for their data.** The arXiv
submission of the paper has no data files.

What their files have: pairs of integers (a, b), one per relation, standing for the element a + b·α of K, where α
is a root of their cubic f = c₃x³ + c₂x² + c₁x + c₀ (c₃ = 64023127168000, c₂ = 10309553525987840512490787747).

What is in this repository:

- Their files are not included, and their pairs are not stored verbatim. For each pair used, a row stores
  B = b and a′ = b·(c₂ + 1) − 3·c₃·a, so that Bθ − a′ = 3c₃·(a + bα) for the root θ = 3c₃α + c₂ + 1 of the
  monic cubic g. The row also stores the factorisation of the norm and the valuations at the primes over
  2, …, 19. Their files have neither; both were recomputed for this project (PARI/GP).
- The 62,295 rows of `Elkies28/Rel/Data/DP00.lean` … `DP25.lean` and `DB00.lean` … `DB04.lean` are:
  53,169 linear relations, of which 53,143 are re-encoded pairs of theirs and 26 were found for this project
  by a special-q sieve (for primes that their data does not reach); 9,097 rows for rational primes that split
  completely (the three roots of g mod p, computed for this project); 9 rows for the rational relations (8 among
  the primes over 2, …, 19, and one for the ramified prime 48463); and 20 rows that each name one
  exceptional column (the 20 classes that are divided out in step 5 of the proof path).
- Computed from those rows for this project: the elimination certificate `Elkies28/Rel/F2D/*.lean` (185
  files) and the generated glue `Elkies28/Rel/Link/*.lean` (42 files), `Rel/Data/All.lean`, `Mem.lean`,
  `Exc.lean`, `Rel/F2Store.lean`, `Rel/F2Link.lean`.
- Not derived from their data: the prime table `PTable/*`, `BadKD/*`, `Lower/*`, `Primes.lean`.

Nothing here is trusted because of where it came from: the kernel checks every row and the certificate. The
programs that searched for relations and produced the certificate (PARI/GP, Python, C) are not part of this
repository; only their output is, and only its kernel check counts.

## Differences from the paper

| | paper | Lean |
|---|---|---|
| curve | equation (1) | same a₁, a₂, a₃, a₄, a₆ |
| conclusion | Theorem 1(i): under GRH, E28(ℚ) ≅ ℤ²⁸ | `Module.finrank ℤ elkies28.Point = 28`: the rank only; that E28(ℚ) has no torsion is not part of the Lean theorem |
| hypothesis | GRH, used for the zeta functions of the unramified quadratic extensions of K | no hypothesis; four axioms (see "What is assumed") |
| descent | rank ≤ g + u + n = 20 + 2 + 6 | 2^rank ≤ 2²⁰ · 4 · 2⁶ |
| class group | Theorem 2: under GRH the 2-rank of Cl(K) is exactly 20 | only #Cl(𝓞 K)[2] ≤ 2²⁰, which is what the descent needs |
| generator bound | Bach, 12·log² d_K = 1,202,639 | 6·log²\|d_K\|, giving 601,319 (see "The generator bound is not Bach's published bound")  |
| relations | their computation | theirs re-encoded, plus rows added here; every row checked by the kernel |

## What is first and what is not

A search on 30 Nov 2026 (GitHub repository and code search, google-deepmind/formal-conjectures and its pull
requests, lefttosolve2/open-math-agents, arXiv, and web search over the Lean Zulip and X) found no formal proof,
in any proof assistant, of

- the exact rank of the Elkies curve (conditional or not),
- the upper bound rank ≤ 28,
- the bound #Cl(K)[2] ≤ 2²⁰ for this cubic field.

As far as that search shows, these three are first here, conditional as described above. Limits of the
search: GitHub code search does not index every repository or branch, private work cannot be seen, and Zulip
and X were reached through web search only.

Not first, and not this project's:

- **The mathematics**: Elkies (the curve and the 28 points, 2006); Klagsbrun, Sherman and Weigandt (the upper
  bound under GRH, and most of the relation data).
- **The lower bound rank ≥ 28 in Lean**: lefttosolve2/open-math-agents PR #4672 (merged 27 Nov 2026);
  b-mehta/EllipticCurveRank (lower bounds for high-rank curves); formal-conjectures PR #5309. It is proved
  again here, independently, because the main theorem needs it; no code from those is used.
- **The statement**: google-deepmind/formal-conjectures.
- **2-descent in Lean**: Michael Stoll's EllipticCurves library, used here. Its `RankExample.lean` proves rank 1
  for y² = x³ − x + 1 by a 2-descent over a cubic field of class number 1.
- **GRH for these L-functions in Lean**: AxiomMath/erh-totally-real, conditional on its three literature axioms.
- We found no other 2-descent in Lean that gives an exact rank of 2 or more, and no other kernel-checked
  bound on a class group of this size from relations. This is what the search found, not a claim that none
  exists; other class-number computations in Lean exist (for example, the repository
  DavidFox998/birch-swinnerton-dyer-143 states a class number 10; not examined here).

**Concurrent work.** [Centauria/Elkies28](https://github.com/Centauria/Elkies28) was created on 30 Nov 2026 at
06:42 UTC and is working on the same statement. When last read (30 Nov 2026, 09:50 UTC) its README said
"Status: unresolved"; it aims at an unconditional proof and has no upper bound. open-math-agents PR #103445
(29 Nov 2026) has the same split into lower and upper bound, with the upper bound open. An unconditional
proof would supersede this one.

lsernau/grh-lean (GRH for Dirichlet L-functions; Lean 4.35.0, Mathlib `56a0058`) is not used here and nothing is
copied from it directly. This project is on Lean 4.36.0 and Mathlib `fc4f59e`, like erh-totally-real, so it does
not build together with grh-lean as published.

## Reused code, data and licences

| what | where | licence |
|---|---|---|
| Mathlib and its dependencies | Lake dependencies, not included | Apache-2.0 (Cli: MIT) |
| AxiomMath/DedekindZetaZeroFree (rev `15f9d0d`), with TauCeti | Lake dependencies, not included | Apache-2.0 |
| MichaelStollBayreuth/EllipticCurves (commit `2164fb5`): 2-Selmer groups, Mordell–Weil | `EllipticCurves/`: the 35 files that are imported, unchanged; a few lemmas adapted in `Elkies28/Local/SimpleRoot.lean`, `Field.lean`, `Units.lean`, `Upper.lean`, with attribution in the file headers | Apache-2.0 |
| bach-classgroup: the generator bound, with definitions and four statements copied from AxiomMath/erh-totally-real (commit `c578e9b`) | `BachClassGroup/`: the 27 files that are imported, unchanged | Apache-2.0 |
| google-deepmind/formal-conjectures (commit `d0fda09`) | the definition of the curve and the statement of the main theorem | Apache-2.0 |
| Relation data of Klagsbrun, Sherman and Weigandt | re-encoded in `Elkies28/Rel/Data`; see "Relation data" | **no licence stated by the authors; none claimed here** |

`NOTICE` has the copyright lines and reproduces the NOTICE of bach-classgroup, which contains that of
erh-totally-real. No GPL code is used.

## Repository layout

| path | content |
|---|---|
| `Elkies28.lean` | root file: imports `Elkies28.Main` and prints the axioms of the headline theorems |
| `Elkies28/` | this project: 319 files, about 270 of them generated data (150 MB) |
| `EllipticCurves/` | 35 files of Stoll's library, unchanged |
| `BachClassGroup/` | 27 files of bach-classgroup, unchanged |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | build configuration, all revisions pinned |

The repository contains exactly the import closure of `Elkies28.Main` (381 modules) and the root file. Every Lean
file in it is compiled by `lake build`.

## Verification

Build, from a fresh clone of this repository (needs `elan`, `git`, `curl`):

    lake exe cache get
    lake build

Last run: 30 Nov 2026, 11:39 UTC, on a fresh Linux machine (16 vCPU, 128 GB) with nothing prebuilt, from a
copy of the files of this repository (`README.md` and `NOTICE` were completed afterwards). The
toolchain was installed by `elan` (Lean 4.36.0, commit `611c117`; Lake 5.0.0), all packages were cloned from
GitHub at the revisions in `lake-manifest.json`, Mathlib's compiled files came from its cache
(`lake exe cache get`), and everything else was compiled from source: 498 modules, namely the 382 of this
repository and 116 of DedekindZetaZeroFree, the libraries it contains and TauCeti. The build step was run as

    LEAN_NUM_THREADS=16 lake build

and took 420 seconds. Result: exit code 0, no error, no `sorry` warning, 263 warnings (linters and
deprecations), no Mathlib module compiled, last line

    Build completed successfully (19103 jobs).

A second `lake build` rebuilds nothing. On a small machine limit the parallelism: single files need up to about
2.5 GB of memory, and an earlier build of the same code on 4 vCPU and 8 GB with three parallel jobs took 33
minutes.

The root file `Elkies28.lean` ends with `#print axioms` for seven theorems, so the build prints their axioms.
This is that output, unedited:

    info: Elkies28.lean:9:0: 'Elkies28.rank_elkies28' depends on axioms: [propext,
     Classical.choice,
     LiteratureERH.totallyReal_uniformSign,
     New.norm_entireRayHeckeL_le_poly_uniform,
     New.norm_logDeriv_entireRayHeckeL_le_of_re_ge,
     Quot.sound,
     New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay]
    info: Elkies28.lean:10:0: 'Elkies28.card_classGroup_two_torsion_le' depends on axioms: [propext,
     Classical.choice,
     LiteratureERH.totallyReal_uniformSign,
     New.norm_entireRayHeckeL_le_poly_uniform,
     New.norm_logDeriv_entireRayHeckeL_le_of_re_ge,
     Quot.sound,
     New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay]
    info: Elkies28.lean:11:0: 'Elkies28.classGroup_closure_primes_le' depends on axioms: [propext,
     Classical.choice,
     LiteratureERH.totallyReal_uniformSign,
     New.norm_entireRayHeckeL_le_poly_uniform,
     New.norm_logDeriv_entireRayHeckeL_le_of_re_ge,
     Quot.sound,
     New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay]
    info: Elkies28.lean:12:0: 'classGroup_generators_six_of_totallyReal' depends on axioms: [propext,
     Classical.choice,
     LiteratureERH.totallyReal_uniformSign,
     New.norm_entireRayHeckeL_le_poly_uniform,
     New.norm_logDeriv_entireRayHeckeL_le_of_re_ge,
     Quot.sound,
     New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay]
    info: Elkies28.lean:13:0: 'Elkies28.rank_elkies28_of_classGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Elkies28.lean:14:0: 'Elkies28.finrank_point_le_of_classGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Elkies28.lean:15:0: 'Elkies28.twentyeight_le_finrank_elkies28' depends on axioms: [propext, Classical.choice, Quot.sound]
    Build completed successfully (19103 jobs).

That is: Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and the four upstream
statements of `BachClassGroup/Upstream.lean` for the main theorem, the class-group bound and the two generator
theorems; the three standard axioms only for the descent with the class-group bound as a hypothesis, the upper
bound in that form and the lower bound. No `sorryAx` and no `Lean.ofReduceBool` (so no `sorry` and no
`native_decide`) in what the theorems depend on, including the dependencies. Many files end with
`#print axioms` lines of their own, so the build log has more output of this kind.

Kernel replay. Before the packaging for release, a build of the same code was replayed with the toolchain's
`leanchecker`, which makes the kernel check every declaration of a module again: the 381 modules of the import
closure and the 44 modules of DedekindZetaZeroFree and TauCeti that they import all passed. For 11 of them
`leanchecker` crashed, because it takes its argument as a prefix and replays every module with that prefix in
one process; these were replayed one at a time with the same replay function and passed. The packaging changed
comments and file headers, the root file and `lakefile.toml`, and nothing else in the Lean code (checked by
comparing every file with its comments removed). The replay was then repeated on this tree, one module per process: all 382 modules
pass. Mathlib was not replayed: its compiled files come from Mathlib's cache.

## Licence

Apache License 2.0; see `LICENSE`. `NOTICE` credits the sources named above and says what is not covered: no
licence is claimed for the relation pairs of Klagsbrun, Sherman and Weigandt.
