# owf-research: one-way functions and provability in `True₀`, in Lean 4

> **Status: machine-checked, conditional on two explicit hypotheses (`KPTWitnessing`,
> `PRGHypothesis`), with no `sorry` and no axioms beyond Lean's standard three.**
> - Proved: the logic of `True₀`, the counting certificate and its faithfulness, the sampling
>   inverter (Theorem A), both derandomization steps (Theorem B), the KPT converse, the vacuity
>   guards, every "this function is in FP" fact, and the infrastructure that FP functions have
>   P-uniform polynomial-size circuits (the compiler `Circuit.compileD`, `CircuitCompile.lean`,
>   `CircuitDesc.lean`, `CircuitBuild.lean`). [SORRIES.md](SORRIES.md) records every discharged
>   entry and every statement change.
> - All main theorems (Theorem A, Theorem B, Main, the corollary and the worst-case companion)
>   depend only on `propext`, `Classical.choice`, `Quot.sound` (`scripts/check_axioms.sh`), plus
>   the explicit hypothesis arguments `KPTWitnessing`, `PRGHypothesis` and, for the corollary,
>   `UniversalForOWF f`. KPT is a known theorem not yet formalized here (see below).

## The result

Let `L_PV` be the language with one function symbol for every polynomial-time function. Let
`True₀ = Th_∀(L_PV)` be the theory of **all true universal `L_PV` sentences** (Bydžovský–Krajíček–
Oliveira's notation). It contains Cook's PV₁.

For a polynomial-time `f`, `InvAvg(f)` is the family of `∀∃∀` sentences that say:

> for every length `n ≥ n₀`, some circuit of size `nᶜ` inverts `f` on at least an `n^{-c}`
> fraction of `{0,1}ⁿ`,

with the fraction certified by an explicit circuit-computed injection, in the style of Jeřábek's
approximate counting. The family ranges over all `c, d, n₀` and all admissible slack terms. Up to a
slack of at most `n^{-c}/8`, a member is faithful: if `True₀` proves it, then at every length
`n ≥ max(n₀, 1)` some circuit of size `nᶜ` inverts `f` on at least a `(7/8)·n^{-c}` fraction
(`invAvg_sound`). Members with `n₀ ≤ 1` or `d = 0` are false in the standard model (see
DESIGN.md §7); this is harmless, since the family ranges over all parameters.

**Main theorem.** Assume pseudorandom generators of logarithmic seed length against
fixed-polynomial-size circuits; this follows from `E ⊄ io-SIZE[2^{εn}]` by Impagliazzo–Wigderson.
Use the KPT witnessing theorem (Krajíček–Pudlák–Takeuti 1991), a known theorem that is not yet
formalized here and so enters as a theorem argument. Then for every polynomial-time `f`:

```
True₀ proves no member of InvAvg(f)   ⟺   f is io (strongly) one-way against uniform PPT
```

- (⇐) uses only KPT (Theorem A).
- (⇒) uses only the PRG assumption (Theorem B).

**Corollary.** For an `f` that is universal for one-wayness, such as Levin's universal function
after Yao amplification (Levin 1987; Yao 1982; the infinitely-often version is expected to follow
from the same proofs at infinitely many lengths, but this has not been checked; not formalized):

```
io one-way functions exist   ⟺   True₀ does not prove that f has average-case inverting circuits
```

**Unconditional companion.** If some polynomial-time algorithm inverts `f` on every image, `True₀`
proves a member of `InvAvg(f)` (`invAvg_provable_of_worstCaseInverter`). Informally, then,
`True₀ ⊬ InvAvg(f)` implies `P ≠ NP`; this last step is not formalized, since P and NP are not
defined in the development.

This **moves** the OWF question; it does not settle it. Proving that `True₀` does not prove
`InvAvg(f)` is as hard as proving that `f` is one-way.

**Label: NEW RESULT (known technique).** We did not find the statement in the literature
([PRIOR_ART.md](PRIOR_ART.md); the search was not exhaustive). The technique is known: KPT
witnessing, the refuter template of Carmosino–Kabanets–Kolokolova–Oliveira (FOCS 2021, §5) with a
one-way function's sampler as the refuter, and Impagliazzo–Wigderson derandomization. We know of no
earlier machine-checked statement involving KPT, `True₀` or provability of inverter sentences.

## What is proved, what is assumed

| | status |
|---|---|
| `True₀`, provability as semantic consequence, soundness | defined; soundness **proved** |
| a true universal witness makes the `∀∃∀` sentence `True₀`-provable | **proved** (`trueZero_proves_aea_of_witness`) |
| Theorem A (`invAvgUnprovable_of_ioStrongOWF`) | **proved**, standard axioms only (given the `KPTWitnessing` argument) |
| assembly of Theorem B, Main, Corollary, worst-case companion | **proved**, standard axioms only (given the hypothesis arguments) |
| vacuity guards (identity is not one-way; `True₀` proves `InvAvg(id)`; PRG definition sanity) | **proved**; see [Guards.lean](OwfProvability/Guards.lean) |
| Lemma D, certificate faithfulness, sampling inverter (Theorem A), derandomization and shift certificate (Theorem B), identity certificate, general KPT converse | **proved** |
| "this function is in FP" facts (Cobham closure library, universal circuit evaluator) | **proved** (`FPLib.lean`, `CircuitFP.lean`) |
| FP ⊆ P/poly | **proved** (the compiler `Circuit.compile`, `CircuitCompile.lean`) |
| FP ⊆ P-uniform poly-size circuits, builder in FP | **proved** (`Circuit.compileD`, `uniform_circuits_of_fp`, `CircuitBuild.lean`) |
| **KPT witnessing** (Krajíček–Pudlák–Takeuti 1991) | known theorem, **not yet formalized**; enters as the argument `KPTWitnessing` (a weakening of KPT). Formalization from Mathlib's compactness theorem is planned |
| **PRGs from EHard** (Impagliazzo–Wigderson 1997) | **conditional hypothesis** `PRGHypothesis` (open, implied by EHard) |
| io Levin universality + Yao amplification | not formalized; the corollary assumes `UniversalForOWF f` |

Trusted modelling, not formalized:
- FP is **defined** as Cobham's function algebra on words (Cobham's theorem says this is polynomial
  time).
- Provability is Mathlib's semantic consequence `⊨ᵇ` (Gödel completeness identifies it with
  derivability).
- The word carrier stands in for binary `ℕ`; the dyadic bijection is polynomial-time both ways.

See [DESIGN.md](DESIGN.md) for every modelling choice and its justification.

## Definitions at a glance

- `FP k g`: Cobham's class (`OwfProvability/FP.lean`).
- `Circuit`: straight-line `¬/∧/∨` programs; size = gates + outputs.
- `Adversary`: `run ∈ FP₃` on `(1ⁿ, y, r)`, with `r ∈ {0,1}^{n^a}` uniform.
- `IoStrongOWF f`: `f ∈ FP`, and for every adversary and every `k`, at infinitely many `n`,
  `Pr_{x,r}[f(A(1ⁿ, f x, r)) = f x] < n^{-k}`.
- `L_PV`, `True₀ := {φ universal | Word ⊨ φ}`, provability `True₀ ⊨ᵇ φ` (`OwfProvability/PV.lean`).
- `invAvg f c d n₀ slack`: `∀u ∃W ∀Z, matrix(u, W, Z) = 1`, where:
  - `W = (C, t, k, E, G)`;
  - the matrix checks size bounds (`|C| ≤ nᶜ`, `1 ≤ t ≤ nᵈ`, `k ≤ t ≤ k·nᶜ`, …);
  - and, at each `Z = (z, j)`, checks that `E(z, j)` is a canonical code of a point of
    `X_C = {x : f(C(f x)) = f x}` or of a dummy below `slack(n) ≤ 2ⁿ/(8nᶜ)`, with `G(E(z, j)) = (z, j)`.
- `InvAvgUnprovable f`: `True₀` proves no member.

## Main declarations

| declaration | file |
|---|---|
| `invAvgUnprovable_iff_ioStrongOWF` | `Main.lean` |
| `ioOWFExists_iff_invAvgUnprovable` | `Main.lean` |
| `invAvgUnprovable_of_ioStrongOWF` (Theorem A) | `Unprovability.lean` |
| `invAvg_provable_of_not_ioStrongOWF` (Theorem B) | `Provability.lean` |
| `invAvg_provable_of_worstCaseInverter` | `Provability.lean` |
| `trueZero_proves_aea_of_witness` | `PV.lean` |
| `invAvg_sound`, `card_good_le` (Lemma D) | `Sentence.lean` |

## Related formalizations

[cslib-frontier](https://github.com/cslib-community/cslib-frontier) (Lean) machine-checks one-way
functions against uniform PPT, Yao's weak-to-strong amplification, Nisan–Wigderson PRGs, and Levin's
`Kt`. It has no bounded arithmetic, KPT or provability. This repository does not depend on it: it
stays on the timed-kt toolchain (Lean / Mathlib v4.33.0). See [PRIOR_ART.md](PRIOR_ART.md).

## Research notes

[papers/](papers/) holds paper proofs on a related question: oracle constructions showing that
"a uniformly secure one-way function exists ⇒ NEXP ⊄ P/poly" has no relativizing proof and none
in several formalizations of algebrization, for stated ranges of security. They are separate from the Lean development above: not machine-checked,
not peer reviewed, checked by automated review only. See [papers/README.md](papers/README.md).

## Build

Lean `v4.33.0`, Mathlib `v4.33.0` (commit `db584cd6`).

```
lake exe cache get
lake build
```

`scripts/audit.sh` rejects `axiom`, `admit`, `unsafe`, `native_decide`, `implemented_by`, resource
overrides, and (outside comments) `opaque`, `@[extern]` and `@[csimp]`. It also checks that the
`sorry` count matches `SORRIES.md`.
`scripts/check_axioms.sh` prints the axioms of the main declarations and fails if a listed name is
missing; with `STRICT=1` it fails on anything beyond `propext`, `Classical.choice`, `Quot.sound`. The `sorry` register is empty.

## References

- J. Krajíček, P. Pudlák, G. Takeuti. Bounded arithmetic and the polynomial hierarchy. APAL 52, 1991.
- R. Impagliazzo, A. Wigderson. P = BPP if E requires exponential circuits. STOC 1997.
- J. Krajíček, I. C. Oliveira. Unprovability of circuit upper bounds in Cook's theory PV. LMCS 13(1), 2017.
- J. Bydžovský, J. Krajíček, I. C. Oliveira. Consistency of circuit lower bounds with bounded theories.
  LMCS 16(2), 2020.
- M. Carmosino, V. Kabanets, A. Kolokolova, I. C. Oliveira. Learn-uniform circuit lower bounds and
  provability in bounded arithmetic. FOCS 2021.
- I. C. Oliveira. Meta-mathematics of computational complexity theory. SIGACT News Complexity Column
  124, 2025.
- E. Jeřábek. Approximate counting in bounded arithmetic. JSL 72(3), 2007.
- A. Cobham. The intrinsic computational difficulty of functions. 1965.
- L. Levin. One-way functions and pseudorandom generators. Combinatorica 7(4), 1987.
- A. C. Yao. Theory and applications of trapdoor functions. FOCS 1982.

## License

Apache-2.0. Copyright 2026 Nicholas Holden.
