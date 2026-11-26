# Design

This file says what is machine-checked, what enters as a named hypothesis, and how each object is
modelled. It is the contract the code is held to.

## 1. The result

For a polynomial-time function `f`, `InvAvg(f)` is a family of `∀∃∀` sentences of the language
`L_PV`. Each says: at every length `n ≥ n₀`, some circuit of size `nᶜ` inverts `f` on an `n^{-c}`
fraction of inputs, with an explicit counting certificate. `True₀ = Th_∀(L_PV)` is the set of all
true universal `L_PV` sentences.

| | statement | hypotheses |
|---|---|---|
| Theorem A | `f` io strongly one-way ⇒ `True₀` proves no member of `InvAvg(f)` | KPT witnessing |
| Theorem B | `f ∈ FP` not io strongly one-way ⇒ `True₀` proves some member | PRG hypothesis (from EHard via IW97) |
| Main | `True₀ ⊬ InvAvg(f)` ⟺ `f` io strongly one-way | both |
| Corollary | for `f` universal for one-wayness: io-OWFs exist ⟺ `True₀ ⊬ InvAvg(f)` | both, plus universality of `f` |
| Worst case | a polynomial-time inverter on every image ⇒ `True₀` proves a member (informally, `True₀ ⊬ InvAvg(f)` then implies `P ≠ NP`; not formalized, as P and NP are not defined here) | none |

The theorems are stated **per function**. Levin's universal function is needed only for the
corollary.

## 2. Modelling decisions

### 2.1 Universe and polynomial time
- The universe of discourse is `Word = List Bool`.
- `FP` is **defined** as Cobham's function algebra on words (`OwfProvability/FP.lean`):
  - base functions: the empty word, the successors `x ↦ b::x`, projections, and smash
    `0^{|x||y|}`;
  - closure under composition and limited recursion on notation.
- **Trusted, not formalized:** Cobham's theorem, i.e. that this class equals Turing-machine
  polynomial time.
- **Why this choice:**
  - The same class is the symbol set of Cook's PV, so `L_PV` is literally "one symbol per Cobham
    function".
  - Closure under composition is free.
  - No explicit clock is needed anywhere. Adversaries are FP functions of a random string, and PRGs
    fool circuits, not timed machines.
- **Alternatives considered:**
  - A clocked machine model (for example a reusable register machine with a verified universal
    machine). It would be needed for an explicit Levin universal function, but every closure fact
    would then cost a program construction.
  - An abstract "class with closure properties". This risks uninhabited assumptions.
  - See §6 for the rationale behind the choice.

### 2.2 Circuits
- Circuits are straight-line programs over `¬, ∧, ∨` with input and constant gates.
- Size = number of gates + number of outputs.
- Evaluation is total: a missing wire reads `false`.
- Inside sentences a circuit is a word. The decoder is total, so `∃ word` = `∃ circuit`.

### 2.3 Probability and one-wayness
- There is no measure theory. `Pr_{x ∈ {0,1}ⁿ}[P]` is `|{x ∈ words n : P x}| / 2ⁿ`.
- An `Adversary` is `run ∈ FP₃` on input `(1ⁿ, y, r)`, with coins `r ∈ {0,1}^{n^a}`.
- `successProb f A n = Pr_{x,r}[f(A(1ⁿ, f x, r)) = f x]`.
- `IoStrongOWF f := f ∈ FP ∧ ∀A ∀k, ∃ᶠ n, successProb f A n < n^{-k}`.
  - This is the standard io notion: every polynomial is eventually below some `nᵏ`.
  - It is security against uniform PPT. Non-uniform security is not needed, because the KPT
    student is uniform.

### 2.4 Provability in `True₀`
- `L_PV` (`OwfProvability/PV.lean`):
  - function symbols of arity `k` are the `k`-ary FP functions;
  - there are no relation symbols besides equality;
  - built with Mathlib's `FirstOrder.Language`.
- The standard model is `Word`, with each symbol denoting its function.
- `True₀ := {φ | φ.IsUniversal ∧ Word ⊨ φ}`, using Mathlib's `IsUniversal`.
- **Provability is semantic consequence** `T ⊨ᵇ φ` (Mathlib).
  - Gödel completeness (cited) identifies it with derivability in any complete calculus.
  - Mathlib has no derivation calculus. Soundness for the standard model is then a one-liner
    (`trueZero_sound`).
- The key point: **a true universal sentence is an axiom of `True₀`.**
  - Theorem B reduces to exhibiting a polynomial-time witness function `w` with
    `∀u ∀Z, matrix(u, w u, Z) = 1` true in `Word`.
  - The logical step is `trueZero_proves_aea_of_witness`, which is **proved**.
- Carrier: Cook works over binary `ℕ`. The dyadic bijection `ℕ ≃ {0,1}*` is polynomial-time both
  ways, so the two standard models are isomorphic `L_PV`-structures. This is stated in the docs and
  not formalized; an optional later lemma could cover it.

### 2.5 The sentence `InvAvg^{ae,slack}_{c,d,n₀}(f)` (`OwfProvability/Sentence.lean`)
- The sentence is `∀u ∃W ∀Z, matrix(u, W, Z) = 1` with `n = |u|` (Log scale).
- The witness block is `W = (C, t, k, E, G)`; the counterexample block is `Z = (z, j)`.
- The matrix holds vacuously at `n < n₀`. Otherwise:
  - **`Syn`:** `|C| ≤ nᶜ`, `1 ≤ t ≤ nᵈ`, `|E|, |G| ≤ nᵈ`, `k ≤ t ≤ k·nᶜ`.
  - **`CertOK` at well-formed `(z, j)` (`|z| = n`, `j < k`):**
    - `o = E(z ++ bin_L j)` has length exactly `1 + n + L`, with index `i < t`;
    - `o` is either a real point `x ∈ X_C` or a dummy `m < slack(n)`;
    - `G(o) = z ++ bin_L j`.
- **Admissible slack:** an FP-computable `slack(n) ≤ 2ⁿ / (8nᶜ)`.
- `InvAvgUnprovable f` means `True₀` proves no member, for any `c, d, n₀` and any admissible slack.
  This is the strongest form, and the one Theorem A gives.
- **Faithfulness lemmas:**
  - Lemma D (`card_good_le`): #good `(z, j)` ≤ `(|X_C| + slack)·t`.
  - Its corollary `density_of_certificate`: validity at every `Z` forces `μ_C ≥ (7/8)·n^{-c}`.
  - `invAvg_sound`: a provable member yields real inverting circuits.

## 3. Checked versus assumed

| ingredient | status |
|---|---|
| `True₀`, semantic provability, soundness | defined; soundness **proved** |
| true universal witness ⇒ `True₀`-provable (one-round KPT converse) | **proved** |
| general-`r` KPT converse | **proved** |
| KPT witnessing (Krajíček–Pudlák–Takeuti 1991) | a **known theorem, not yet formalized**; it enters as the theorem argument `KPTWitnessing`, a weakening of KPT. Proving it from Mathlib's compactness theorem is planned |
| PRGs from EHard (Impagliazzo–Wigderson 1997) | **conditional hypothesis** `PRGHypothesis`, which EHard implies (IW97 cited, not formalized) |
| Cobham = polynomial time | modelling choice (trusted) |
| specific functions are in FP | **proved** (closure library `FPLib.lean`, universal evaluator `CircuitFP.lean`) |
| FP ⊆ P/poly | **proved** (compiler by induction on the Cobham derivation, `CircuitCompile.lean`) |
| FP ⊆ P-uniform poly-size circuits with an FP builder | **proved** (the compiled families are described by polynomial-time unary arithmetic, `CircuitDesc.lean`, `CircuitBuild.lean`) |
| Lemma D, faithfulness, sampling inverter, derandomization, shift and identity certificates | **proved** |
| assembly of Theorem A | **proved**, standard axioms only (given `KPTWitnessing`) |
| assembly of Theorem B, Main, Corollary, worst case | **proved**, standard axioms only (given the hypothesis arguments) |
| io Levin universality + Yao amplification for `f_univ^⊗` | **not formalized** (Levin 1987; Yao 1982; the io version is expected to follow from the same proofs at infinitely many lengths; this has not been checked). The corollary assumes `UniversalForOWF f`; see §5 |

**Dependence on the matrix lemma.** The definition of `invAvg` uses `matrixFun_fp` (the proof
that the matrix is an `L_PV` symbol). That lemma is proved (S1), so the sentence itself depends on
no open lemma.

The final theorems depend on exactly two named hypotheses, `KPTWitnessing` and `PRGHypothesis`
(and, for the corollary, `UniversalForOWF f`), plus the trusted modelling (Cobham's theorem, Gödel
completeness). Every infrastructure fact is proved, not assumed; the `sorry` register is empty.

## 4. Vacuity guards (mandatory)

Each object the theorems quantify over or assume gets an inhabitation witness and, where it makes
sense, a separating example (`OwfProvability/Guards.lean`).

| object | inhabited / not trivially true | separating example |
|---|---|---|
| `Adversary` | `adversary_inhabited` | — |
| `IoStrongOWF` | `not_ioStrongOWF_id` (proved) | — |
| `InvAvgUnprovable` | `not_invAvgUnprovable_id`: `True₀` proves `InvAvg(id)` (proved) | Theorem A without its OWF hypothesis fails at `f = id` |
| `InvAvg` members | `invAvg_sound`, `Syn.one_le_k` | — |
| `Syn` | design guard: `1 ≤ t` is required. Without it, `t = k = 0` satisfies `k ≤ t ≤ k·nᶜ`, no `j < k` exists, and every member would be trivially true | — |
| `CertOK` | canonical output length, so decoding is injective and the counting is sound | — |
| `AdmissibleSlack` | `zeroSlack_admissible` (proved) | slack is bounded by `2ⁿ/(8nᶜ)`, so dummies cannot make up the density |
| `FoolsAt` | `foolsAt_id` (proved) | `not_foolsAt_seedZero` (S9) |
| `KPTWitnessing` | converse proved for any number of rounds (`trueZero_proves_aea_of_kpt`); KPT is a theorem (proof planned) | — |
| `PRGHypothesis`, `IoOWFExists` | open; cannot be guarded | — |
| `UniversalForOWF` | **warning:** `exists_universalForOWF` shows it is classically satisfiable by a non-explicit `f`, so the corollary has content only for an explicit `f` | — |

Theorem B has no separating example for its PRG hypothesis, since producing one would settle open
problems. That is stated, not hidden.

The sentence's matrix symbol needs the proof `matrixFun_fp` (S1), which is proved. Every guard is
proved, with standard axioms only (or a subset): `adversary_inhabited`, `not_ioStrongOWF_id`,
`not_invAvgUnprovable_id`, `invAvg_sound`, `Syn.one_le_k`, `zeroSlack_admissible`, `foolsAt_id`,
`not_foolsAt_seedZero`, `trueZero_proves_aea_of_witness`, `trueZero_proves_aea_of_kpt`,
`trueZero_sound` and `exists_universalForOWF`.

## 5. Not in scope

- **The explicit universal function `f_univ^⊗`** (Levin's universal function on a concrete clocked
  machine, with `n²` blocks), and a proof that it is in FP. Then `UniversalForOWF f_univ^⊗` becomes
  the single remaining named hypothesis of the corollary (Levin 1987 + Yao 1982 amplification).
  - This needs a concrete machine model with a verified clocked universal interpreter, plus a
    Cobham simulation of that machine to show `f_univ ∈ FP`.
- Theories other than `True₀`: VAPC₁ and V¹ + dWPHP(VPV₁) via the CKKO21 witnessing theorems. These
  have analogous witnessing theorems (Carmosino–Kabanets–Kolokolova–Oliveira 2021), but
  formalizing two-sorted theories is out of scope.
- The general converse of `density_of_certificate` (density ⇒ certificate with a polynomial loss, by random shifts) is not formalized; Theorem B needs only its derandomized instance (`witness_of_detInverter`).

## 5a. Decisions taken for v1

- **Machine model: hybrid.** Cobham's algebra is used throughout. A later module will simulate a
  concrete clocked machine inside Cobham, to place an explicit `f_univ` in FP; it is done last.
- **No dependency on cslib-frontier in v1.** It is cited instead.
- **Framing:** the per-function theorem is the headline.
- **KPT:** a named hypothesis in v1. Proving KPT from Mathlib's compactness theorem (Herbrand's
  theorem plus counterexample elimination) is planned as a separate later stage.

## 6. Design rationale

1. **Machine model.** Cobham's algebra makes Theorems A and B cheapest and is literally the symbol
   set of PV. An explicit universal function needs a clocked machine; it will be placed in FP by
   a separate simulation module.
2. **Dependencies.** No dependency on other complexity libraries in v1, so that the repository
   stays on the Lean / Mathlib v4.33.0 toolchain of nickroci/timed-kt.
3. **Framing.** The per-function theorem is the headline; the universal-function form is a
   corollary.
4. **KPT.** It is a theorem of first-order logic whose formalization is a self-contained later
   stage; until then it is a theorem argument.

## 7. Notes on the family

Some members are false in the standard model, harmlessly, since the family ranges over all
`c, d, n₀`:
- if `n₀ ≤ 1`: at `n = 1` we have `nᵈ = 1`, so `Syn` forces `|E| ≤ 1`, and a circuit of size `≤ 1`
  outputs no complete pair, so `E.run` has length `0 ≠ 1 + n + L`;
- if `d = 0`: `nᵈ = 1` at every length, with the same effect.
