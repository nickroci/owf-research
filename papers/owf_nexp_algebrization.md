# One-way functions and NEXP ⊆ P/poly in algebrizing worlds

[author]

Draft of 26 November 2026.

**Review status. This manuscript has not been peer reviewed.** The proofs are paper proofs; nothing
here is machine-checked. It has been checked by automated review only. Automated reviewers are
not independent of the drafting process and can share its blind spots.
Several results answer questions stated as open in 2009 with short proofs, which is the profile of
a real result and equally of an overlooked error. **A read by an outside expert is needed before
any result here is claimed.** Section 11 gives the status of each result separately, including
which statements are conditional on which lemmas of this paper.

## Abstract

If a one-way function is secure against polynomial-size circuits then NP ⊄ P/poly, by a two-line
argument that relativizes. For a one-way function secure against *uniform* probabilistic
algorithms, no circuit lower bound is known to follow, not even NEXP ⊄ P/poly. We ask whether the
implication "a uniformly secure one-way function exists ⇒ NEXP ⊄ P/poly" can be proved by
relativizing or algebrizing techniques, and we give oracle constructions which say that it cannot,
in each of the frames below.

- **The axiomatic frame of Impagliazzo, Kabanets and Kolokolova (IKK).** There is an oracle A
  consistent with their strong Arithmetic Checkability axiom ACT∗ such that NEXP^A ⊆ P^A/poly, with
  oracle queries of unrestricted length, and a function in FP^A is one-way against probabilistic
  A-machines of time 2^{n/4}, with success probability at most 2^{-n/12}. So the implication is not
  provable from arithmetic checkability, for any security of the hypothesis up to that level.
- **Affine relativization (Aydınlıoğlu and Bach).** There is an affine oracle with NEXP ⊆ P/poly
  and a one-way function secure against time 2^{n/5} with success at most 2^{-n/40}.
- **Relativization.** The same parameters at a plain oracle, by retuning an earlier construction.
- **Pairs in the sense of Aaronson and Wigderson.** The oracle A of the first item, with its
  canonical multilinear extension over ℤ and over every finite field, is a pair in their sense,
  and the extension is computable from A in polynomial time. So the implication fails at such a
  pair, for one-way functions computed with the oracle, at security 2^{Ω(n)} (Theorem W, a
  corollary of the first item).

Along the way the constructions, if correct, answer three problems that IKK state as open: an
ACT-consistent oracle with a one-way function (unconditionally); one with NEXP ⊆ P/poly for
unrestricted queries; and one with EXP ⊆ P/poly. Each is obtained alone and then together with
the others.

The IKK oracles are disjoint unions of two Fortnow self-algebrizing encodings, and all secrets are
XOR-shared between the two halves, so that a query algorithm is a two-party protocol. The tools
are elementary: a bound, by Pinsker's inequality and subadditivity of entropy, on what a short
protocol learns about a planted row inside a dense rectangle (Lemmas HP and C⁺⁺); and a two-party
plant-or-block lemma, proved by the minimax theorem taken over tests (Theorem TPB′). We also show
that the natural form of that lemma, with a budget polynomial in the machine's running time, is
false.

For an explicit one-way function g, computed with no oracle, we show conditionally that the
corresponding implication has no relativizing proof either, for a stated range of security, and
we delimit the forms that remain unbarred.

No new technique is claimed. The results are barriers. They are not a route to one-way functions,
to circuit lower bounds or to P ≠ NP, and they give no evidence for or against any of them.

## 1. Introduction

### 1.1 The question

Call a function f *uniformly one-way* if it is computable in polynomial time and every
probabilistic polynomial-time algorithm inverts it with negligible probability. Call it
*non-uniformly one-way* if the same holds for polynomial-size circuits.

- If a non-uniformly one-way function exists then NP ⊄ P/poly: with NP ⊆ P/poly, prefix search by
  circuits inverts every polynomial-time function. This relativizes.
- For a uniformly one-way function the same argument gives only NP ⊄ BPP. Whether a uniformly
  one-way function forces any non-uniform lower bound is open. The weakest natural target is

  > **(X)** if a uniformly one-way function exists, then NEXP ⊄ P/poly.

  NEXP is a natural level at which to ask: the easy-witness method of Impagliazzo, Kabanets and
  Wigderson [IKW] [verify] turns circuit upper bounds for NEXP into uniform collapses by arguments
  that do not relativize, so (X) is a place where a non-relativizing proof could conceivably
  exist.

We ask which proof techniques can establish (X). Stronger hypotheses give weaker implications, so
a barrier is stronger when the one-way function at the barrier oracle is more secure. We therefore
state the security reached in each construction: quasi-polynomial, subexponential 2^{n^ε}, or
exponential 2^{εn}. The implication (X) with EXP, PSPACE or NP in place of NEXP is stronger than
(X); barring those is weaker than barring (X), and they appear below as intermediate results.

### 1.2 Three frames

A statement *relativizes* if it holds relative to every oracle. Algebrization, introduced by
Aaronson and Wigderson [AW], refines this: a technique algebrizes if it still works when one side
of a statement has access to a low-degree extension of the oracle. Three formalizations are used
here (Section 2 has the definitions).

| | [AW] | [AB] | [IKK] |
|---|---|---|---|
| object | a pair (A, Ã); the builder chooses Ã | an affine oracle (canonical extension over GF(2^k), all k) | an oracle A with NP^A = ALG-PF^A |
| ring | finite fields; ℤ in their §6 | characteristic 2 only | ℤ |
| extension | any extension of bounded multidegree | canonical, multilinear | any polynomial family of polynomial degree, but computable in P^A |
| access | asymmetric | symmetric | symmetric |
| closed under inference | not known | yes | yes |

The frames are not known to be comparable. Aydınlıoğlu and Bach write: "Whether our definitions
imply IKK's or Fortnow's, or vice versa, is not clear; we do not know if algebrizing in one sense
can be shown to imply the other." [IKK] write that they "cannot prove that 'being a consequence of
ACT' characterizes algebrizing techniques in the sense of" [AW]. So a barrier in one frame is not
known to give one in another, and we treat each frame separately.

### 1.3 Results

Throughout, *one-way almost everywhere against time T(n) with success ε(n)* means: every clocked
probabilistic oracle machine of running time at most T(n) inverts f on a uniformly random input of
length n with probability at most ε(n), for all sufficiently large n (Section 2.1). Time and
success are measured in the input length n of f.

**Table 1. Results by frame.** "Every outcome" and "probability 1" refer to the randomness of the
construction. Statuses are from automated review only (Section 11).

| frame | theorem | collapse at the oracle | one-way function at the same oracle | scope limits |
|---|---|---|---|---|
| IKK (ACT∗) | I₀ | none claimed | time 2^{n/4}, success < 2^{-n/4} (prob. 1) | uniform adversaries only |
| IKK (ACT∗) | I | NP ⊆ AP ⊆ P/poly; every polynomial-time function inverted by circuits (every outcome) | time 2^{n/4}, success < 2^{-n/4} (prob. 1) | collapse at alternating polynomial time only |
| IKK (ACT∗) | N | NTIME(2^n) ⊆ SIZE(O(n)); NEXP = BPP; unrestricted queries | none: no one-way function exists there | — |
| IKK (ACT∗) | E, E′ | EXP ⊆ P/poly, unrestricted queries (prob. 1) | time 2^{τn} for every τ < 1, success ≤ 2^{-(1−τ)n/4} (prob. 1) | NEXP ⊆ P/poly at this oracle: not determined |
| IKK (ACT∗) | T | NEXP ⊆ P/poly, unrestricted queries (prob. 1) | time 2^{τ(log n)^k}, success ≤ 2^{-σ(log n)^k/2}, τ + 4σ < 1 | one oracle per k; one fixed quasi-polynomial |
| IKK (ACT∗) | **U** | **NEXP ⊆ P/poly**, unrestricted queries (prob. 1) | **time 2^{n/4}, success ≤ 2^{-n/12}** (prob. 1) | conditional on the lemmas listed in §11; a variant of T's process |
| [AW] pairs, canonical multilinear extension over ℤ and over every finite field | Cor. Z | as I and as N, in every assignment of oracle and extension | as I, at time 2^{εn} for a small ε > 0 | failure at a pair only; for E, E′, T the transfer is stated but not separately reviewed |
| [AW] pairs, canonical multilinear extension over every finite field and over ℤ | **W** | NEXP^Ã ⊆ P^A/poly, queries to the extension unrestricted (prob. 1) | time 2^{n/(4d′)} for every d′ > d, success ≤ 2^{-n/12} (prob. 1); d ≤ 6 is the exponent of the cost of one extension query | a corollary of U and conditional on it; failure at a pair only; functions computed with the oracle only |
| AB affine (characteristic 2) | A | NEXP ⊆ P/poly, unrestricted queries to the extension (every outcome) | time 2^{n/5}, success ≤ 2^{-n/40} (prob. 1) | AB's frame only; not an [AW] pair over all fields; not an IKK model |
| relativization | P | NEXP ⊆ P/poly (every outcome) | time 2^{n/5}, success ≤ 2^{-n/40} (prob. 1) | a retuned and simplified version of an earlier construction |
| relativization, explicit g ∈ FP | EX | NEXP ⊆ P/poly (every outcome) | g stays one-way against oracle machines, at the levels of Table 2 | conditional on a real-world one-way function of a stated strength |

In all rows the one-way function is in FP relative to the oracle and is secure against *uniform*
machines only. Wherever NP ⊆ P/poly holds at the oracle, the same function is inverted by
polynomial-size oracle circuits; this is forced, since the non-uniform form of (X) relativizes.

**Corollary (unprovability).** If Theorem U stands, then (X) is not provable in the theory
RCT + ACT∗ of [IKK], in the model-theoretic sense, for any security of the hypothesis up to
"time 2^{n/4}, success 2^{-n/12}". In particular this covers the hypothesis "secure against every
quasi-polynomial time bound" and the hypothesis "secure against time 2^{n^ε}". The same holds
with NQP in place of NEXP. If Theorem A stands, (X) has no affinely relativizing proof for
security up to "time 2^{n/5}, success 2^{-n/40}"; if Theorem P stands, none that relativizes.
If Theorem U stands, then by Theorem W (X) also fails at a pair in the sense of [AW], over ℤ and
over every finite field, in every assignment of the oracle and its extension to the classes, for
one-way functions computed with the oracle (Section 6.1).

Under the convention that "2^{εn}-secure" means time 2^{εn} **and** success at most 2^{-εn}, the
barred ranges are ε ≤ 1/12 in the IKK frame and ε ≤ 1/40 in the affine and plain frames. Nothing
is claimed for larger ε (Section 9).

### 1.4 The open problems of [IKK]

[IKK] re-prove most non-algebrization results of [AW] in their framework and state what they
could not do. Three of their problems are addressed here.

1. *A one-way function.* The closing list of open questions in the STOC 2009 version asks: "Is
   there an ACT-consistent oracle O relative to which there exist one-way functions in P^O secure
   against BPP^O?" If one-way functions exist, the empty oracle is such an O (arithmetization is a
   theorem, so the empty oracle is ACT-consistent). We read the question as asking for an
   unconditional construction; that reading is ours. **Theorem I₀** gives one.
2. *NEXP ⊆ P/poly.* "We do not know how to construct an ACT-consistent oracle O so that
   NEXP^O ⊆ P^O/poly. We state the following much weaker result for the case where oracle access
   is restricted to polynomial-length queries only; however, such a restriction is very
   unsatisfactory, and it would be interesting to remove it." **Theorem N** removes it.
3. *EXP ⊆ P/poly.* "We do not know how to get an oracle O consistent with ACT so that
   EXP^O ⊆ P^O/poly (although we do have this inclusion infinitely often.)" Theorem N gives this,
   and **Theorem E** gives it together with a one-way function.

Aydınlıoğlu and Bach record problem 2 as open in the comparison table of [AB], where the entry
for [IKK] under NEXP ⊄ P/poly is a question mark. We found no later answer to any of the three;
that is absence of evidence only (Section 10).

### 1.5 Techniques, in brief

*Two shares.* The oracles in the IKK frame are A = A₁ + A₂, where A_i is Fortnow's self-algebrizing
encoding of a language L_i. Every such A is consistent with ACT∗, whatever L₁ and L₂ are. A query
to A is answered by A₁, a function of L₁ alone, or by A₂, a function of L₂ alone. So an algorithm
with oracle A is a protocol between Alice, who holds L₁, and Bob, who holds L₂, with one bit of
communication per query. This is the reduction of [AW], applied to pairs of encodings by [IKK].
An encoding hands the adversary integer values of low-degree extensions, each of which may depend
on exponentially many bits of the encoded language; the two-party view charges every such query
one bit, whatever it computes.

*XOR sharing.* Every secret is stored as the XOR of a bit of L₁ and a bit of L₂: the values of the
one-way function f = F¹ ⊕ F², and the answers of the solver that gives small circuits. Each share
alone is noise. XOR sharing across two oracle halves, for circuit upper bounds in the frame of
[AW], is due to Chen, Hu and Ren [CHR].

*Rectangles instead of frozen bits.* Classical constructions (Wilson's [W]) freeze the few oracle
bits a computation reads. In an encoding nothing is untouched by a long query. We freeze the
*rectangle* of pairs (L₁, L₂) on which a transcript occurs. The state of a construction is a
rectangle, and its cost is the rectangle's *deficiency*, the number of bits by which it falls
short of the full space.

*Hiding a planted row.* The advice for a level of the collapse is one row z of a table whose XOR
across the two halves spells the level's answers. The row is planted on one side only, after the
answers have been fixed. Lemma HP bounds, by √((D + c)/N), what a c-bit protocol can notice about
a plant among N rows in a rectangle of deficiency D.

*Nondeterministic machines.* For a deterministic machine a transcript rectangle fixes the answer.
For a nondeterministic one it does not, and the stage must move to a rectangle on which
acceptance is constant, without the move being visible to short protocols. Theorem TPB′ produces a
distribution over such rectangles by a minimax argument over tests.

*Where the hybrid stops.* Security is proved by a hybrid over levels, from the top down. The
hybrid may stop at any level; what is left is a rectangle of known deficiency, and inverting f on
a rectangle of deficiency D costs √((D + T)/2^n) (Lemma C⁺⁺). Stopping at level n^{1/k} rather
than log n is what gives exponential security.

### 1.6 What is new and what is not

- **Not new: the ingredients.** The axioms, Fortnow's encoding as a source of ACT∗ models, the
  disjoint union and the two-player simulation are from [F], [AW] and [IKK]. Pinsker's inequality
  with subadditivity of entropy is the standard toolkit for product distributions. Minimax over
  distinguishers with sampling is the proof pattern of the hard-core lemma and of dense-model
  theorems [verify]. Plant-or-block is Wilson's force-or-not rule with a threshold.
- **Not new: collapses alone.** [IKK] have P = PSPACE at an ACT∗ model (their Thm 4.1(1)) and
  NEXP with polynomial-length queries in P/poly (their Thm 4.10). [AW] have NEXP^Ã ⊂ P^A/poly at a
  pair (their Thm 5.6). [AB], Theorem 53, have NEXP ⊂ P/poly at an affine oracle. None of these
  has a one-way function.
- **Not new: XOR sharing inside rectangles.** The coding step of Theorem N is in substance a
  lemma of [CHR] (their Lemma 1.9, informal version of their Lemma 3.2). The two-query circuit
  "hard-wire an index, query both halves, take the XOR" is theirs.
- **Closest prior statement to Theorem I₀.** [IKK], Lemma 4.6: for random L₁, L₂ with encodings
  A₁, A₂, a distributional disjointness bound gives NP^{A₁+A₂} ⊄ io-SIZE(2^{n/4}). Theorem I₀
  replaces the hard instance by a planted one that can be sampled with its solution. That is a
  short step.
- **Closest prior statement to Lemma C⁺⁺.** Chawin, Haitner and Mazor [CHM] bound function
  inversion when the function is a sum of two shares and the advice is computed by a two-party
  protocol. At constant success probability their bound has the same shape as ours and should be
  credited to them. The form for exponentially small success is what we did not find there, as
  far as the pages we read show (Section 10).
- **New, if correct.** The conjunction of a uniformly secure one-way function with each collapse,
  at models of ACT∗ and at affine oracles; Theorem N at a model of ACT∗; the refutation of the
  polynomial-budget plant-or-block lemma and the proof of the larger-budget one; the exponential
  security in all three frames, and at a pair in the sense of [AW] (Theorem W, a corollary of
  Theorem U). Each is labelled "new result, known technique", and none is
  established as new: the searches made (Section 10) found no prior statement, which is absence
  of evidence only.
- **The relativized baseline.** That (X) does not relativize, with a one-way function of security
  2^{n^{1/4}}, was shown by an earlier unpublished construction of the author. Theorem P retunes that
  construction; its improvement comes from the parameters alone (Section 6.2).

## 2. Preliminaries

### 2.1 Machines, classes, one-way functions

All oracles are languages. A + B denotes the disjoint union {0u : u ∈ A} ∪ {1u : u ∈ B}.

- *Clocked machines.* A clocked probabilistic oracle machine carries an explicit time bound. There
  are countably many. A machine running in time T makes at most T queries, each of length at
  most T.
- *Nondeterministic machines, normal form.* A nondeterministic oracle machine with clock T makes
  at most T steps on every path, and each step makes at most one binary nondeterministic choice
  or receives one oracle answer, never both. A machine with wider branching is converted with a
  slowdown by a constant depending on the machine only. Queries may have any length up to T.
- *Classes.* NTIME^A(t), EXP^A, NEXP^A, BPP^A are as usual, with no restriction on query length.
  The notation NEXP^{A[poly]} restricts queries to polynomial length. SIZE^A(s) is the class of
  languages with oracle circuits of size s, the size counting the fan-in of oracle gates.
  P^A/poly = ∪_c SIZE^A(n^c). AP is alternating polynomial time.
- *One-way functions.* Let f ∈ FP^A map {0,1}^n to {0,1}^{3n} for every n. For a probabilistic
  oracle machine M,

    succ_n(M, A) := Pr[ f(M^A(f(x°))) = f(x°) ],

  over uniform x° ∈ {0,1}^n and the coins of M. The input of M has length 3n; time bounds are
  measured in n. f is *one-way almost everywhere against time T with success ε* relative to A if
  for every probabilistic oracle machine M whose running time is at most T(n) for all large n,
  succ_n(M, A) ≤ ε(n) for all large n. Every polynomial is below 2^{n/4}, so such an f with
  T = 2^{n/4} is "a one-way function in P^A secure against BPP^A" in the phrase of [IKK], who
  give no formal definition.
- *Security levels.* f is secure against every quasi-polynomial if for every k it is one-way
  almost everywhere against time 2^{(log n)^k} with success 2^{-(log n)^k}. It is subexponentially
  secure if for some ε > 0 the same holds with 2^{n^ε}. Both follow from security against time
  2^{γn} with success 2^{-γ′n} for constants γ, γ′ > 0.

### 2.2 The axioms of [IKK]

Theorem numbers are those of [IKK]; they are the same in the STOC 2009 and the Dagstuhl versions.
The base theory RCT is that of Arora, Impagliazzo and Vazirani [AIV]; its standard models are the
classes P^O.

- **Polynomial family ([IKK], Def. 2.1).** A sequence of polynomials f_n: ℤ^n → ℤ of total degree
  n^{O(1)}. It is polynomial-time computable if (n, y₁, …, y_n) ↦ f_n(y₁, …, y_n) is in FP.
- **ALG-PF.** L ∈ ALG-PF iff there are a polynomial-time computable polynomial family {f_n} and a
  polynomial m(n) such that u ∈ L iff f_{n+m}(u, v) ≠ 0 for some v ∈ {0,1}^m.
- **ACT (weak axiom).** NP = ALG-PF. An oracle A is *consistent with ACT* if NP^A = ALG-PF^A.
- **ALG-PF∗.** As ALG-PF, with a polynomial-time witness function g: f(u, g(u)) = 1 if u ∈ L,
  f(u, g(u)) = 0 if u ∉ L, and f(u, v) = 0 for every Boolean v ≠ g(u).
- **ACT∗ (strong axiom).** P = ALG-PF∗. A is *consistent with ACT∗* if P^A = ALG-PF∗^A.
- **Self-algebrizing.** A is self-algebrizing if there is a polynomial family Ã in P^A that
  extends A under projection (A(u) = Ã_{n+1}(0, u) for Boolean u).

In the words of [IKK], "a complexity statement is algebrizing if it holds for all oracles that
satisfy the new Arithmetic Checkability axiom". The theories RCT + ACT and RCT + ACT∗ are closed
under deduction. What [IKK] prove from them: IP = PSPACE (Thm 3.1) and MA_EXP ⊄ P/poly (Thm
3.2(1)) from ACT; the fixed-polynomial lower bounds for PP and promise-MA and NEXP ⊆ MIP for
polynomial-length queries from ACT∗ (Thm 3.2(2)–(4)); and the Goldreich–Micali–Wigderson theorem
[GMW] in the form "if there is a one-way function in P^O secure against BPP^O then NP^O has
zero-knowledge proofs" (Thm 3.3). All of these therefore hold at every oracle of Section 5.

**Facts used.**

- **([IKK], Thm 2.3(3))** Every self-algebrizing oracle is consistent with ACT∗ and with ACT.
- **([IKK], Thm 2.4, after Fortnow)** For every language L there is a self-algebrizing A with
  L ∈ P^A and A ∈ PSPACE^L.
- **([IKK], Lemma 4.3)** If A₀ and A₁ are consistent with ACT∗, so is A₀ + A₁.

An independence result in this frame is proved by exhibiting an ACT-consistent oracle at which
the statement fails. This is unprovability in the model-theoretic sense, which [IKK] note is the
stronger sense.

### 2.3 Fortnow's encoding

Fix a pairing with |⟨y₁, …, y_k⟩| > |y₁| + … + |y_k|, each component coded by at least one bit,
injective on the set of all tuples. Given L, the encoding A is built in stages ([F], §5.3; [IKK],
proof of Thm 2.4). The slice of A at length 1 is empty. At stage n, let f_n be the unique
multilinear extension over ℤ of the slice of A at length n. Then, for all integer tuples c,

- ⟨0, b₁, …, b_n⟩ ∈ A iff b₁…b_n ∈ L;
- ⟨1, c₁, …, c_n⟩ ∈ A iff f_n(c) > 0;
- ⟨i+2, c₁, …, c_n⟩ ∈ A iff bit i of f_n(c) is 1.

No other strings are in A. Neither [F] nor [IKK] says what "bit i" means for a negative value; we
take the bits of |f_n(c)|, which with the sign query determine f_n(c). Since f_n is multilinear
with values in {0,1} on the cube, |f_n(c)| ≤ ∏_i (|c_i| + |c_i − 1|), so the number of bits is
polynomial in the size of c. That A is self-algebrizing is stated in [IKK] ("easy to see"); the
witnessing family is Ã_{n+1}(z, u) := f_n(u).

The proofs use the encoding only through the following properties.

- **(E1)** A_i is a function of L_i alone.
- **(S)** L_i(b) = A_i(⟨0, b₁, …, b_n⟩): one query. Its length is O(|b|) if the pairing has linear
  length.
- **(W)** For every N, the restriction of A_i to lengths ≤ N is a function of the restriction of
  L_i to lengths ≤ N − 2. *Proof.* A string added at stage n has n + 1 components of length at
  least 1, so its length exceeds n + 1; the pairing is injective across arities, so each string
  belongs to one stage. Induct on N. ∎ In particular each bit of A_i depends on finitely many bits
  of L_i. [IKK] use the same locality in the proof of their Lemma 4.8.
- **(E4)** A₁ + A₂ is consistent with ACT∗, for all L₁, L₂ (by the three facts of Section 2.2).

For Theorem N the alternative encoding A_i := TQBF^{L_i}, which [IKK] also offer in Thm 2.4, has
the same properties.

### 2.4 The two-party simulation, rectangles and deficiency

**The simulation ([AW], §4.3, Thm 4.11, in the form of [IKK], §4).** A query to A₁ + A₂ goes to
A₁ or to A₂. So an algorithm with this oracle is simulated by Alice holding L₁ and Bob holding
L₂, and the communication is the number of queries. In the words of [IKK], "we actually won't
even need any upper bound on the complexity of A_i". The owner of a query answers with one bit,
whatever the length of the query.

**Points and rectangles.** The languages L₁, L₂ will contain only strings of prescribed shapes,
their *coordinates*. A *point* is a pair (x, y), x the bits of L₁ and y the bits of L₂. A
*rectangle* is a product 𝒳 × 𝒴 of a set of x's and a set of y's. A deterministic protocol
partitions any rectangle into transcript rectangles. For a rectangle 𝑅 in a finite product space,
U(𝑅) is the uniform law on it.

**Deficiency.** For 𝒳 ⊆ Ω_A and 𝒴 ⊆ Ω_B in finite products of bits, D^X := log₂(|Ω_A|/|𝒳|),
D^Y likewise, and D(𝒳 × 𝒴) := D^X + D^Y. If a protocol of c bits is run on a point of law
U(𝒳) × U(𝒴) and σ is its transcript, then E_σ[D(R_σ)] ≤ D + c: the extra deficiency is
log₂(1/Pr[σ]), whose mean is the transcript entropy.

### 2.5 Pairs in the sense of [AW]

An *integer extension* of A ([AW], Def. 6.1) is a family Â_m: ℤ^m → ℤ that agrees with A on
{0,1}^m, has multidegree bounded by a constant, and has size(Â_m(u)) polynomial in m + size(u).
An *extension over finite fields* ([AW], Def. 2.2) is a family Ã_{m,F}: F^m → F, for all m and
all finite fields F, that agrees with A on the cube and has bounded multidegree. (Definition
numbers are those of the authors' full version of [AW].) [AW] define algebrization for inclusions
and separations, giving the extension to one side; the notion is not known to be closed under
inference. Accordingly we never say that an implication "does not algebrize" in their sense; we
say that it fails at a pair, under every assignment of oracle and extension to the classes
involved.

### 2.6 Affine oracles

In affine relativization [AB], the oracle is the canonical multilinear extension Õ of a language
O over all fields GF(2^k), presented as a language and given to both sides of a statement. The
resulting theory is closed under inference. Statements proved to relativize affinely include
IP = PSPACE and MA_EXP ⊄ P/poly ([AB], their Cor 34 and Thm 44, as cited in the reviews of this
work). We use one fact about such oracles: every Boolean query to Õ is one GF(2) parity of one
table of O. So a plant in O is visible to a tester only through a linear-algebra event, and a
tester making t queries exposes at most t dimensions ([AB], Lemma 51: "knowing t bits of a
codeword exposes at most t bits of the information word").

## 3. What a short protocol can learn about one row

**Setting.** Ω_A = ({0,1}^m)^N × Ω′_A and Ω_B = ({0,1}^m)^N × Ω′_B are finite products of bits. The
first factor is N *rows* of m bits. 𝒳 ⊆ Ω_A and 𝒴 ⊆ Ω_B are non-empty; ν := U(𝒳) × U(𝒴); D is
the deficiency of 𝒳 × 𝒴. For a row z, p_z and q_z are the laws of x_z and y_z under ν, and U is
the uniform law on {0,1}^m. For a transcript σ of a deterministic protocol on 𝒳 × 𝒴, R_σ is its
rectangle, D_σ its deficiency and p^σ_z, q^σ_z its row laws.

**Fact S (row marginals).** (1/N) Σ_z [TV(p_z, U) + TV(q_z, U)] ≤ √(ln 2 · D/N).

*Proof.* For x ∼ U(𝒳), Σ_z (m − H(x_z)) ≤ Nm − H(rows of x) ≤ log₂|Ω_A| − H(x) = D^X, by
subadditivity. Pinsker's inequality gives TV(p_z, U) ≤ √((ln 2/2)(m − H(x_z))). Jensen's
inequality over z gives (1/N) Σ_z TV(p_z, U) ≤ √((ln 2/2) D^X/N). The same holds for Bob, and
√a + √b ≤ √(2(a + b)). ∎

### 3.1 The uniform case

**Lemma C⁺ (symmetric plant, full space).** Let 𝒳 = Ω_A and 𝒴 = Ω_B, let K ∈ {0,1}^m, and let P_z
be ν conditioned on x_z ⊕ y_z = K. For every deterministic c-bit protocol π,

  (1/N) Σ_z TV(π under P_z, π under ν) ≤ √(ln 2 · c/N).

*Proof.* For a transcript σ, P_z(σ) = ν(σ)·ℓ(σ) with ℓ(σ) = 2^m Σ_a p^σ(a) q^σ(a ⊕ K). Write
u := 2^m p^σ and v := 2^m q^σ(· ⊕ K). For u, v ≥ 0 one has uv ≥ 1 − (1 − u)₊ − (1 − v)₊, and
E_a(1 − u)₊ = TV(p^σ, U) for uniform a. So ℓ(σ) ≥ 1 − TV(p^σ, U) − TV(q^σ, U). Both P_z and ν are
probability laws on transcripts, so TV = Σ_σ ν(σ)(1 − ℓ(σ))₊. Average over z by Fact S applied to
R_σ, then use Jensen's inequality over σ and E_σ D_σ ≤ c. ∎

A mixture over a uniformly random z is no easier to detect than the average over z. A shift that
is fixed in advance, and coins or other data independent of the point, are covered by fixing them
and averaging. The rate is probably c/N; only exponential decay is used.

An earlier version of the proofs of Theorems I₀ and I used, in place of Lemma C⁺, a reduction from
unique disjointness and Razborov's linear lower bound [R], with the bound 2√(c/(βN)) for an
absolute constant β. Lemma C⁺ removes that dependence. Both routes give the parameters stated.

### 3.2 A one-sided plant inside a rectangle

Symmetric conditioning is not hidden inside a general dense rectangle. Let 𝒳 be the set of x some
row of which equals a fixed string, and 𝒴 the set of y some row of which equals that string
shifted by K; both have small deficiency, and conditioning on x_z ⊕ y_z = K forces the two
special rows to coincide, which log N bits detect. The following plant avoids this by leaving
Alice's law unchanged.

**The one-sided plant.** Fix K ∈ {0,1}^m, a row z and a slack s ≥ 0. Draw x ∼ U(𝒳) and put
a := x_z.
- *Success*, if q_z(a ⊕ K) ≥ 2^{-m-s}: draw y ∼ U(𝒴 ∩ {y_z = a ⊕ K}).
- *Failure*, otherwise: draw y ∼ U(𝒴).

Call the law of (x, y) Q_z.

**Lemma HP (hidden plant).**

1. *Invariant.* Given (z, a, success), (x, y) is uniform on
   (𝒳 ∩ {x_z = a}) × (𝒴 ∩ {y_z = a ⊕ K}). Given (z, a, failure), it is uniform on
   (𝒳 ∩ {x_z = a}) × 𝒴.
2. *Hiding.* For every deterministic c-bit protocol π on 𝒳 × 𝒴 and **every** K,

     (1/N) Σ_z TV(π under Q_z, π under ν) ≤ √(ln 2 · (D + c)/N) + 2√(ln 2 · D/N) ≤ 3√((D + c)/N).

3. *Failure.* (1/N) Σ_z Pr[failure at z] ≤ 2^{-s} + √(ln 2 · D/N).
4. *Deficiency*, each side measured in its own space of unrevealed coordinates. Row z leaves
   Alice's space always, and Bob's space on success only. Alice's deficiency does not grow in
   expectation. Bob's grows by at most s on success and not at all on failure.

*Proof.* (1) x is uniform on 𝒳, and y is uniform on a set that depends on x only through a.

(2) Fix z and write p, q, p^σ, q^σ for the row-z laws. For a transcript σ,

  Q_z(σ) = ν(σ) · E_{a∼p}[u(a)·ṽ(a)],

with u := p^σ/p, and ṽ(a) := q^σ(a ⊕ K)/q(a ⊕ K) on success values of a, ṽ(a) := 1 on failure
values. (Check: Pr[x ∈ 𝒳_σ, x_z = a] = (|𝒳_σ|/|𝒳|) p^σ(a) and
Pr[y ∈ 𝒴_σ | y_z = b] = (|𝒴_σ|/|𝒴|) q^σ(b)/q(b); multiply and sum over a.)
- Since u, ṽ ≥ 0: u·ṽ ≥ 1 − (1 − u)₊ − (1 − ṽ)₊.
- E_{a∼p}(1 − u)₊ = TV(p^σ, p).
- Let g(b) := (1 − q^σ(b)/q(b))₊ where q(b) ≥ 2^{-m-s}, and g(b) := 0 elsewhere. Then g ∈ [0, 1]
  and (1 − ṽ(a))₊ = g(a ⊕ K). So
  E_{a∼p}(1 − ṽ(a))₊ = E_{b∼p⊕K} g(b) ≤ E_{b∼q} g(b) + TV(p ⊕ K, q) ≤ TV(q^σ, q) + TV(p ⊕ K, q).
- Q_z and ν are probability laws on transcripts, so
  TV = Σ_σ ν(σ)(1 − Q_z(σ)/ν(σ))₊ ≤ E_σ[TV(p^σ, p) + TV(q^σ, q)] + TV(p ⊕ K, q).
- By the triangle inequality through U, this is at most
  E_σ[TV(p^σ, U) + TV(q^σ, U)] + 2[TV(p, U) + TV(q, U)]. The shift K has dropped out.
- Average over z by Fact S, applied to R_σ and to 𝒳 × 𝒴; then Jensen's inequality over σ.

(3) Pr_{a∼p}[q(a ⊕ K) < 2^{-m-s}] ≤ Pr_{b∼q}[q(b) < 2^{-m-s}] + TV(p ⊕ K, q) ≤ 2^{-s} + TV(p, U)
+ TV(q, U). Average over z by Fact S.

(4) Alice: the new deficiency is D^X + log₂(1/p(a)) − m, with mean D^X + H(p) − m ≤ D^X. Bob on
success: D^Y + log₂(1/q(a ⊕ K)) − m ≤ D^Y + s. Bob on failure: nothing changes. ∎

**Remarks.**
- Lemma C⁺ is the case D = 0 of part 2: with 𝒳, 𝒴 full, symmetric conditioning and the one-sided
  plant are the same law.
- The shift K may be any function of what has been fixed before the plant. It may not depend on
  the other rows of the point: with K = ⊕_{k≠z}(x_k ⊕ y_k), Alice sends ⊕_k x_k and Bob compares
  with ⊕_k y_k. This is why the constructions reveal before they plant.
- The row z must be uniform and independent of everything. If z is weighted by how well the
  current state already agrees with K, a machine that reads both shares of a cell of a row z₀ and
  outputs their XOR makes z = z₀ almost surely, and the key row is public.

### 3.3 Inverting on a dense rectangle

Keep the setting. For each w ∈ {0,1}^m let π_w be a deterministic c-bit protocol on 𝒳 × 𝒴.

**Quantifiers.** The N rows are coordinates of both Ω_A and Ω_B. The rectangle 𝒳 × 𝒴 is fixed
first, before z and w. π_w may depend on the rectangle and on w; it may not depend on z.
Transcripts of π_w are prefix-free, of at most c bits. z is uniform on the N rows and independent
of (x, y).

- **Real_z**: (x, y) ∼ ν; w := x_z ⊕ y_z; σ := π_w(x, y).
- **Null**: (x, y) ∼ ν; w uniform and independent; σ := π_w(x, y).

**Lemma C⁺⁺.** (1/N) Σ_z TV((w, σ) under Real_z, (w, σ) under Null) ≤ √(ln 2 · (D + c)/N).

*Proof.*
1. Fix z, w and a transcript σ of π_w with rectangle R = 𝒳_σ × 𝒴_σ, ν(R) > 0 (other transcripts
   have mass 0 under both laws). Let p, q be the laws of x_z, y_z under U(R). By the rectangle
   property,
   Real_z(w, σ) = Σ_a Pr[x ∈ 𝒳_σ, x_z = a]·Pr[y ∈ 𝒴_σ, y_z = a ⊕ w] = ν(R)·Σ_a p(a) q(a ⊕ w),
   and Null(w, σ) = 2^{-m}·ν(R).
2. The ratio is ℓ(w, σ) = 2^m Σ_a p(a) q(a ⊕ w) = E_a[u(a) v(a)] for uniform a, u := 2^m p,
   v := 2^m q(· ⊕ w). As in Lemma C⁺, ℓ ≥ 1 − TV(p, U) − TV(q, U).
3. Both are probability laws on pairs (w, σ). So
   TV = Σ_{w,σ} Null(w, σ)(1 − ℓ)₊ ≤ E_{(w,σ)∼Null}[TV(p^{w,σ}_z, U) + TV(q^{w,σ}_z, U)].
4. The Null law does not depend on z, so average over z inside. Fact S on R gives at most
   √(ln 2 · D_{w,σ}/N) with D_{w,σ} = D + log₂(1/ν(R)); for each w, E_σ log₂(1/ν(R)) ≤ c. Jensen. ∎

The counterexample of Section 3.2 does not apply. There the shift K is fixed, the planted law
carries a normalizer, and the normalizer is what blows up. Here w is produced by the experiment,
the joint law of (w, σ) has no normalizer, and the null world has w uniform. The lemma is false
with a fixed shift.

**Corollary I (inversion on a rectangle).** Let the first N = 2^n rows of m = 3n bits on the two
sides be tables F¹_n, F²_n, and f := F¹_n ⊕ F²_n. Let M be a family of T-bit protocols (input w,
output x̂). Then

  Pr_{(x,y)∼ν, x° uniform}[f(M(f(x°))) = f(x°)] ≤ √(ln 2 · (D + T + 3n + 1)/2^n) + 2^{-2n}.

*Proof.* Extend π_w: Alice sends row x̂ of her side and Bob says whether it equals his row x̂
shifted by w, so c = T + 3n + 1; if |x̂| ≠ n the last 3n + 1 bits are zeros and nothing is read.
The last bit is 1 when M succeeds. Under Null, w is independent of (x, y), so the probability
that some row has XOR equal to w is at most 2^n·2^{-3n}, for every (x, y). The mixture over
z = x° is no easier than the average. Public coins of M are fixed and averaged. ∎

Two reviewers checked the lemma exactly on small instances (rectangles and protocols of
a few bits; worst observed ratio of total variation to bound 0.41 and 0.43). They describe this
as weak support only, and so do we.

## 4. Plant or block for two parties

### 4.1 The basic dichotomy

**Lemma P (plant or block).** Let X, Y be sets of points on the two sides, of positive measure
μ (uniform product measure), and let N be a nondeterministic oracle machine with clock T in the
normal form, run on an input q. Then there are X′ ⊆ X, Y′ ⊆ Y and a bit a such that

- μ(X′) ≥ 2^{-(T+2)} μ(X) and μ(Y′) ≥ 2^{-(T+2)} μ(Y);
- for all x ∈ X′ and y ∈ Y′: N with oracle A₁[x] + A₂[y] accepts q iff a = 1;
- X′ is the intersection of X with a set that depends on finitely many coordinates, and likewise
  Y′.

*Proof.* A *path* is the interleaved string of nondeterministic choices and oracle answers of an
accepting run. Each step contributes at most one bit, so there are at most 2^T paths. A path p
determines its queries. Let X_p be the set of x ∈ X for which A₁[x] gives the answers p
prescribes on its queries to A₁, and Y_p likewise. By (E1), the machine accepts at (x, y) iff
x ∈ X_p and y ∈ Y_p for some p. Put θ := 2^{-(T+2)}.

*Plant.* If some p has μ(X_p) ≥ θμ(X) and μ(Y_p) ≥ θμ(Y), let X′ := X_p, Y′ := Y_p, a := 1.

*Block.* Otherwise every path is light on at least one side. Let X′ be X minus the union of the
X_p with μ(X_p) < θμ(X), and Y′ likewise. Each union has measure at most 2^T·θ·μ = μ/4. For every
p, X_p ∩ X′ = ∅ or Y_p ∩ Y′ = ∅. So no path accepts on X′ × Y′; let a := 0. Finite dependence is
(W). ∎

In the block case X′ × Y′ has relative measure at least 9/16 in X × Y.

Lemma P fixes the answer on a rectangle and costs 2(T + 2) bits of deficiency. It is enough for a
collapse with no secret (Theorem N). It is not enough next to a one-way function: a machine that
on input (w, i) guesses x̂, checks F¹(x̂) ⊕ F²(x̂) = w and accepts iff a fixed cell pair XORs to
bit i of x̂ has accepting paths that are heavy on both sides, so Lemma P plants one, which writes
a preimage of w at known cells. The rule must also be invisible to protocols. A stage that
changes the law of the point in a way some short protocol can see breaks the hybrid of Section 5.

### 4.2 A polynomial budget is not enough

A *state* is a rectangle 𝑅 of positive measure in the space of unrevealed coordinates, cut out by
finitely many coordinates. At level ℓ, with T := 2^ℓ and a column q, let Acc_q be the acceptance
function restricted to 𝑅, a union of at most 2^T path rectangles. A *transition* is a probability
distribution λ on rectangles 𝑅′ ⊆ 𝑅 on which Acc_q is constant; its output law is
Λ := E_λ[U(𝑅′)]. We want:

- **(T1)** Acc_q is constant on 𝑅′;
- **(T3)** a budget: D(𝑅′) ≤ D(𝑅) + β;
- **(T4)** hiding: for every deterministic c-bit protocol π on 𝑅, TV(π under Λ, π under U(𝑅)) ≤ η.

The first form of the lemma we tried to prove had β = 2^{bℓ}, polynomial in the machine's time,
by analogy with the single-party case. It is false.

**The instance (sparse intersection).** Fix t. Take N′ := 2^{2t−1} rows and δ := 2^{-t}, so
N′δ² = 1/2. Row k is *A-marked* if its first t cells on Alice's side are 0, and *B-marked*
likewise for Bob; S_A, S_B are the marked sets. Let f := 1 iff S_A ∩ S_B ≠ ∅. A nondeterministic
machine decides f in time polynomial in t and the row-index length. Assume the 2N′t cells are
unrevealed and uniform.

- **(a) Every 0-rectangle is expensive.** Let 𝒳′ × 𝒴′ ⊆ {f = 0} and U := {k : some x ∈ 𝒳′ has k
  A-marked}. No y ∈ 𝒴′ has a B-marked row in U, and no x ∈ 𝒳′ has an A-marked row outside U. So
  μ(𝒳′) ≤ (1 − δ)^{N′−|U|}, μ(𝒴′) ≤ (1 − δ)^{|U|}, and D(𝒳′ × 𝒴′) ≥ N′·log₂(1/(1 − δ)) ≥ 2^{t−1}.
- **(b) f = 0 is likely and cheaply certified.** μ(f = 0) = (1 − δ²)^{N′} ≥ 1/2. Alice sends S_A
  (at most 2^t names of 2t − 1 bits, with a length field, or "overflow"); Bob answers whether S_B
  meets it. This is c₀ = 2^t(2t − 1) + t + 2 bits, and the event E = {no overflow, no
  intersection} ⊆ {f = 0} has probability at least 1/2 − e^{-2^{t−1}/3}.
- **(c) Therefore** a transition with (T1) and (T4) against c₀-bit protocols, at a state where E
  has probability 1/2 − o(1), outputs a 0-rectangle with probability at least 1/2 − o(1) − η, and
  its expected deficiency increase is at least (1/2 − o(1) − η)·2^{t−1}.

**Proposition L (budget law).** At a state in which such an instance is *free* (the state is a
product of a rectangle on the other coordinates with the full space of the instance), let
ρ := c/(2^{t+1}·2t), with ρ ≤ 1, 1/ρ an integer and ρ·2^t ≥ C·log(1/ρ) for an absolute constant
C. Every transition with (T1), and (T4) with error η < 1/16 against c-bit protocols, has expected
deficiency increase at least 2^{t−1}/4 unless η ≥ ρ/16. Choosing t gives a budget of at least
c/(640·η·t) = Ω(c/(η·log(c/η))), for c ≥ C′·log²(1/η).

*Proof sketch.* Split the rows into 1/ρ blocks. Test i: Alice sends the marked rows of block i
(reject on overflow), Bob says whether S_B meets them. Each test accepts with probability at most
ρ/2 under U(𝑅). Every point of {f = 1} is accepted by some test or overflows somewhere, so (T4)
bounds the probability that the transition outputs a 1-rectangle by 1/2 + (2η + e^{-Ω(ρ2^t)})/ρ.
If η < ρ/16 the transition outputs a 0-rectangle with probability at least 1/4, and (a) applies. ∎

So a plant of this instance is seen with advantage about c/√N′ and a non-plant costs about √N′.
The two regimes meet at √N′ ≈ c/η, which is not a polynomial in 2^ℓ: the budget must exceed the
*distinguisher's* communication divided by the hiding error.

**Theorem R.** Fix k ≥ 2 and b ≥ 0, and consider the process of Section 5.4 with key length ℓ^k.
Suppose the security class contains T(n) = n^d for some d > (b + 2)(b + 3). Then there is no
choice of transitions, one for each column and state, that satisfies (T1), (T3) with budget
2^{bℓ}, and (T4) with errors whose sum over the columns of the levels above log₂(4n + 2) tends
to 0.

*Proof sketch.* Suppose there is one. Take n large, j₀ := ⌊log₂(4n + 2)⌋, ℓ := ⌈(b + 3)j₀⌉ and
t := ⌈(b + 1)ℓ⌉ + 6. There are 2^{ℓ−O(1)} columns of level ℓ that name the sparse-intersection
machine on disjoint blocks of rows of a higher level, whose cells are unrevealed through level ℓ.
The certifying protocol has c₀ ≤ n^{(b+1)(b+3)+1} bits, within the class.
- *Low phase (levels ≤ j₀).* Only the budget is used: by subadditivity and Pinsker's inequality,
  as in Fact S, the average over the instances of the distance of an instance block from uniform
  is at most √(ln 2 · D̄₁/G) = 2^{-j₀+O(1)}, where D̄₁ bounds the deficiency after level j₀ and G
  is the number of instances.
- *High phase (levels between j₀ and ℓ).* A revelation does not change the law. A transition
  changes the probability of the certifying event by at most its η, by (T4). A plant changes it
  by the bound of Lemma HP(2). The sums tend to 0.
- So for some instance the certifying event has probability 1/2 − o(1) at the state before its
  column. By (c) the column's transition costs at least (1/2 − o(1))·2^{t−1} in expected
  deficiency, more than twice what the budget allows through level ℓ. ∎

Theorem R uses Lemma HP(2), HP(4) and Fact S, so it is conditional on them. It refutes the weakest
reading of the polynomial-budget lemma (that some choice of transitions works). It does not
exhibit one bad state independent of the earlier transitions, and cannot: an earlier stage may
legally plant an intersection in an instance in advance. If (T4) is asked only for the protocols
induced by machines of the security class, the same proof goes through with a machine that reads
every cell of the block, for d > 2(b + 1)(b + 3) + 1. If (T4) is weakened further, to the single
success bit of an inverter, Theorem R is not shown; the construction does not need that case
refuted.

### 4.3 The lemma that is true

**Lemma M (one test at a time).** Let 𝑅 be a rectangle in a finite product space, f a union of at
most 2^T rectangles, 𝒟 a distribution on tests (π, S), where π is a deterministic c-bit protocol
(c ≥ 1) and S a set of transcripts, and η ∈ (0, 1]. Put φ(w) := Pr_𝒟[π(w) ∈ S] and
a := E_{U(𝑅)} φ. Then there is a rectangle 𝑅′ ⊆ 𝑅 on which f is constant, with

- E_{U(𝑅′)} φ ≤ a + η, and
- D(𝑅′) ≤ D(𝑅) + β₀, β₀ := m·c + 2T + 4 + log₂(20/η), m := ⌈8η^{-2}·ln(2/ζ)⌉,
  ζ := η²·2^{-2T−4}/80. So β₀ = O(c·(T + log(1/η))/η²).

If 𝑅, the path rectangles of f and the protocols in the support of 𝒟 depend only on a coordinate
set V, then 𝑅′ = 𝑅 ∩ C with C cut out by coordinates in V.

*Proof.* Write ν := U(𝑅).
1. *Estimate φ by a deterministic protocol.* Draw m tests (π_i, S_i) independently from 𝒟 and
   put φ̂(w) := (1/m)·#{i : π_i(w) ∈ S_i}. By Hoeffding's inequality, for each w,
   Pr[|φ̂(w) − φ(w)| > η/4] ≤ 2e^{-mη²/8} ≤ ζ. Average over w ∼ ν and fix a sample with
   ν(Bad) ≤ ζ, Bad := {|φ̂ − φ| > η/4}. The joint protocol (π₁, …, π_m) has mc bits, and φ̂ is
   constant on its cells.
2. *A good cell.* Low := {φ ≤ a + η/4} has ν(Low) ≥ (η/4)/(a + η/4) ≥ η/5 by Markov's
   inequality. A cell is *low* if φ̂ ≤ a + η/2 on it; the low cells contain Low ∖ Bad, so their
   mass is at least η/5 − ζ. Cells of mass below 2^{-mc}·η/20 have total mass below η/20. Cells Q
   with ν(Bad ∩ Q) > (20ζ/η)·ν(Q) have total mass below η/20. So some low cell Q has
   ν(Q) ≥ 2^{-mc}·η/20 and U(Q)(Bad) ≤ 20ζ/η.
3. *Lemma P inside Q*, with θ = 2^{-(T+2)}. Either some path is θ-heavy on both sides of Q, and
   𝑅′ := Q ∩ (X_p × Y_p) is a 1-rectangle of relative measure at least θ²; or removing the light
   sets leaves a 0-rectangle 𝑅′ of relative measure at least 9/16. In both cases
   U(𝑅′)(Bad) ≤ U(Q)(Bad)/θ² ≤ 20ζ·2^{2T+4}/η = η/4.
4. On 𝑅′ ∖ Bad, φ ≤ φ̂ + η/4 ≤ a + 3η/4. So E_{U(𝑅′)} φ ≤ a + 3η/4 + η/4. The deficiency is
   D(𝑅) + mc + log₂(20/η) + 2(T + 2). ∎

The point of step 1: the estimator's error set has measure 2^{-2T} times a small factor, so it
stays small inside any subrectangle that Lemma P can return. No union bound over rectangles is
needed, where a direct approach would need one over doubly exponentially many.

**Theorem TPB′.** Let 𝑅 be any state at level ℓ, T = 2^ℓ, and V a finite set of unrevealed
coordinates (a pair of sets, one for each side) that contains every coordinate 𝑅 or Acc_q depends
on. Let c ≥ 1 and η ∈ (0, 1]. There is a transition λ with:

- **(T1)** Acc_q is constant on every 𝑅′ in its support;
- **(T2′)** 𝑅′ = 𝑅 ∩ C with C cut out by coordinates in V, and λ is a function of the state only;
- **(T3′)** D(𝑅′) ≤ D(𝑅) + β₀ for every 𝑅′ in the support, with β₀ as in Lemma M;
- **(T4)** TV(π under Λ, π under U(𝑅)) ≤ η for every deterministic c-bit protocol π on 𝑅 that
  depends on finitely many coordinates.

*Proof.* Work in the finite space of the V-coordinates. Consider the zero-sum game whose rows are
the rectangles 𝑅′ ⊆ 𝑅 on which Acc_q is constant, cut out by V-coordinates, with
D(𝑅′) ≤ D(𝑅) + β₀; whose columns are the tests (π, S) on the V-part; and whose payoff is
G(𝑅′, (π, S)) := U(𝑅′)(π ∈ S) − U(𝑅)(π ∈ S). Both sets are finite. By von Neumann's minimax
theorem, min_λ max_{(π,S)} E_λ G = max_𝒟 min_{𝑅′} E_𝒟 G. For a mixed column 𝒟,
E_𝒟 G(𝑅′, ·) = E_{U(𝑅′)} φ − E_{U(𝑅)} φ, and Lemma M gives a row with value at most η. So the
value of the game is at most η: some λ has Λ(π ∈ S) − U(𝑅)(π ∈ S) ≤ η for all tests, and total
variation is the maximum over S. A protocol that reads coordinates outside V: under U(𝑅) and
under Λ those coordinates are uniform, independent of the V-part and split between the parties;
fix them, apply the above to what remains, and average. ∎

**Remarks.**
- λ is chosen canonically, as the lexicographically least vertex of the polytope of optimal
  strategies of the finite game, in a fixed order of the rows. So λ is a function of the state
  and the process below is well defined. The rule is not explicit; no step of the construction
  computes it. Like the revelation of a transcript, it is a random rectangle and looks at no
  point.
- Each 𝑅′ in the support is a tiny rectangle and U(𝑅′) alone is far from U(𝑅). Only the mixture
  is close, and only for c-bit protocols. That is all the hybrid uses.
- Between the lower bound of Proposition L and the upper bound of Lemma M there is a gap (η
  against η², and the factor T). It is not closed and not needed.
- For single-party oracles the corresponding lemma is linear-programming duality over
  certificates (Section 6.2). Theorem TPB′ is the same duality taken over tests, which is why the
  doubly exponential count of rectangles never enters.

## 5. Constructions at models of ACT∗

In every construction of this section, A_i is the Fortnow encoding of L_i and A := A₁ + A₂. By
(E4), **A is consistent with ACT∗ for every outcome**; no property of L₁, L₂ is used for this.

### 5.1 A one-way function (Theorem I₀)

**Theorem I₀.** For each n ≥ 1 let F¹_n, F²_n: {0,1}^n → {0,1}^{3n} be uniform and independent, and
let L_i encode the table of Fⁱ: under a fixed injective encoding the pair (x, j), |x| = n,
1 ≤ j ≤ 3n, is a string of length 4n + 2, in L_i iff bit j of Fⁱ_n(x) is 1. Then with probability
1 the function f := F¹ ⊕ F² ∈ FP^A is one-way almost everywhere against time 2^{n/4} with success
below 2^{-n/4}. No hypothesis is used.

*Proof.* f ∈ FP^A by (S), with 6n queries. Fix a clocked probabilistic M with time
T := T(n) ≤ 2^{n/4}, x° uniform and w := f(x°). Condition on the tables at lengths other than n
and on the coins of M. Put X := F¹_n and Y′(x) := F²_n(x) ⊕ w. Then Y′(x°) = X(x°). Given
(X, x°), the map F²_n ↦ (w, Y′ off x°) is a bijection; so w is uniform and independent of
(X, Y′, x°), and (X, Y′) has the law "uniform, conditioned on row x° being equal", with x°
uniform. That is the mixture over z of the laws P_z of Lemma C⁺ with N = 2^n rows, m = 3n and
K = 0, and w is one more public coin. Alice holds X and so knows every bit of A₁; Bob holds Y′
and w and so knows every bit of A₂. They simulate M on w (at most T bits), Alice sends X(x̂) for
the output x̂, and Bob says whether it equals Y′(x̂) (0 if |x̂| ≠ n). Under the planted law the
last bit is 1 exactly when M inverts. With all rows independent it is 1 with probability at most
2^n·2^{-3n}. By Lemma C⁺,

  E[succ_n(M, A)] ≤ √(ln 2 · (T + 3n + 1)/2^n) + 2^{-2n} ≤ c₀·2^{-3n/8}.

By Markov's inequality Pr[succ_n ≥ 2^{-n/4}] ≤ c₀·2^{-n/8}, summable in n. Borel–Cantelli and a
union over the countably many clocked machines finish the proof. ∎

**Remarks.**
- The only fact about the oracle used is (E1). The algebraic content of the encoding is available
  to the adversary and is charged one bit per query.
- Sharing the *values* of f is what makes this work. If the domain were split between the
  components, the component holding x° would determine f(x°).
- Whether the Fortnow encoding of a *single* random function is one-way against BPP is open; we
  know neither an attack nor a proof (Section 9).
- Security against non-uniform adversaries is not claimed. The union over countably many machines
  does not give it.
- The implication of [GMW] in the form of [IKK], Thm 3.3 has a true hypothesis at A. So that
  theorem is non-vacuous in the ACT frame unconditionally.

### 5.2 A one-way function with NP ⊆ P/poly (Theorem I)

**Theorem I.** There is a distribution on pairs (L₁, L₂) such that:

1. with probability 1, a length-tripling f ∈ FP^A is one-way almost everywhere against time
   2^{n/4} with success below 2^{-n/4};
2. for every outcome, NP^A ⊆ AP^A ⊆ P^A/poly, by circuits that make two oracle queries;
3. for every outcome, every g ∈ FP^A is inverted on its whole image by P^A/poly circuits.

*Construction.* Besides F¹, F² as in Theorem I₀ there is, for each L ≥ 1, a *lock*: independent
uniform key_L ∈ {0,1}^L and tables T¹_L, U_L: {0,1}^L × {0,1}^L → {0,1}. With the solver a_L
below, T²_L(k, q) := U_L(k, q) for k ≠ key_L and T²_L(key_L, q) := T¹_L(key_L, q) ⊕ a_L(q). So
T¹_L ⊕ T²_L holds a_L in the key row and is uniform in every other row; the lock is *masked*, in
that nothing marks the key row as valid. L_i contains the bits of Fⁱ at even lengths 4n + 2 and
the string 1·k·q of odd length 2L + 1 iff Tⁱ_L(k, q) = 1. For q = ⟨M, u, 1^t⟩ ∈ {0,1}^L with
t < L, a_L(q) is the acceptance value of the alternating oracle machine M on u with oracle A,
every path cut off after t steps.

*Well-foundedness.* A run of t < L steps queries A at lengths ≤ t, which by (W) depend on L₁, L₂
at lengths below L. The table of level L sits at length 2L + 1 > L. So the definition is a
recursion on length.

*Collapse.* For a language decided by an alternating machine M in time n^c, encode
q_u := ⟨M, u, 1^{n^c}⟩ with length ℓ(n) > n^c. The circuit has key_ℓ hard-wired, queries A₁ and
A₂ at ⟨0, 1·key_ℓ·q_u⟩ and outputs the XOR, which is a_ℓ(q_u) by (S). Item 3 follows by prefix
search. The collapse stops at alternating polynomial time because the solver's clock must stay
below the key length; AP^A ⊆ NP^A and NP^A = coNP^A are not claimed.

*One-wayness.* Fix M, n and T ≤ 2^{n/4}. A T-step run reads L₁, L₂ only at lengths below T. Call
level L *fresh* if T²_L is replaced by U_L in every row, and let W_j be the world in which every
level L ≥ j is fresh. The real world and W_{L_top}, L_top := max(⌈T/2⌉, n + 1), give M the same
view. Pass from W_{L*+1} to W_{L*} for L* from L_top − 1 down to n + 1. In both worlds every
level above L* is fresh and does not depend on level L*; levels below L*, the function tables
and the row a := a_{L*} depend only on lengths below L*; so, given everything except
(T¹_{L*}, U_{L*}, key_{L*}), the run is a deterministic protocol of at most T bits on the two
tables of level L*, which have N = 2^{L*} rows, and the two worlds are the planted law with the
fixed shift a and the null law. By Lemma C⁺ a step costs at most √(ln 2 · T/2^{L*}), and the sum
over L* > n is O(√(T/2^n)). In W_{n+1} the levels L ≤ n are real but depend only on lengths
below 4n + 2, and the levels above are fresh; so everything else is independent of
(F¹_n, F²_n, x°) and the proof of Theorem I₀ applies. The total is O(2^{-3n/8}); Markov and
Borel–Cantelli as before. The hybrid runs from the top because in the real world the solver of a
higher level reads the tables of lower levels. ∎

An adversary with time 2^{n/4} may recover the keys of the low levels by brute force. That is
harmless: a key of level L helps only with computations of fewer than L steps.

*Why masked, not only shared.* If the off-key rows of the combined lock were 0, the two shares
would agree in every row but one, and hashing with binary search finds the differing row with
poly(L) bits. With uniform off-key rows the planted row is one equal-up-to-shift row among
independent ones.

**The restricted-query twin.** Replace the solver by: a_L(q) = 1 iff q = ⟨M, u, 1^s⟩ with
s < L = |q| and the nondeterministic machine M^A accepts u within 2^s steps, every query longer
than s being answered 0. The proof above uses the solver only through well-foundedness, which
(W) still gives. So item 2 becomes NEXP^{A[poly]} ⊆ P^A/poly, with item 1 unchanged. This is the
one-way-function twin of [IKK], Thm 4.10, in their own restricted sense. It says nothing about
(X) with unrestricted queries: the key is longer than every query.

### 5.3 NEXP ⊆ P/poly with unrestricted queries (Theorem N)

**Theorem N.** There are languages L₁, L₂ such that:

1. NTIME^A(2^n) ⊆ SIZE^A(O(n)), by circuits with two oracle gates; hence NEXP^A ⊆ P^A/poly. The
   oracle queries of the NTIME machines are unrestricted in length.
2. NEXP^A = BPP^A.

The bound O(n) assumes a pairing of linear length, computable in linear size; for an arbitrary
pairing the size is polynomial. Relative to this A there is no one-way function, P ≠ NP and
NEXP = coNEXP.

*Why polynomial queries were needed in [IKK].* Their Thm 4.10 encodes Wilson's oracle L and uses
A ∈ PSPACE^L to answer a query of length s in space polynomial in s; for s exponential that
costs exponential space. The difficulty is structural: Wilson's argument writes its answer on
untouched strings, and a long query to an encoding touches everything below. Moreover, in a
single encoding a machine can count with short queries how many entries of its own answer column
are 1, and refuse to accept unless the count is small; so "write the answer wherever possible"
fails. Any such oracle must have P^O ≠ PSPACE^O (otherwise EXPSPACE^O = EXP^O by padding, and
EXPSPACE^O ⊄ P^O/poly by counting; this is the argument of [IKK], Thm 4.1(2)), so the encoding
of a PSPACE-complete language cannot work.

**Lemma (two dense sets are close).** If U, V ⊆ {0,1}^M have uniform measure at least α > 0,
there are u ∈ U and v ∈ V at Hamming distance less than √(2M ln(1/α)) + 1.

*Proof.* The distance d(w) from w to U is 1-Lipschitz, so by McDiarmid's inequality
Pr[d ≤ E d − t] ≤ e^{-2t²/M} and Pr[d ≥ E d + t] ≤ e^{-2t²/M}. From α ≤ Pr[d = 0] one gets
E d ≤ t₀ := √(M ln(1/α)/2). If every point of V had d ≥ 2t₀ + 1, the measure of V would be at
most e^{-2(t₀+1)²/M} < α. ∎

*Set-up.* Let m(ℓ) := 6ℓ + 8. The languages contain only strings 1·z·q with |z| = m(|q|) and
|q| ≥ 3. Call (z, q) a *cell*, z a *row*, q a *column*, |q| the *level*. A *cylinder* is the set
of points with prescribed values on finitely many columns; measures are relative to it.

**Corollary (coding step; cf. [CHR], Lemma 1.9).** Let X and Y each have relative measure at
least 2^{-D} in a cylinder, the two cylinders being over the same fixed columns. Let Col be a
column of M cells free in both, and a a bit. Then there are b_X, b_Y ∈ {0,1}^{Col} such that
X ∩ {x|Col = b_X} and Y ∩ {y|Col = b_Y} have relative measure at least 2^{-(D+1)} in the smaller
cylinders, and b_X(z) ⊕ b_Y(z) = a for all but fewer than √(2 ln 2 · M (D+1)) + 1 rows z.

*Proof.* The set G_X of b whose fiber in X has relative measure at least μ(X)/2 has measure at
least 2^{-(D+1)}, and likewise G_Y. Apply the lemma to G_X and to G_Y ⊕ a^M. ∎

*Proof of Theorem N.* Let K^A be the set of q = ⟨M, u⟩ such that the nondeterministic machine M
(in the normal form) with oracle A accepts u within 2^{|q|} of its own steps. Every language in
NTIME^A(c·2^n) reduces to K^A at length n + O(1). The state is a pair of sets X, Y, each inside a
cylinder that fixes every column processed so far, each of relative measure at least 2^{-D}.
Process the levels ℓ = 3, 4, … and within a level the columns q in order. At stage q, with
T = 2^ℓ:

1. apply Lemma P to the machine and input named by q, getting X′, Y′ and a bit a_q; D grows by at
   most T + 2. If q names no machine in the normal form, a_q := 0 and nothing changes;
2. apply the coding step to column q with a = a_q and fix both columns; D grows by 1. A row z
   with b_X(z) ⊕ b_Y(z) ≠ a_q is *spoiled at q*.

The successive sets are nested, non-empty, and each is cut out of its predecessor by a condition
on finitely many coordinates; so they are closed in a compact space and their intersection
contains a point (x*, y*) =: (L₁, L₂). The pair lies in X′ × Y′ of every stage, so K^A(q) = a_q,
and L₁(z, q) ⊕ L₂(z, q) = a_q for every row z not spoiled at q. Before step 2 of a stage of
level ℓ, D + 1 ≤ 4^{ℓ+1}; with M = 2^{m(ℓ)}, fewer than 2^{m/2+ℓ+2} rows are spoiled at q, and
over the 2^ℓ columns of the level fewer than 2^{5ℓ+6}, a fraction below 2^{-ℓ-2} of the rows.

*Item 1.* Fix for each level a row z_ℓ spoiled at no column of the level. The circuit holds z_ℓ,
queries A₁ and A₂ at ⟨0, 1·z_ℓ·q_u⟩ and outputs the XOR. *Item 2.* The probabilistic machine
draws the row uniformly and errs with probability below 2^{-ℓ-2}; so NEXP^A ⊆ BPP^A by padding.
Since NP^A ⊆ BPP^A, bit-by-bit search inverts every polynomial-time function. If P^A = NP^A then
BPP^A ⊆ P^A and EXP^A = P^A, against the time hierarchy theorem. ∎

**Remarks.**
- There is no hidden key: almost every row is a correct code. The collapse needs consistency,
  not secrecy. A machine that reads a row of its own column and outputs the complement of the
  coded bit simply spoils that row.
- The construction uses no recursion on length. A computation at level ℓ may depend on columns
  of every level below 2^ℓ, including its own; the rectangle records what it has learned.
- With one share instead of two, step 2 would need a point of G_X close to the single point a^M,
  and the column-counting machine keeps G_X far from it.
- [AW] write that they "do not know how to use communication complexity to construct A, Ã such
  that NEXP^Ã ⊂ P^A/poly". Theorem N with Section 6.1 gives such a pair by a direct argument on
  the rectangles of a two-party protocol. It does not go through the transfer of [AW] from a
  known communication lower bound, and whether it is what [AW] had in mind is our reading.

### 5.4 The process with a hidden key

Theorem N's code is readable on almost every row, so nothing is hidden and no function is
one-way. To keep a one-way function, the code must sit on one hidden row. Three changes do this.

1. *Keep a distribution, not a point.* The state is a rectangle 𝑅 with the invariant "given the
   history, the point is uniform on 𝑅".
2. *Write the code on one hidden row by a one-sided plant* (Section 3.2), after the level's
   answers are fixed.
3. *A hybrid from the top down over levels*, with Lemma HP for the plants and Theorem TPB′ for
   the nondeterministic stages.

**Coordinates.** Fix an integer k ≥ 2 and r(ℓ) := ℓ^k. For i = 1, 2 the coordinates of L_i are:

- *F-cells*: strings 0·x·j·pad of length 4n + 2 holding bit j of Fⁱ_n(x) ∈ {0,1}^{3n};
- *T-cells*: strings 1·z·q with |z| = r(|q|). q is a *column*, |q| = ℓ its *level*, z a *row*.
  Level ℓ has N_ℓ = 2^{r(ℓ)} rows of 2^ℓ cells.

Every other string is out of L_i. f(x) := F¹_n(x) ⊕ F²_n(x), in FP^A by (S).

**The answer K(q).** For q = ⟨M, u⟩, M a machine in the normal form: K(q) at a point is 1 iff M
with the oracle of that point accepts u within 2^{|q|} of its own steps. (The definition is by
M's own run, not a universal machine's: a universal machine cannot simulate 2^ℓ steps in 2^ℓ
steps.) If q is not of this form, K(q) := 0 and the stage does nothing. By (W) the run depends
only on coordinates of length below 2^{|q|}.

**The process.** The state is a history h and a rectangle 𝑅(h) of positive measure, cut out by
finitely many coordinates. Start with the full space. For ℓ = 1, 2, …:

- **Stage(q)**, for each q ∈ {0,1}^ℓ in order.
  - *Deterministic version (Theorem E).* M's run is a deterministic protocol π_q of at most 2^ℓ
    bits. Draw a transcript σ with its probability under U(𝑅), restrict 𝑅 to its rectangle, and
    let K(q) be the output σ determines. This is a pure revelation.
  - *Nondeterministic version (Theorems T and U).* Apply the transition of Theorem TPB′ with
    c_ℓ := ⌈2^{τℓ^k}⌉ + 9·2^ℓ + 1, η_ℓ := 2^{-σℓ^k − 2ℓ}, and V the unrevealed coordinates of
    length below 2^ℓ together with any others 𝑅 depends on. Let K(q) be the constant value of
    Acc_q on the new rectangle.
- **Plant(ℓ).** Let K := (K(q))_{|q|=ℓ}. Draw z_ℓ uniformly from the N_ℓ rows with fresh coins,
  and apply the one-sided plant to row z_ℓ of level ℓ with slack ℓ. Record (z_ℓ, a,
  success/failure) and replace 𝑅 by the rectangle of Lemma HP(1).
- **Reveal(ℓ).** Reveal every coordinate of string length at most ℓ, on both sides, with values
  drawn from their law under U(𝑅).

**Invariant.** After every step, given the history, the law that the remaining steps would give
the point if no further law-changing step were made is U(𝑅). Revelations of a U(𝑅)-distributed
point keep it; plants keep it by Lemma HP(1); a transition replaces U(𝑅) by the mixture Λ, of
which U(𝑅′) is the conditional law given the outcome.

**The final oracle.** Every coordinate is revealed at some Reveal step, so the process defines a
point (L₁, L₂). Each 𝑅(h_t) is cut out by finitely many coordinates and later rectangles lie
inside it, so the final point lies in every state rectangle.

**Rows are unrevealed before their plant.** Reveal(ℓ′) for ℓ′ < ℓ reaches lengths below
1 + r(ℓ) + ℓ; earlier plants act on rows of other levels; transitions restrict and reveal
nothing.

**Deficiency.** Measured in the space of unrevealed coordinates, in expectation: a deterministic
stage adds at most 2^{|q|}, a Reveal step adds nothing, a plant adds at most its slack (Lemma
HP(4)), and a transition adds at most β_ℓ ≤ 2^{(τ+2σ)ℓ^k + 6ℓ + O(1)} for every outcome. So before
Plant(ℓ),

- deterministic version: E[D] ≤ 4^{ℓ+1};
- nondeterministic version: E[D] ≤ D̄_ℓ := 2^{(τ+2σ)ℓ^k + 7ℓ + O(1)}, the O(1) depending on
  (k, τ, σ). Since τ + 2σ < 1, D̄_ℓ ≪ N_ℓ.

"F first". In the first written version of the nondeterministic process (Theorem T), every F-cell
of length below 2^ℓ was revealed at the start of level ℓ. The proof of Theorem T does not need
this rule, and Theorem U requires that it be deleted: F-cells are revealed only by the Reveal
steps, that is F_n at step Reveal(4n + 2). The leak machine of Section 4.1 is excluded by (T4),
not by revealing F early: a transition that wrote a preimage would be seen by the inverter's own
protocol.

### 5.5 The collapse

**Lemma (collapse).** In both versions, with probability 1:

- the answers are correct: at the final oracle, K(q) is the acceptance value of the machine
  named by q;
- for all but finitely many levels ℓ, L₁(1·z_ℓ·q) ⊕ L₂(1·z_ℓ·q) = K(q) for every q of level ℓ.

*Proof.* The final point lies in the rectangle fixed at Stage(q). In the deterministic version
the protocol has the same transcript on the whole rectangle. In the nondeterministic version
Acc_q is constant on it by (T1). (The point is not kept by the process; it may be resampled by
every later plant. Only the rectangle is kept, and the answer is constant on it.) At a
successful level, row z_ℓ is frozen with XOR equal to K. By Lemma HP(3) and the deficiency
bounds, Pr[failure at ℓ] ≤ 2^{-ℓ} + √(ln 2 · D̄/N_ℓ), which is summable for k ≥ 2;
Borel–Cantelli. ∎

*Circuits.* Let a language be decided by M in time a·2^{n^c}. Let M′ strip padding and run M, and
q_u := ⟨M′, u·10^t⟩ with t chosen so that |q_u| = n^c + b for a constant b large enough that M′
halts within 2^{|q_u|} of its own steps. Then K(q_u) is the answer. The circuit hard-wires z_ℓ
for ℓ = n^c + b, that is r(n^c + b) bits, queries A₁ and A₂ at ⟨0, 1·z_ℓ·q_u⟩ and outputs the
XOR. The finitely many failed levels are hard-wired. So, with probability 1,

- deterministic version: EXP^A ⊆ P^A/poly;
- nondeterministic version: NEXP^A ⊆ P^A/poly;

in both cases with oracle queries of the exponential-time machines unrestricted in length, and
with two-query circuits. Consequently NP^A ⊆ P^A/poly and every g ∈ FP^A is inverted by P^A/poly
circuits.

### 5.6 One-wayness: the hybrid

Fix a clocked probabilistic machine M with time T = T(n), and n large.

**The inverter's protocol π⁺.** x° ∈ {0,1}^n and M's coins are public. Alice sends F¹_n(x°), Bob
sends w := F¹_n(x°) ⊕ F²_n(x°). They run M on w, each query answered by its owner. Alice sends
F¹_n(x̂) for M's output x̂ and Bob says whether it equals F²_n(x̂) ⊕ w; if |x̂| ≠ n the last bit is
0 and nothing is read. This is a deterministic protocol of c := T + 9n + 1 bits whose last bit
is "M inverted f". It reads only coordinates of length at most J := max(T, 4n + 2).

**Hybrids.** List the law-changing steps (plants, and in the nondeterministic version
transitions) in process order. Let Λ_i be the law the point would have if every law-changing
step after step i were omitted; it is defined from the state after step i alone, so no closure
of the set of reachable states under hybrids is needed, and Theorem TPB′ holds at every state.

1. *Top.* The real process and the hybrid that stops after level J agree on coordinates of
   length at most J, which are revealed by Reveal(J).
2. *A plant at level j.* Given the state before it, the two laws are U(𝑅) and the planted law
   with z uniform. Restricted to 𝑅, π⁺ is a deterministic c-bit protocol; project onto the
   finitely many unrevealed coordinates involved. By Lemma HP(2), averaged over the history with
   Jensen's inequality, the step costs at most 3√((E[D] + c)/N_j). The shift K depends on the
   history; that is allowed, since Lemma HP(2) holds for every K and the history is fixed before
   the plant.
3. *A transition at level ℓ.* If c ≤ c_ℓ, the step costs at most η_ℓ by (T4). The 2^ℓ columns of
   a level cost at most 2^{-σℓ^k − ℓ}.
4. *Revelations* cost 0.
5. *Bottom.* The hybrid stops at a level m₀, chosen in the analysis. What remains is to bound the
   probability that M inverts f(x°) when the point has law U(𝑅(h)) for the state after level
   m₀ and no later law-changing step is made. Steps 2–3 fix the public x° and average; the
   bottom has x° hidden; both bound the same number, the average over x° and the coins of the
   success probability under Λ_i.

**The old bottom: m₀ = j₀ := ⌊log₂(4n + 2)⌋.** After level j₀ the state is cut out by
coordinates of length below 2^{j₀} ≤ 4n + 2 and by T-cells; F-cells begin with 0 and T-cells
with 1. So F¹_n, F²_n are uniform and independent of everything else, and the proof of Theorem
I₀ gives the bottom bound √(ln 2 · (T + 3n + 1)/2^n) + 2^{-2n}. Every level above log₂ n must
then hide its key from the inverter, and level log₂ n + O(1) has only 2^{(log n)^k} rows. This
gives:

**Theorem E (first form).** In the deterministic version, with probability 1, f is one-way almost
everywhere against time 2^{(log₂ n)^k/4} with success at most 2^{-(log₂ n)^k/6}.

**Theorem T.** In the nondeterministic version with "F first", for τ, σ > 0 with τ + 4σ < 1: with
probability 1, f is one-way almost everywhere against time 2^{τ(log₂ n)^k} with success at most
2^{-σ(log₂ n)^k/2}. One oracle per k (and per τ, σ); the security is that one fixed
quasi-polynomial. The plant step costs 2^{-(1−τ−2σ)j^k/2 + 4j + O(1)}, which is at most
2^{-σj^k − j} for large j exactly because τ + 4σ < 1.

The cap is a limit of that proof, not an attack on f. A column of level ℓ has ℓ input bits, so
for ℓ < 3n it cannot take an image w ∈ {0,1}^{3n} as input. The inverter may read the key of
level log₂ n; it gains nothing. The proof must stop asking for that key to be hidden.

**The moved bottom: m₀ of order n^{1/k}.** At the state after level m₀, no F-cell of length
4n + 2 has been revealed: Reveal(ℓ), ℓ ≤ m₀, reaches lengths at most m₀ < 4n + 2; plants reveal
T-cells; transitions and transcript revelations restrict and reveal no F-cell. So all 2^n rows
of F¹_n and of F²_n are coordinates of the state space. They may be *constrained*, because
transcripts and transitions of levels above log₂ n can depend on them; that is counted in the
deficiency D(𝑅(h)). The rectangle 𝑅(h) is fixed by the history before x° is drawn, the process
is independent of x°, and M sees only w. M's run on input w is a T-bit protocol on 𝑅(h). By
Corollary I,

  bottom ≤ E_h √(ln 2 · (D(𝑅(h)) + T + 3n + 1)/2^n) + 2^{-2n},

and Jensen's inequality over h replaces D(𝑅(h)) by its mean. M does not know h; that only
weakens M.

**Theorem E′ (the EXP level, at the oracle of Theorem E, process unchanged).** For every τ < 1
and every clocked probabilistic A-machine M of time T(n) ≤ 2^{τn},

  E[succ_n] ≤ 2^{-(1−τ)n/2 + o(n)},

the expectation over the oracle, x° and M's coins; and with probability 1 over the oracle,
succ_n ≤ 2^{-(1−τ)n/4} at all large n, for every such M. At τ = 1/2: time 2^{n/2}, success at
most 2^{-n/8} almost everywhere.

*Proof.* Take m₀ := ⌈n^{1/k}⌉. Revelations cost 0 for every T. For a plant at j > m₀,
j^k ≥ n + k·n^{(k−1)/k}, and 3√((4^{j+1} + c)/2^{j^k}) sums to at most 2^{-(1−τ)n/2} for large n.
At the bottom, E[D] ≤ 4^{m₀+1} = 2^{o(n)}, so the bottom is at most
√(ln 2 · (2^{o(n)} + 2^{τn} + 3n + 1)/2^n) + 2^{-2n}. Markov, Borel–Cantelli, countable union. ∎

**Theorem U.** Fix an integer k ≥ 2 and τ, σ > 0 with τ + 4σ < 1 (for definiteness τ = 1/4,
σ = 1/6). In the nondeterministic version of the process **without "F first"**:

- **(i)** for every outcome, A is consistent with ACT∗;
- **(ii)** with probability 1, NEXP^A ⊆ P^A/poly, queries unrestricted in length; circuits for
  NTIME^A(2^{n^c}) hard-wire (n^c + O(1))^k bits and make two queries;
- **(iii)** with probability 1, f is one-way almost everywhere against time 2^{τn} with success
  at most 2^{-σn/2}. With the stated values: **time 2^{n/4}, success at most 2^{-n/12}** (in the
  length |w| = 3n of the inverter's input: 2^{|w|/12} and 2^{-|w|/36}).

So f is secure against every quasi-polynomial and subexponentially secure at one oracle; k = 2
suffices; k is not tied to the security.

*Proof.* (i) is (E4). (ii) is Section 5.5; none of its steps mentions F-cells, and Theorem TPB′
holds at every state for any V containing what the state and Acc_q depend on. For (iii), fix M
with T ≤ 2^{τn} and n large (depending on k, τ, σ), and m₀ := ⌊n^{1/k}⌋.
- *Transitions at levels ℓ > m₀.* ℓ^k > n and, for large n, 2^ℓ ≥ n. Hence
  c = T + 9n + 1 ≤ c_ℓ and (T4) applies. Σ_{ℓ > m₀} 2^ℓ·η_ℓ = Σ_{ℓ > m₀} 2^{-σℓ^k − ℓ} ≤ 2^{-σn}.
- *Plants at levels j > m₀.* By Lemma HP(2) each costs at most
  3√((D̄_j + c)/N_j) ≤ 2^{-(1−τ−2σ)j^k/2 + 4j + O(1)} ≤ 2^{-σj^k − j} for large j, since τ + 4σ < 1
  and c ≤ 2^{τj^k + 1}. The sum over j > m₀ is at most 2^{-σn}.
- *Bottom.* E[D] ≤ D̄_{m₀} + m₀ ≤ 2^{(τ+2σ)n + 7n^{1/k} + O(1)}, since m₀^k ≤ n. By Corollary I and
  Jensen's inequality, the bottom is at most 2^{-(1−τ−2σ)n/2 + 4n^{1/k} + O(1)} ≤ 2^{-σn} for
  large n.
- *Total.* E[succ_n] ≤ 3·2^{-σn}. By Markov's inequality Pr[succ_n ≥ 2^{-σn/2}] ≤ 3·2^{-σn/2},
  which is summable. Borel–Cantelli over n and a union over the countably many clocked
  machines. ∎

**Scope of Theorem U.**
- It is conditional on Lemma HP, Fact S, Lemma P, Lemma M, Theorem TPB′, Lemma C⁺⁺ and the
  encoding facts of Section 2. All are proved above or cited to [IKK]; all have automated review
  only.
- Item (iii) is **not shown** for the process of Theorem T as first written, with "F first". With
  that rule F_n is part of the history at the low levels, which are then joint advice about a
  revealed function; an inversion bound for protocols with advice that depends on both inputs is
  not proved here. (A union bound over advice strings fails, since the success probability is
  not below 2^{-S} for S advice bits.) The moved bottom bypasses that bound; it does not prove
  it.
- The time exponent τ is capped by τ + 4σ < 1. The cap comes from the budget of Theorem TPB′
  (the deficiency is about c_ℓ/η_ℓ²). At the EXP level, where no transition is needed, every
  τ < 1 is reached.
- The square root in Corollary I halves the exponent at the bottom. In the affine frame the
  analogous step counts dimensions and loses nothing there (Section 6.3).
- The collapse in (ii) holds with probability 1, not for every outcome: finitely many levels may
  fail.
- *Not determined at these oracles:* whether NEXP^A ⊆ P^A/poly at the oracle of Theorem E;
  whether NEXP^A = MA^A and whether EXP^A = PSPACE^A at the oracles of Theorems T and U.
- *Variants not verified.* Key length ℓ^{log ℓ}, which should give quasi-polynomial-size circuits
  (not P/poly). Linear key length r(ℓ) = Cℓ, which would give circuits hard-wiring O(n^c) bits;
  for this variant the margin against the forced statement MA_EXP ⊄ P/poly is a matter of
  constants and has not been checked. Theorem U, with k ≥ 2, does not depend on either.

**Attacks tried, none successful.** Reading all low keys (they are fixed by the history, and
Corollary I holds for each history; the proved bound for time 2^{n/4} is 2^{-5n/24 + o(n)}); a
level above m₀ whose rectangles pin all of F_n ((T4) bounds what the mixture shows to π⁺, which
is all the hybrid uses); the leak machine (it needs w as input, so its level is at least 3n,
inside the hybrid); enumeration of the 2^{ℓ^k} rows of a level by a machine of that level
(2^ℓ steps); a lower nondeterministic machine guessing a higher key; self-reference.

## 6. Other frames

### 6.1 Pairs in the sense of [AW]

**Corollary Z.** Let A = A₁ + A₂ be a disjoint union of two Fortnow encodings. The canonical
multilinear extension Â of A over ℤ, and over every finite field GF(p^k), is computable in
polynomial time with oracle A. So A with these extensions is a pair in the sense of [AW] (their
Def. 6.1 for ℤ, Def. 2.2 for finite fields), and every complexity class relative to the
extension equals the same class relative to A.

*Proof.* The encoding A_i stores the multilinear extension fⁱ_n of its own slice at length n, at
all integer points, through its sign and bit queries. The slice of A at length n + 1 is
(b, u) ↦ A_{b+1}(u), with unique multilinear extension Â(b, u) = (1 − b)·f¹_n(u) + b·f²_n(u). So
Â ∈ FP^A, has multidegree 1 and values of polynomial size. For F = GF(p^k) = GF(p)[t]/(h) and a
point c ∈ F^m: lift each c_i to a polynomial c_i(t) ∈ ℤ[t] of degree below k with coefficients
in [0, p); P(t) := Â_m(c₁(t), …, c_m(t)) is in ℤ[t] of degree at most m(k − 1); evaluate Â_m at
the integer tuples c(0), …, c(m(k − 1)); interpolate P over ℚ; reduce modulo p and modulo h. For
k = 1 this is the reduction mod p noted in [AW] after Def. 6.1. The definition in [AW] fixes no
encoding of field elements, and the canonical extension commutes with field isomorphisms. ∎

**Consequences, with their status.**
- *For Theorem I.* At the pair, f is one-way against probabilistic machines with the extension as
  oracle, of time 2^{εn} for a small constant ε > 0 (the simulation loses a polynomial, so the
  bound is not 2^{n/4}); and NP ⊆ P/poly and the inversion of every polynomial-time function by
  circuits hold with any assignment of A or its extension to the classes. So "a uniformly
  one-way function exists ⇒ NP ⊄ P/poly" fails at a pair, over ℤ and over all finite fields.
- *For Theorem N.* NTIME^Â(2^n) ⊆ SIZE^A(O(n)) with Â or A given to either side: a query to Â of
  size s ≤ 2^n costs time poly(s), so NTIME^Â(2^n) ⊆ NTIME^A(2^{cn}) for a constant c > 1, and
  padding applies. This is the statement of [AW], Thm 5.6 for a multilinear extension computable
  from the oracle.
- *For Theorem U.* This is Theorem W below, with the costs counted.
- *For Theorems E, E′ and T.* The same transfer applies: a machine of time T with the extension
  is an A-machine of time at most C·T^d, the collapse is unchanged, and the security exponent
  degrades by the factor d but stays exponential for E′. **This transfer has not been separately
  reviewed for these oracles** (Section 9).

This is not a new mechanism: a language whose canonical multilinear ℤ-extension is computable
from the language itself is automatically a pair, and Fortnow's oracles have this property by
design. The statement is failure at a pair, in every assignment; see Section 2.5.

**Theorem W (the oracle of Theorem U as a pair).** Fix k ≥ 2 and let A = A₁ + A₂ be the oracle of
Theorem U, built with τ = 1/4 and σ = 1/6. For every m ≥ 1 and every finite field F let Ã_{m,F}
be the unique multilinear extension over F of the slice of A at length m. Then, with probability
1 over A:

- **(o)** (A, Ã) is a pair in the sense of [AW], Def. 2.2, with multidegree 1, over every finite
  field GF(p^r): every prime p, 2 included, and every r ≥ 1.
- **(o′)** Ã ∈ FP^A. A query (m, F, y) of size s ≥ m·r·log₂ p is answered with O(s² log s) Boolean
  queries to A, each of length O(s log s), in time at most C·s^d for constants C and d. A crude
  count gives d ≤ 6. So FP^A = FP^Ã, and the pair is in effect one oracle.
- **(i)** NEXP^Ã ⊆ P^A/poly, the queries to Ã unrestricted in arity, field and length. For
  NTIME^Ã(2^{n^c}) the circuits hard-wire (d·n^c + O(1))^k bits and make two Boolean queries to A.
- **(ii)** f = F¹ ⊕ F² ∈ FP^A is one-way almost everywhere against probabilistic machines with
  oracle Ã: for every d′ > d, every clocked machine of time T(n) ≤ 2^{n/(4d′)} inverts with
  probability at most 2^{-n/12} at all large n. (For the oracle built with other τ, σ: time
  2^{τn/d′}, success at most 2^{-σn/2}.)

So, if Theorem U stands, (X) and its NQP form fail at a pair in the sense of [AW], over every
finite field and (by Corollary Z) over ℤ, in every assignment of A and Ã to the classes, for
one-way functions computed with the oracle. The algebrizing theorems of [AW] at the NEXP level
are stated for queries of polynomial size to the extension; Theorem W has unrestricted queries,
the stronger collapse, and so covers both conventions.

*Proof.* (o) and (o′) are the procedure of Corollary Z, with F presented as GF(p)[t]/(π) and π
supplied in the query. The counts: the lifted integer tuples have m components of
O(log p + r·log(mr)) bits, O(s log s) bits in all; a value of Â_m at such a point has O(s log s)
bits and is read with that many Boolean queries and one more; there are at most m(r − 1) + 1 ≤ s
interpolation points; interpolation by divided differences takes O(s²) operations on rationals of
O(s log s) bits. With schoolbook arithmetic the total is at most C·s⁵. The procedure does not test
that p is prime or that π is irreducible. Its steps are defined for every integer p ≥ 2 and
every monic π, and compute the multilinear extension of the slice over the ring ℤ[t]/(p, π).
That is the oracle's answer on such a query, and on a genuine field it is Ã_{m,F}(y). So no
primality test enters the cost, and since every π is served, no canonical irreducible polynomial
is needed. Nothing depends on p being odd or on r.

(i) A machine of time T with oracle Ã, deterministic, probabilistic or nondeterministic, writes
queries of total size at most T. Replacing each by the procedure gives an A-machine of the same
kind, with the same coins, the same computation tree and the same acceptance, of time at most
C·T^d. So NTIME^Ã(2^{n^c}) ⊆ NTIME^A(C·2^{d·n^c}) ⊆ SIZE^A(poly), by Section 5.5 used in its level
form (time 2^ℓ, r(ℓ + O(1)) hard-wired bits), which is what its proof gives.

(ii) Fix d′ > d. An Ã-inverter of time T ≤ 2^{n/(4d′)} is an A-inverter of time
C·T^d ≤ 2^{n/4} at all large n, with the same success probability, and Theorem U(iii) applies to
the oracle as built. The simulating machines are clocked and countably many. ∎

**Remarks on Theorem W.**

- *It is a corollary.* Theorem W is conditional on everything Theorem U is conditional on and
  adds no independence from any of it. If Theorem U falls, so does Theorem W.
- *The parameters are not retuned.* τ and σ are parameters of the process (c_ℓ and η_ℓ depend on
  them), so the constant C cannot be absorbed by "applying Theorem U with a slightly larger τ":
  that would be a different oracle. This is why (ii) has d′ > d. An earlier version of the proof
  made that slip; the text-only review found it.
- *The time 2^{n/4 − 1} is not claimed.* The proof of Theorem U(iii) uses the inverter only as a
  deterministic c-bit protocol on the state rectangle. For a query to Ã, Alice can send the field
  element Ã¹(y) and Bob Ã²(y); each message has at most s bits, of a length fixed by the query,
  and is a function of the sender's half. A machine of time T is then a protocol of 2T + 9n + 1
  bits, and (T4), Lemma HP(2) and Corollary I are stated for all protocols of that length. This
  would give time 2^{n/4 − 1} with the oracle unchanged. The adversarial reviewer proposed it; the author and
  the text-only review checked it at the level of statements only. Nobody re-read the proofs of
  Theorem TPB′ and Lemma HP(2) for messages of several bits, so it is **not claimed**. The
  factor d in the advice length of (i) would remain in any case.
- *The hypothesis form, and [AW], Thm 8.4.* [AW] define algebrization for inclusions and
  separations, not for implications. In an implication with a one-way-function hypothesis the
  function may be computed with the oracle or with no oracle; Theorem W concerns the first form.
  Which form [AW] themselves use depends on the version of their paper.
  - *First posted version* (ECCC TR08-005, 8 February 2008; read by the text-only reviewer, not by
    the author): Thm 8.4 has a one-way function "computable in P", with no oracle, and a third
    remark leaves the oracle form open.
  - *Authors' later version* (PDF dated 23 May 2008; read by the author): "Theorem 8.4 Let A be
    an oracle and let Ã be any extension of A. Suppose there exists a one-way function,
    computable in P^Ã, which cannot be inverted with non-negligible probability by BPP^Ã
    adversaries. Then NP^A ⊆ CZK^Ã." There are two remarks and no third.
  - *Journal version*: not opened. [IKK] (Dagstuhl version) write that [AW] "have since
    independently obtained essentially the same result", namely that "if Ã is an algebraic
    extension of oracle A, and there is a one-way function with respect to Ã, then
    NP^A ⊆ ZKIP^Ã", and in their footnote 5: "This was an open question in [AW08a], but has been
    resolved in [AW08b]", where [AW08a] is the STOC 2008 paper and [AW08b] the journal paper.

  So in the refereed version the form is the oracle form, f computable in P^Ã. Since FP^A = FP^Ã
  at this pair, Theorem W makes (X) fail in exactly that hypothesis form. An earlier version of
  this result said that the explicit form was the form of [AW]; that is true of the first posted
  version only.
- *Not covered: an explicit function.* The form with f ∈ FP computed with no oracle and secure
  against BPP^Ã is not refuted here. No unconditional pair can refute it, since that needs a
  one-way function in the real world; Section 8 has the conditional statement for plain oracles.
- *Closure at this pair.* Since Ã ∈ FP^A, D^Ã = D^A for every class D closed under
  polynomial-time reductions. So every statement about such classes that algebrizes holds at A
  as a plain relativized statement, and a chain of algebrizing steps joined by relativizing
  inferences holds at A, where (X) fails. For fine-grained classes (SIZE(n^k), NTIME(2^n)) the
  translation is not exact. With the qualifier the claim is nearly a tautology: every algebrizing
  theorem holds at every pair, and this pair is one oracle. The general notion of [AW] is not
  known to be closed under inference (Section 2.5).
- *Consistency with the algebrizing theorems of [AW].* Each reduces to a statement about A.
  - MA_EXP^Ã ⊄ P^A/poly ([AW], Thm 3.17) holds at the pair, with no generator from f:
    PSPACE^A = MA^A (Section 7.3); padding relativizes with unrestricted queries, so
    DSPACE^A(2^{O(n)}) ⊆ MA_EXP^A; and DSPACE^A(2^{O(n)}) ⊄ P^A/poly, since in that space one finds
    the first function on n bits that no A-oracle circuit of size n^{log n} computes. So Thm 3.17
    is not a sensitive test of Theorem U. What Theorem U needs is NEXP^A ≠ MA_EXP^A, which no
    theorem we know contradicts.
  - [AW], §3.5 forces NEXP^{A[poly]} ⊆ MA^A, as in Section 7.3.
  - The fixed-polynomial bounds ([AW], Thm 3.16, 3.18) do not clash: the collapse gives circuits
    whose size grows with the exponent of the time bound.
  - Thm 8.4 in the later version applies at the pair and forces NP^A ⊆ CZK^A. That is already
    forced by [IKK], Thm 3.3, and zero-knowledge proofs for NP do not invert f.
- *Numerical checks.* The author and the adversarial reviewer each checked the interpolation procedure
  against direct evaluation in F on random instances (1120 cases over seven fields up to GF(49),
  m ≤ 4; and, for the union oracle with values read back through the sign convention, 780 cases
  over thirteen fields up to GF(169), m ≤ 5). These check the algebra of the procedure and
  nothing else.
- *Novelty.* The transfer is a known technique: an oracle that encodes its own extension gives
  Ã ∈ FP^A ([F]; [IKK], Thm 2.3 and 2.4; the remark after Def. 6.1 of [AW] for the step from the
  integers to finite fields, stated there without the interpolation argument). [AW], Thm 5.6 has
  the collapse at a pair with no one-way function. The text-only review made two searches and found
  no statement of Theorem W; that is absence of evidence only. Whatever is new rests on Theorem
  U.

### 6.2 Relativization (Theorem P)

**Theorem P.** There is a random language O such that:

- **(i)** for every outcome, NEXP^O ⊆ P^O/poly: one query, 11m + 6 advice bits at padded length
  m. The NEXP machines may query strings of any length they have time to write;
- **(ii)** with probability 1, a length-tripling f ∈ FP^O is one-way almost everywhere against
  time 2^{n/5} with success at most 2^{-n/40}. (In the length |w| = 3n of the inverter's input:
  2^{|w|/15} and 2^{-|w|/120}.)

The barrier is for the oracle form of (X): f queries O. An explicit f is the subject of
Section 8.

**Relation to the earlier construction.** An earlier unpublished construction of the author gave an
oracle with NEXP ⊆ P/poly for every outcome and a random permutation one-way against time
2^{n^{1/4}} with success 2^{-√n/4}, by keyed-region coding in the lineage of Wilson [W],
Buhrman–Fortnow–Thierauf [BFT] [verify] and Fortnow [F01] [verify], with a plant-or-block
freezing rule and the advice bound of De, Trevisan and Tulsiani [DTT] for the low levels.
Theorem P is that construction retuned and simplified, **not a new construction**. The
exponential bound comes from the parameters alone: blocks of size 2^{O(m)} in place of 2^{m²} and
keys of 11m + 6 bits in place of m³ + 8. One reviewer derived, in outline and without writing it
out, that the earlier rule and proof with those parameters already give it. (The review of the
earlier construction that forecast this retuning forecast a reach of 2^{n/2−o(n)}, that is every
ε < 1/2; Theorem P proves ε ≤ 1/40 only.) The simplifications
are real but are not the source of the gain: no default oracle (the state is a partial
assignment under the uniform law, and blocks are revealed); no advice bound (the low levels pin
at most 2^{n/2} bits, and a uniformly random row misses them); a random function in place of a
permutation.

**Two lemmas.** A *state* is a finite partial assignment P on the free strings; U(P) is the law
with the bits of dom P as P says and all others independent and uniform. *Revealing* a set
samples its unassigned bits uniformly and adds them to P; it does not change the law of O.

*Lemma H (hits).* Let c be a partial assignment consistent with P, with free part
S_c := dom c ∖ dom P, and let a tester make at most t adaptive queries. (1) The transcript up to
the first query in S_c, that query included and its answer excluded, has the same law under U(P)
and under U(P ∪ c). (2) If c ∼ μ is independent of the tester's view under U(P), the views under
the mixture of the U(P ∪ c) and under U(P) differ in total variation by at most
t·max_s μ{c : s ∈ S_c}. (3) If rows are disjoint sets of strings, N′ of them contain no string
of dom P, and z is uniform among those, then for the plant "row z := K" the distance is at most
t/N′. This is the standard identical-until-bad argument (lazy sampling as in [IR]; game playing
in the sense of Bellare and Rogaway [BR] [verify]).

*Lemma PB′ (plant or block).* Let 𝒞 be a non-empty finite family of partial assignments
consistent with P, each with S_c ≠ ∅, and δ′ ∈ (0, 1). Then either there is a law μ on 𝒞 with
μ{c : s ∈ S_c} ≤ δ′ for every string s (*plant*), or there is a set H ⊆ ∪_c S_c of at most
⌈ln|𝒞|/δ′⌉ + 1 strings that meets every S_c (*block*). *Proof.* In the zero-sum game where the
planter picks c and the hitter a string s, with payoff 1[s ∈ S_c], either the planter has such a
μ, or by the minimax theorem the hitter has a law that hits every c with probability above δ′,
and ⌈ln|𝒞|/δ′⌉ + 1 independent samples from it meet every S_c with positive probability. ∎ The
duality is known: a hitting set of the free parts is a certificate, and a spread law is a
fractional packing [verify].

**Construction.** Parameters t_m := 2^{5m}, δ_m := 2^{-2m}, δ′_m := 2^{-7m}, r(m) := 11m + 6.
F-cells 0·x·j·pad of length 4n + 2 hold bit j of F_n(x), and f(x) := F_n(x). T-cells 1·z·q with
|q| = m and |z| = r(m) have length 12m + 7. Every other string is out of O and is not free. K(q)
is defined as in Section 5.4 for nondeterministic machines. A *certificate* for q is the set of
queries and answers of one accepting path, as a partial assignment of free strings (on non-free
strings the path must receive 0). For m = 1, 2, …:

- *Stage(q)* for each q of length m: repeat — let 𝒞′ be the certificates consistent with P; if
  𝒞′ is empty, K(q) := 0, stop; if some c ⊆ P, K(q) := 1, stop; if Lemma PB′ with δ′_m gives
  plant, draw c ∼ μ with fresh coins (μ chosen canonically), P := P ∪ c, K(q) := 1, stop;
  otherwise reveal the hitting set H and repeat. Each round shrinks the free part of every
  surviving certificate, so there are at most 2^m rounds.
- *Key(m)*: draw z_m uniformly from the level-m rows with no assigned string, and write
  K_m = (K(q))_{|q|=m} on row z_m.
- *Fin(m)*: reveal every free string of length at most m.

The law changes only at stage plants and Key steps. The number of strings pinned through level
m outside Fin steps is D_m ≤ 2^{10m+4}, so at least half of the 2^{11m+6} rows of a level are
untouched before its Key step, for every outcome. (The bound |H| ≤ 2^{8m+1} used for this holds
for m ≥ 2; at m = 1 the stage bound holds directly. This slip in the constants was found by the
text-only review and changes nothing downstream.)

**Proof sketch.** (i) K(q) = 0 is set when no certificate is consistent with P, and the final
oracle extends P; K(q) = 1 is set when a certificate is contained in P. The circuit hard-wires
z_m and asks one query. (ii) Fix a machine with T ≤ 2^{n/5}, m₀ := ⌊n/20⌋, and the tester that
reads w := F_n(x°), runs the machine and reads F_n(x̂): t := T + 6n ≤ t_m for m ≥ m₀. Hybridize
over the law-changing steps of levels ≥ m₀: by Lemma H a stage plant of level m costs at most
t·δ′_m ≤ δ_m and a Key step at most 2^{-m}; on every path the sum is at most 2^{-m₀+2}. At the
bottom the state pins at most D₀ ≤ 2^{n/2−6} cells of F_n; with probability at least
1 − D₀/2^n the row of x° is untouched, the experiment is then "w uniform, row x° := w", and by
Lemma H(1) the machine succeeds only by hitting row x° among at least 2^n − D₀ candidates or by
finding another row equal to w. So the bottom is at most 2^{-n/2}, the total at most
2^{-n/20+4}, and Markov and Borel–Cantelli give (ii). ∎

The three ideas of the IKK proof appear here in their single-party form: the state is a law (a
partial assignment instead of a rectangle); plants are spread (marginals instead of hiding
against protocols); and the hybrid stops at level n/20, where the low levels have pinned few
cells (a count instead of Corollary I).

**Consistency with relativizing theorems.** Kannan's theorem relativizes, so Σ₂EXP^O ⊄ P^O/poly
and NEXP^O ≠ Σ₂EXP^O; this matches the fact that keys cannot be verified in NP^O (decoy rows
exist). MA_EXP ⊄ P/poly is not a relativizing theorem [BFT] [verify], so there is nothing to
check. The advice diagonalization EXP^O ⊄ DTIME^O(n^k)/a(n) is respected: its diagonal language
sits at a level that gets more advice bits than a(n). Rows shorter than the level's logarithmic
slack would be refuted this way; a level-m machine has 2^m steps against 2^{11m+6} rows and
cannot enumerate them.

### 6.3 Affine relativization (Theorem A)

**Theorem A.** There is a random language O such that, relative to its affine extension Õ in the
sense of [AB] (characteristic 2, canonical multilinear extension, all GF(2^k)):

- **(i)** for every outcome, NEXP^Õ ⊆ P^O/poly: one Boolean query, 11m + 6 advice bits at padded
  length m. The NEXP machines query Õ with no restriction on query length;
- **(ii)** with probability 1, a length-tripling f ∈ FP^O is one-way almost everywhere against
  probabilistic Õ-machines of time 2^{n/5}, with success at most 2^{-n/40}.

The construction and the proof are those of Theorem P with linear algebra in place of sets. A
state is an affine subspace W of GF(2)^{free coordinates}, cut out by finitely many parity
constraints with span C; the law is U(W). A *lazy revelation* of a subspace adds constraints
with fresh uniform answers and does not change the law. A certificate is the list of parity
queries and answers on one accepting path.

*Lemma L (hits).* Let A_c be the set of oracles satisfying a certificate c with query vectors
S_c, and L_c := C + span(S_c). For a tester with query space V_t, a *hit* is the event
(C + V_t) ∩ L_c ⊋ C. (1) The transcript stopped at the first hit (the hitting query included,
its answer excluded) has the same law under U(W) and U(W ∩ A_c). (2) If c ∼ μ is independent of
the tester's view under U(W), the views differ by at most
σ_t(μ) := max_V μ{c : V ∩ L_c ⊋ C}, the maximum over subspaces V ⊇ C with dim V/C ≤ t. (3) For
rows with disjoint supports, at most dim V rows are met by a subspace V; if z is uniform over N′
rows not met by C, the plant "row z := K" has σ_t ≤ (D + t)/N′, D counting the constraints other
than those that pin single coordinates of other lengths.

*Lemma LPB (linear plant or block).* For a finite family 𝒞 of certificates, t ≥ 1 and
δ ∈ (0, 1): either there is a law μ on 𝒞 with σ_t(μ) ≤ δ, or there is a subspace V* ⊇ C with
dim V*/C ≤ t·(⌈ln|𝒞|/δ⌉ + 1) that hits every c. *Proof.* The game "planter picks a certificate,
hitter picks a subspace of dimension at most t over C" is finite; apply the minimax theorem and
sample. ∎ Revealing V* lazily either kills a certificate or lowers its residual dimension, so at
most 2^m rounds occur. The game must be played against subspaces, not single vectors: a
T-dimensional query space has 2^T vectors.

With t_m = 2^{5m}, δ_m = 2^{-2m} and the layout of Theorem P, the number of constraints through
level m is D_m ≤ 2^{10m+4}, and the hybrid and the bottom are as in Section 6.2, with hits in
place of queried strings: the low levels constrain at most D₀ ≤ 2^{n/2−6} dimensions, and Lemma
L counts dimensions, not bits of advice. This is why the affine frame loses no square root.

**Why the NEXP level is easier here than in the IKK frame.** Every Boolean query to Õ is one
parity of one table of O, so a plant is visible only through a hit, exactly, with adaptivity for
free; and hitting objects are subspaces, so the plant-or-block game is finite. In the IKK frame
a query is an arbitrary function of one party's half and no such structure exists; that is what
Section 4 has to replace. The sparse-intersection machine of Section 4.2 has no two-sided
structure here: its certificates are single rows, and a uniform row is a spread plant.

**Scope.** AB's frame only: characteristic 2, canonical extension. Õ is **not** a pair in the
sense of [AW], Def. 2.2 (which asks for an extension over every finite field), and it is **not**
shown to be an IKK model. For the canonical extension over ℤ this oracle is expected to be
broken: a key row with structured content among uniform rows is found by exact subcube counts.
That expectation rests on an attack shown for a related oracle and is not derived for this one.

**Consistency.** MA_EXP ⊄ P/poly relativizes affinely ([AB], Thm 44) and is therefore forced at
Õ. We tried to derive MA_EXP ⊆ P/poly at Õ from (i) and (ii), which would have refuted the
theorem: replace Arthur's coins by a generator built from f. A failure of the simulation gives a
pair (input, Merlin message) on which the verifier distinguishes, and a uniform breaker must
*find* the message. With NEXP ⊆ P/poly, easy witnesses at padded length N have size N^{k′} with
k′ > 1, so the search costs 2^{N^{k′}} against a generator secure only to 2^{γN}; raising the
seed length raises N. No contradiction results, and no proof idea. Doubly exponential time is
not in P/poly at Õ by diagonalization, and (i) does not reach it. The zero-knowledge theorem of
[AB] (their Thm 49) has a true hypothesis at Õ. With polynomial-length queries EXP ⊆ MA is
expected to be forced; that it follows from the gap amplification of [AB] (their Thm 42) was not
checked at source.

**Other exponents.** With t_m = 2^{am} the time exponent tends to 1, but the success bound
degrades as it does; the claim is always a pair (time, success). Balancing the exponents
suggests symmetric security 2^{εn} for ε up to just below 1/3 in this proof (one reviewer
suggests just below 1/2). **Both figures are unverified parameter sketches.** What is proved is
the pair (2^{n/5}, 2^{-n/40}).

## 7. Consequences

### 7.1 Unprovability

Each of the following fails at a standard model of RCT + ACT∗, and so is not provable in that
theory in the model-theoretic sense of [IKK]; since the theory is closed under deduction, none
follows from any collection of its theorems.

| statement | fails at | status |
|---|---|---|
| there is no one-way function secure against BPP | I₀ | — |
| NEXP ⊄ P/poly; EXP ⊄ P/poly; EXP ≠ BPP; NEXP ≠ BPP; a one-way function exists | N | — |
| uniform OWF ⇒ NP ⊄ P/poly (also io-P/poly, also with PSPACE); uniform OWF ⇒ non-uniform OWF | I | — |
| uniform OWF ⇒ EXP ⊄ P/poly, for security up to time 2^{τn}, τ < 1 | E, E′ | — |
| EXP ≠ BPP ⇒ NEXP ⊄ P/poly; uniform OWF ⇒ (for every k, NP ⊄ SIZE(n^k)) | T (and U) | conditional as T |
| **(X)**: uniform OWF ⇒ NEXP ⊄ P/poly, and the same with NQP, for security up to (2^{n/4}, 2^{-n/12}) | U | conditional as U |

The implications in the last four rows are in fact independent of the theory: at the Fortnow
encoding of a PSPACE-complete language, P^A = PSPACE^A ([IKK], Thm 4.1(1)), there is no one-way
function and the implications hold vacuously.

By Theorem A, (X) and its NQP form have no affinely relativizing proof for security up to
(2^{n/5}, 2^{-n/40}); by Theorem P, none that relativizes. By Corollary Z, the first three rows
fail at pairs in the sense of [AW] over ℤ and over every finite field. By Theorem W so does the
last row, if Theorem U stands, for security up to time 2^{n/(4d′)}, d′ > d, and success
2^{-n/12}.

### 7.2 The open problems of [IKK], answered

The following holds if the proofs are correct; see the status note under the title.

1. An ACT-consistent oracle with a one-way function in P^O secure against BPP^O: Theorem I₀,
   unconditionally, at a model of the strong axiom.
2. An ACT-consistent oracle with NEXP^O ⊆ P^O/poly, unrestricted queries: Theorem N (with
   NEXP = BPP, hence no one-way function) and Theorem U (with a one-way function).
3. An ACT-consistent oracle with EXP^O ⊆ P^O/poly: Theorems N, E and U.

Theorem I₀ is the best-reviewed of these. Theorem N is a one-page answer to a problem that [AB]
still list as open; that is reason for more caution, not less.

### 7.3 What is forced at these oracles, and consistency checks

If a construction contradicted a theorem of RCT + ACT∗, its proof would be wrong. The following
were checked; the list cannot be exhausted.

- **OWF ⇒ EXP ≠ BPP** relativizes and holds: EXP^A inverts f.
- **IP = PSPACE** ([IKK], Thm 3.1) holds at every ACT model. With PSPACE^A ⊆ P^A/poly it gives
  PSPACE^A = MA^A, by the argument in [IKK]'s proof of Thm 3.2(1): "the prover in the
  IP^O-protocol for PSPACE^O is computable in PSPACE^O, and hence, Merlin can give to Arthur a
  small circuit for this prover". Since PSPACE is closed under complement,
  **PSPACE^A = MA^A = coMA^A and NP^A ⊆ coMA^A at the oracles of Theorems I, N, E, T and U.**
  In particular each bit of the lexicographically first preimage under f is decided in
  MA^A ∩ coMA^A. This does not conflict with one-wayness: only BPP^A machines are barred, nothing
  brings MA^A down to BPP^A, and already a search with an NP^A oracle inverts f, with no collapse
  needed.
  - A generator built from a uniformly secure one-way function fools uniform distinguishers
    only. So it derandomizes **BPP^A** heuristically: no uniform sampler finds inputs on which
    the derandomization fails.
  - It does **not** derandomize MA^A, even heuristically. Merlin chooses the message; an input on
    which the derandomized Arthur errs gives a distinguisher only together with that message,
    and a uniform machine cannot find it.
  - Derandomizing MA^A would need a generator against non-uniform or nondeterministic
    distinguishers. None exists at A, since P^A/poly circuits invert every function in FP^A.
  - An earlier draft said that such a generator derandomizes MA "only heuristically". A
    second-reviewer read pointed out that this is wrong as stated; the correction is the one
    above. The same read argued that a heuristic derandomization of MA would contradict
    one-wayness here. We do not adopt that argument: derandomized MA is still a nondeterministic
    class, and NP^A inverts f in any case. The correction does not need it.
- **MA_EXP ⊄ P/poly** ([IKK], Thm 3.2(1)) holds at every ACT model and is consistent with every
  collapse above: the key length grows with the exponent of the language, and nothing collapses
  at doubly exponential time. At the oracle of Theorem N it gives MA_EXP^A ⊄ NEXP^A.
- **Fixed-polynomial lower bounds** for PP and promise-MA ([IKK], Thm 3.2(2), (3)): a machine of
  time n^j gets circuits whose size grows with j; no fixed k bounds every j.
- **P ≠ PSPACE is forced** by EXP ⊆ P/poly with unrestricted queries (Section 5.3) and holds:
  where f is one-way, P^A ≠ NP^A; at the oracle of Theorem N, PSPACE^A = BPP^A ≠ P^A.
- **EXP ⊆ P/poly ⇒ EXP = Σ₂ (Meyer) is not available with unrestricted queries.** The argument
  checks a tableau cell by cell, and with oracle queries of exponential length the verifier
  cannot write the query whose answer it must check. [IKK] say the same of local checkability:
  it holds "provided that the machine is only allowed to ask polynomial-length oracle queries",
  and "This is unavoidable". With polynomial-length queries the argument applies:
  EXP^{A[poly]} = PSPACE^A = MA^A at the oracles of Theorems E, T, U. Whether EXP^A = PSPACE^A
  there is not determined.
  - *An oracle where the step fails.* Take B with EXP^B ⊆ P^B/poly [W] and A′ := B ⊕ R with
    R ⊆ {1^{2^n} : n ≥ 1}. An EXP^{A′} machine on inputs of length n reads R at polynomially many
    positions; with those bits as a second input its language is in EXP^B and has P^B/poly
    circuits, so EXP^{A′} ⊆ P^{A′}/poly. Queries of polynomial length cannot reach 1^{2^n}. Choose
    R by diagonalization so that {1^n : 1^{2^n} ∈ R} ∉ PSPACE^{A′}; this language is in EXP^{A′},
    and Σ₂^{A′} ⊆ PSPACE^{A′}. So "EXP ⊆ P/poly ⇒ EXP = Σ₂" is false relative to A′ with
    unrestricted queries. A′ is a plain oracle, not a model of ACT∗. The example is from a
    second-reviewer read and was checked by the author.
- **A consistency test for Theorems T and U that is still open.** Given NEXP^A ⊆ P^A/poly, the
  collapse NEXP^{A[poly]} = MA^A = PSPACE^A is forced (by an easy-witness argument relative to an
  ACT oracle with polynomial-length queries; the argument has had automated review and is not
  written out here).
  It has not been verified directly at A: the obvious route, enumerating the rows of a level and
  testing each against known answers, meets rows that pass the tests without being the key,
  which the transitions are free to create, and no uniqueness lemma for the final oracle is
  proved. If the collapse were shown to fail at A, Theorem T(ii) and Theorem U(ii) would be
  refuted. This is the sharpest remaining internal test.
- **The proof must fail somewhere.** Any proof of (X) must use a property that fails at these
  oracles. At them, the advice that puts NEXP in P/poly is a row index whose discovery is a
  two-party problem between two halves of the oracle.

## 8. An explicit one-way function

In Sections 5 and 6 the one-way function queries the oracle. A proof of (X) might instead use
the code of an explicit function g ∈ FP: its tableau, or the reducibility of its inversion
problem to SAT. For such proofs the relevant implication is, for a time bound τ,

> **X_expl[τ]**: if some g ∈ FP (no oracle) is secure against probabilistic O-machines of time
> τ, then NEXP^O ⊄ P^O/poly.

This is the convention of the first posted version of [AW], Thm 8.4 (the function has no oracle,
the adversaries do). In the authors' later version, and by [IKK], footnote 5 in the journal
version, Thm 8.4 takes a one-way function computable with the oracle; see the remarks on Theorem
W in Section 6.1. An earlier draft of this paper attributed the explicit form to [AW] without
that qualification. X_expl[τ] is *barred* by an oracle at which its hypothesis holds and
NEXP^O ⊆ P^O/poly. An oracle can keep an explicit g one-way only if g is one-way in the real
world, so any such barrier is conditional. A larger τ is a stronger hypothesis and so a weaker
implication; barring it is the harder task.

**Real-world security.** With t_γ(n) := 2^{2^{(log₂ n)^γ}} (above every quasi-polynomial and below
every 2^{n^ε}, for 0 < γ < 1), g is

- *uniformly t-secure* if every probabilistic algorithm of time t(n) inverts with probability
  below every inverse polynomial, at all large n;
- *ℓ-advice-secure* if the same holds for probabilistic polynomial-time algorithms with ℓ(n)
  advice bits;
- *non-uniformly s-secure* if every circuit of size s(n) inverts with probability at most
  1/s(n), at all large n.

**Lemma BF (advice by brute force).** Let g ∈ FP (no oracle) and let ℓ(n) be computable in time
2^{ℓ(n)}·poly(n). If g is uniformly t-secure and 2^{ℓ(n)}·n^c ≤ t(n) for every c and all large n,
then g is ℓ-advice-secure.

*Proof.* Let B run in polynomial time with advice (α_n). The uniform algorithm runs B(y; α) for
every α ∈ {0,1}^{ℓ(n)} and outputs the first x̂ with g(x̂) = y. Its success probability is at least
that of B with α_n, and its time is 2^{ℓ(n)}·poly(n) ≤ t(n). ∎

The algorithm finds a preimage, not the advice string, and it uses that g has no oracle only for
the test g(x̂) = y. Instances: uniform t_{γ′}-security gives 2^{(log n)^γ}-advice security for every
γ < γ′; uniform 2^{L^κ}-security gives (L^κ/2)-advice security when L^κ = ω(log n). Lemma BF was
proposed by a second-reviewer read of this section and re-derived by the author. **No
reviewer has read it as written here.**

**The oracle.** For d ≥ 3, O(d) is the coding part of the earlier plain construction with no
random function and with the all-zero default oracle: strings are pairs (z, q) with
|z| = |q|^d + 8; the *deviation* of a certificate is the set of strings on which it asks for a
1; at the stage of q, of level m, if some certificate has empty deviation it is frozen and
K(q) := 1; otherwise the optimum τ* of the covering linear program of the deviations is
computed, and if τ* ≤ 2^{m^{d−1}−2m−2} a greedy cover is frozen to 0 and K(q) := 0 (*block*),
while otherwise a certificate is sampled from the normalized optimal dual solution, frozen, and
K(q) := 1 (*plant*). After each level its answers are written on a uniformly random untouched
region. The stage rule is computable.

**Theorem EX.** Let g ∈ FP (no oracle) and d ≥ 3.

- **(b)** For every outcome, NEXP^{O(d)} ⊆ P^{O(d)}/poly (one query, m^d + 8 advice bits).
- **(a-u)** If g is uniformly t_{γ′}-secure for some γ′ > 1/(d − 1), then with probability 1, g is
  secure against BPP^{O(d)} and against oracle time 2^{(log n)^a} for every a < γ′(d − 1).
- **(a-n)** With probability 1:
  - (n0) if g is 2^{(log n)^γ}-advice-secure for some γ > 1/(d − 1), then g is secure against
    BPP^{O(d)}. A plain explicit non-uniformly one-way function satisfies this for every γ < 1,
    so d = 3 suffices;
  - (n1) if g is non-uniformly s-secure for every quasi-polynomial s, then g is secure against
    every quasi-polynomial oracle time, at the one oracle O(3);
  - (n2) if g is non-uniformly 2^{n^ε}-secure, then g is secure against oracle time 2^{n^{ε′}}
    with success at most 2^{-n^{ε′}}, for every ε′ < ε, at O(3).

*Proof idea.* Fix a threshold level m₀. *Sparsity:* the state before level m₀ contains fewer than
2^{2m₀} ones, so the oracle D that keeps only those ones is a table of 2^{3m₀+O(1)} bits. This is
where the all-zero default is used; the first version had a random default, and its simulation
claim for the non-uniform part was false.
*Hiding:* a machine of time T sees a difference between O(d) and D with probability at most
T·2^{-m₀^{d−1}+3m₀+4}. *Simulation:* a probabilistic algorithm with no oracle samples a table with
the law of D in time 2^{O(2^{m₀})} and runs the machine against it (uniform case); or the table
is advice (non-uniform case). With m₀ = ⌈(log n)^γ⌉ the simulation time is below t_{γ′}(n) and
the hiding error is negligible. In (n0) the exponent of m₀ is taken in (1/(d − 1), min(γ, 1)), so
that the advice table has n^{o(1)} bits. ∎

Details settled in the last revision, none changing a statement: a path of a certificate must
receive 0 on strings that are not pairs (z, q), and such strings are not in the certificate; in
the non-uniform case the simulator is a wrapper that runs the machine and answers its queries
from the table; in (n1) and (n2) the simulating circuit is probabilistic and its coins are fixed
to the best value; in (n2), "for every ε′ < ε" with probability 1 is a union over rational ε′.

*A second proof of (a-u), without the sampler (unreviewed).* Enumerate every table of
2^{3m₀+O(1)} bits, run the machine against each, and output the first x̂ with g(x̂) = y. The time is
2^{2^{3m₀+O(1)}}·poly(T, 2^{3m₀}) ≤ t_{γ′}(n), and the success is at least the success against the
true table, for every history of the low levels. With sparsity and hiding this gives (a-u), with
the same exponents and the same limit on a. Neither of those two lemmas uses that the stage rule
is computable, so (a-u) should also hold with a block rule that is not computable; this was not
checked line by line.

**Table 2. What is barred.** Left: the real-world assumption on some explicit g. Right: the
explicit forms that then have no relativizing proof.

| # | real-world assumption | forms barred | oracle |
|---|---|---|---|
| 1 | uniformly t_γ-secure for some γ > 0 (in particular uniformly 2^{n^ε}-secure) | X_expl[poly]; X_expl[2^{(log n)^a}] for each fixed a | O(d), d > 1 + max(1, a)/γ; one oracle per a |
| 2 | uniformly 2^{n^ε}-secure, at d = 3 | X_expl[poly]; X_expl[2^{(log n)^a}], a < 2. **Not** the subexponential form | O(3) |
| 3 | 2^{(log n)^γ}-advice-secure for some γ > 0 (in particular a non-uniformly one-way g) | X_expl[poly] | O(d), d > 1 + 1/γ |
| 4 | non-uniformly quasi-polynomially secure | X_expl[τ] for all quasi-polynomial τ at once | O(3) |
| 5 | non-uniformly 2^{n^ε}-secure | X_expl[2^{n^{ε′}}], ε′ < ε: the subexponential explicit form | O(3) |

**Two clarifications.**
1. *Rows 3–5 bar only the form whose relativized hypothesis is uniform security.* Under their
   real-world hypothesis, when g is non-uniformly one-way, the conclusion NEXP ⊄ P/poly is
   already a theorem by the two-line relativizing argument. So these rows say nothing about
   whether NEXP ⊄ P/poly; they say that a proof of it from the *uniform* security of an
   oracle-free g cannot relativize. At O(d) the same g is broken by oracle circuits.
2. *The gain over Section 6.2 is conditional and narrow.* Theorem P already bars every fully
   relativizing proof of (X), unconditionally. Theorem EX adds only proofs that use an
   oracle-free g (its code, its tableau, the reducibility of its inversion problem to SAT) and
   otherwise relativize, and only under a real-world one-way function of the listed strength.

**Below the threshold.** Say g′ ∈ FP has a *tally trapdoor at scale L(n)* if n ↦ L(n) is
computable in polynomial time, some R ∈ P has exactly one witness w_L of length at most L for
each L, and a probabilistic polynomial-time procedure inverts g′ at length n given w_{L(n)}.

**Proposition OB (relativizes).** Let g′ have a tally trapdoor at scale L(n). For every oracle O
with NEXP^O ⊆ P^O/poly there is a constant D such that g′ is inverted in BPP^O at every length n
with log L(n) ≤ (log n)^{1/D}.

*Proof.* The bits of w_L are decided in NE at input length O(log L) (guess w, check R). With
NEXP^O ⊆ P^O/poly they have O-circuits of size polynomial in log L. Enumerate the circuits,
evaluate each on the L inputs, and test the resulting string with R; uniqueness makes the test
sound. This costs 2^{(log L)^D} ≤ poly(n). Then run the trapdoor inverter. ∎

Proposition OB is the unique-witness case of easy witnesses by circuit enumeration, a known
technique. It holds at every oracle, so it is not a non-relativizing mechanism, and it uses g′
only through a planted trapdoor of size n^{o(1)}; a generic g has no such structure. Under a
non-standard and unverified assumption (that some g′ with a tally trapdoor at scale L(n) is
uniformly 2^{L(n)^κ}-secure for some κ > 0), it shows that the security threshold in (a-u) cannot
be lowered to 2^{2^{(log n)^{o(1)}}} for all g. The first candidate proposed for that assumption
was wrong (it was easy infinitely often); the replacement is a sketch and we do not claim it is
secure. The barrier itself needs only one g, which the obstruction does not touch.

**Tightness in the advice length: contested between reviewers.** Under the same assumption, with
log L(n) = (log log n)², Lemma BF makes g′ (L^κ/2)-advice-secure, which is 2^{(log n)^{o(1)}} advice
bits, while Proposition OB inverts g′ at every oracle with NEXP^O ⊆ P^O/poly. So, under the
assumption, the advice length 2^{(log n)^γ}, γ = Ω(1), of (n0) cannot be lowered to
2^{(log n)^{o(1)}} for all g. The history of this claim:
- an early version claimed it without the step from uniform to advice security;
- the text-only review asked for it to be withdrawn, on the ground that the assumption asserts
  uniform security only, and it was withdrawn;
- a later second-reviewer read held that it does follow, by brute force over advice strings;
- the author sides with the later read and restores the claim, with Lemma BF as the missing
  step: the assumption does not *say* advice security, and Lemma BF *gives* it.

The two reviews disagree, the adjudication is the author's alone, and nobody has re-read Lemma BF
or the restored claim. **Treat it as contested**, and as doubly conditional: on the unverified
assumption and on Lemma BF.

**What the collapse gives a uniform machine.** The inversion problem for images of length n sits
at a level polynomial in n, and padding goes the wrong way. So the collapse hands a uniform
machine only what it can enumerate: keys of levels up to (log T)^{1/d} in time T, that is a
string of n^{o(1)} bits that does not depend on the image and can be sampled without the oracle.
A g that such a string does not break stays one-way; a g′ built around such a string does not.
The tableau of g and the SAT-reducibility of its inversion problem never enter.

**The forms that remain unbarred.**
1. *No form of X_expl is barred* in the case where one-way functions exist but every explicit
   one-way g fails the advice test: for every γ > 0, some polynomial-time algorithm with
   2^{(log n)^γ} advice bits inverts g with non-negligible probability at infinitely many lengths.
   - *This is one test, not two.* An earlier version also listed the uniform failure (for every
     γ > 0 some uniform algorithm of time t_γ inverts g infinitely often) and called the two
     separate. By Lemma BF the advice failure implies the uniform one. A g that fails only the
     uniform test is covered by row 3 of Table 2.
   - *Scale.* The advice is 2^{(log n)^{o(1)}} bits, far below n^{o(1)}: a g broken with
     2^{(log n)^{0.9}} advice bits but 2^{(log n)^{0.6}}-advice-secure is barred by row 3.
   - This restatement comes from a second-reviewer read, adjudicated by the author; it
     rests on Lemma BF and is unreviewed.
2. *Under uniform real-world assumptions only*: the subexponential form X_expl[2^{n^{ε′}}], and
   X_expl for all quasi-polynomials at a single oracle, are unbarred.
3. *For fixed d*, the band of real-world security t_γ with γ ∈ (1/d, 1/(d − 1)] is unexamined. A
   retuning of the block parameter that would close it has been suggested and not checked.
4. *Algebraic frames.* No explicit-function version of Theorems U or A is obtained.

**Status of this section.** It is the least reviewed part of the paper. One adversarial review
refuted the first version of the non-uniform part and proposed the repair used here; one
text-only review passed the repaired version; a second-reviewer read of the first version found
the same hole. A further second-reviewer read, of the repaired version, is graded "repairable",
with "no fatal error": it
confirms the construction, the hiding and sparsity lemmas, and finds gaps in proof details and
wording. Its findings have now been adjudicated by the author (fourteen accepted, two in part,
one moot, none rejected; four had already been repaired after the text-only review). No theorem
statement changed. Three things in this section come from that adjudication and **have been
read by no reviewer as written here**: Lemma BF, the one-test form of the frontier, and the
second proof of (a-u). **The tightness in the advice length is contested between two reviews**
(above). Everything in this section also inherits the status of the earlier unpublished plain
construction it is built on (automated review only; its details are not reproduced here).

## 9. Open problems

1. **Pairs in the sense of [AW].** For the oracle of Theorem U the pair statement over ℤ and
   over every finite field is Theorem W (Section 6.1). Open:
   - the same transfer for the oracles of Theorems E, E′ and T, which was not separately
     reviewed;
   - the security time 2^{n/4 − 1} in Theorem W, which was checked at the level of statements
     only;
   - a pair that does not depend on Theorem U. The affine oracle of Theorem A is not a pair over
     all finite fields. We tried the process of Theorem P with the solver defined relative to an
     extension that adds a uniform multiquadratic vanishing part to the multilinear extension,
     in every characteristic. The argument stops where NEXP certificates contain values of the
     extension at non-Boolean points: a plant then conditions the masks, which are no longer
     independent of the Boolean history. A repair needs a second kind of hit (overlap of Boolean
     footprints, which couples different fields) and a proof that a non-hitting answer has the
     same law in the planted and the unplanted world. That proof was not found, and no
     obstruction was found either. An every-outcome collapse at a pair, as in Theorem A, would
     be the gain; such a pair would not be a single oracle and would not have the closure
     remarked after Theorem W.

   Recall that the notion of [AW] concerns pairs and is not known to be closed under inference.
2. **Bounded-oracle frames.** The oracles here are random and no complexity bound on them is
   claimed. Bounded relativization [HLR] [verify] asks for oracles in a bounded class, such as
   PSPACE or EXP. An unconditional construction is not to be expected for small classes: if
   O ∈ PSPACE and a function in FP^O is one-way against BPP^O, then P ≠ PSPACE (if P = PSPACE
   then O ∈ P and every polynomial-time function is inverted in polynomial time). What can be shown
   for oracles in EXP, or conditionally, and at what price in the hypothesis, is open.
3. **The remaining explicit forms** (Section 8, items 1–4).
4. **Larger exponents.** Symmetric security 2^{εn} is reached for ε ≤ 1/12 at ACT∗ models and
   ε ≤ 1/40 at affine and plain oracles. In the IKK frame the cap τ + 4σ < 1 comes from the
   budget of Theorem TPB′; closing the gap between Proposition L and Lemma M would move it. In
   the other two frames the retunings of Section 6.3 are unverified.
5. **An every-outcome collapse at an ACT∗ model with a one-way function at the NEXP level.**
   Theorem U gives the collapse with probability 1.
6. **A single encoding.** Is the Fortnow encoding of a single random function one-way against
   BPP? The encoding is iterated: from the second stage on the adversary evaluates extensions of
   nonlinear functions of the encoded language. One reviewer showed, in outline and depending on
   the pairing, that AND and OR of aligned blocks of table bits become available, hence exact
   counts of inputs whose images match a *fixed* pattern, and found no way to make the pattern
   depend on the target. No attack and no proof.
7. **Joint advice.** An inversion bound for two-party protocols with S bits of advice that
   depend on both shares, for small success probability. Theorem U bypasses it. With it, the
   first-written process of Theorem T would also have exponential security.
8. **EXP^NP and beyond.** Each NP query is one application of Lemma P, so EXP^{NP} ⊆ P/poly at an
   oracle like that of Theorem N seems to follow with longer rows. Not written out. MA_EXP is
   out of reach by design.
9. **The internal consistency test** of Section 7.3: verify NEXP^{A[poly]} = MA^A = PSPACE^A
   directly at the oracles of Theorems T and U, or refute it.
10. **Constants and rates.** The rate in Lemma C⁺ is probably c/N. Whether a public-coin protocol
    for sparse disjointness [HW] [verify] removes the logarithmic factor in Proposition L was
    not checked.
11. **Local checkability.** Proofs from RCT + ACT∗ are excluded; arguments using local
    checkability in the sense of [AIV] are not. [IKK] record that every oracle consistent with
    the local checkability axiom is in NP/poly ∩ coNP/poly and that NP^O then reduces to NP; so
    an analogous oracle with a one-way function in that frame would itself separate P from NP.
    Also not excluded: NEXP = MIP with unrestricted queries, which is not provable from ACT∗
    ([IKK], Thm 4.1(3)).
12. **Fortnow's own framework.** [AB] record NEXP ⊄ P/poly as unknown for [F] as well. The union
    A₁ + A₂ is self-algebrizing in the sense of [IKK]; we have not checked it against the
    definition in [F] and claim nothing there.

## 10. Related work

**Aaronson–Wigderson [AW].** Algebrization; the reduction of oracle algorithms with access to an
extension to two-party protocols (§4.3, Thm 4.11); pairs with NEXP^Ã ⊂ P^A/poly (Thm 5.6, with a
multiquadratic extension over finite fields built by fixing points), and EXP^{NP} and BPEXP in
small circuits (Thms 5.7, 5.8). Their Thm 8.3 is a relativized world with a one-way function in
which NP has no computational zero-knowledge proofs. Their Thm 8.4 is the theorem of [GMW] in
algebrized form; its hypothesis is an explicit one-way function in the first posted version and
a one-way function computable with the extension oracle in the later ones (Section 6.1).

**Impagliazzo–Kabanets–Kolokolova [IKK].** The axioms, the use of Fortnow's encoding for models
of ACT∗, Lemma 4.3 on disjoint unions, the application of the two-player simulation to two
self-algebrizing encodings, the collapses of Thm 4.1(1) and Thm 4.10, the infinitely-often
inclusion of Cor 4.9, the lower bound of Lemma 4.6, and the open problems. Everything in the
ACT∗-consistency of our oracles is theirs. The question answered by Theorem I₀ appears in the
STOC 2009 version; it is absent from the Dagstuhl text, which is the older manuscript (dated 21
January 2009), so the question was added, not withdrawn.

**Fortnow [F].** The self-algebrizing encoding (§5.3 of [F]) and an earlier framework for
relativizing algebraic techniques.

**Aydınlıoğlu–Bach [AB].** Affine relativization. Their Theorem 53: "NEXP ⊄ P/poly does not hold
relative to every affine oracle." Theorem A adds a one-way function to a statement of that
shape; Theorem N is its counterpart at a model of [IKK]. They have a consequence of one-way
functions (Thm 49, zero knowledge) and no oracle with both a one-way function and a collapse.
Their comparison table records NEXP ⊄ P/poly as unknown for [IKK]'s framework.

**Chen–Hu–Ren [CHR].** Algebrized worlds in the sense of [AW], with multilinear extensions, in
which BPE (all lengths), PostBPE (infinitely often) and a subclass of MA_E have small circuits,
from communication lower bounds for XOR-Missing-String. They read "our oracles as the
concatenation of Alice's and Bob's inputs", obtain small circuits by hard-wiring indices,
querying both halves and taking the XOR, and their Lemma 1.9 states: "For every large enough
rectangle R = X × Y and every answer s, there is a large enough subrectangle R′ = X′ × Y′ … such
that s is a wrong answer for the XOR-Missing-String problem on every input (X, Y) ∈ R′." The
coding step of Theorem N is this statement in substance, one column at a time. They note that
their rectangle-shrinking "is very similar to the proof of NEXP^Ã ⊂ P^A/poly by" [AW], and that
one of their theorems shows that BPE ⊄ P/poly is not affine relativizing. They have no one-way
function, no model of [IKK] and no statement for NEXP beyond citing [AW]. We relied on the arXiv
version.

**Chawin–Haitner–Mazor [CHM].** Lower bounds for function inversion with preprocessing. Their
Thm 1.3 (informal) bounds an inverter with s bits of advice and q queries when the advice of
f₁ + f₂ is computed by an s-bit two-party protocol on inputs f₁, f₂; the proof is "a reduction
from set disjointness": the parties turn their sets into functions whose sum vanishes on the
intersection, compute the advice, emulate the decoder, and Razborov's bound finishes. This is
the setting of Corollary I: a function that is a sum of two shares, with two-party-structured
preprocessing. It is also the route our first proof of Theorem I₀ took. The differences: their
bound is for constant success probability, and a reduction to disjointness does not give the
success 2^{-Ω(n)} that Theorem U needs; their inverter queries f, where Corollary I allows any
protocol on the two shares; their advice is a protocol output, where Corollary I takes any
rectangle and counts its deficiency; and there is no oracle construction. At constant success
Corollary I gives D + T = Ω(2^n), the same shape as their bound, and should be credited to them.
We read the abstract and their §1.1–§1.2 and §2.1 only; the proofs were not read.

**Presampling and bit-fixing.** The square-root shape of Corollary I, and the remark in Theorem
P that low levels pin few points while the rest stays uniform, are in the vein of the
presampling and bit-fixing techniques of Unruh and of Coretti, Dodis, Guo and Steinberger
[U], [CDGS] [verify], and of the advice bound of De, Trevisan and Tulsiani [DTT]. Near-uniformity
of an XOR gadget's output on a dense rectangle is a staple of lifting theorems [GLMWZ] [verify].
None of these was opened.

**Minimax over tests.** The proof pattern of Theorem TPB′ is that of the hard-core lemma, of
Newman's theorem and of dense-model theorems [verify]. A minimax argument yielding a
distribution over rectangles appears in Lovett [L] [verify]. A constructive version, should one
be wanted, might come from the uniform min-max theorem of Vadhan and Zheng [VZ] [verify]. We
know no published statement of Theorem TPB′.

**Low-degree random oracles.** Chen, Chiesa and Spooner [CCS] prove collision resistance of
low-degree encodings of a random oracle against query-bounded adversaries, for field-valued
functions with an extension over one large field per security parameter; Chiesa and Liu [CL]
separate nondeterministic time from PCPs relative to random low-degree oracles. This is prior
work for the general fact that a random function can stay hard when a low-degree extension of it
is given. It does not give Theorem I₀: no theorem of [IKK] makes those oracles ACT-consistent;
their argument uses that cube values are uniform field elements, which fails for Boolean slices
over ℤ; and Fortnow's encoding is iterated, hence not a linear code in the random function.

**Relativized worlds.** A random function is one-way relative to a random oracle
(Impagliazzo–Rudich [IR]). Circuit collapses by storing a solver's answers in the oracle go back
to Wilson [W] (EXP^{NP} ⊆ P/poly). Heller [H] has BPP = NEXP; Buhrman, Fortnow and Thierauf [BFT]
have MA_EXP ⊆ P/poly [verify]. None of these discusses one-way functions. The earlier
unpublished construction of the author (Section 6.2) combined a random permutation with Wilson-style
keyed coding and is the direct precursor of Theorem P; a relativized oracle with a uniformly
secure one-way function and NP ⊆ P/poly is expected from standard tools and we regard it as
folklore.

**Searches.** The reviewers made several dozen web searches in total across the results
(for a resolution of the questions of [IKK]; for an oracle with a one-way function and
NEXP ⊆ P/poly in any frame; for the statements of Corollary I and Theorem TPB′) and found no
prior statement. Lists of papers citing [IKK] that were available were incomplete, and
Kolokolova's 2017 survey "Complexity barriers as independence" could not be consulted. This is
absence of evidence only, and "not found" is not "new".

## 11. Review status and limitations

**No part of this paper has been peer reviewed, and nothing is machine-checked.** All checking
so far is automated review, of three kinds: *adversarial review* = a hostile pass that tries to
break the result; *text-only review* = a pass that is given only the text and re-derives the
proofs; *second-reviewer read* = a read-only pass by a second automated reviewer, built
differently from the first two. Second-reviewer reads have found errors that the other two kinds
had passed, and some of their quotations of the texts were inaccurate; no kind of read is a
certificate. **An outside expert read is needed before any result is claimed.**

| result | adversarial review | text-only review | second-reviewer read | conditional on / not covered |
|---|---|---|---|---|
| Theorem I₀, Theorem I, Cor. Z | confirmed (via the disjointness route) | no error found | confirmed, minor findings | the encoding facts; Lemma C⁺ as replacement was confirmed in the review of Theorem E |
| Theorem N | two separate passes, no break | pass | repairs to the machine model, applied | the encoding facts |
| Lemma C⁺, Lemma HP, Theorem E | confirmed, six attacks failed | pass, re-derived | repairable; findings applied. A second read: repairable, the theorems stand; its findings on side remarks (among them the MA sentence corrected in §7.3) adjudicated and applied; the text after that is unreviewed | the encoding facts; the ℓ^{log ℓ} variant unverified |
| Theorem R, Prop. L, Lemma M, Theorem TPB′ | confirmed | pass, re-derived | repairable; no fatal error; findings applied. A second read refuted the polynomial-budget lemma independently, with the same machine | Theorem R on Lemma HP and Fact S |
| Theorem T | confirmed, conditional | pass, same conditions | as above | Lemma HP, Lemma C⁺, Lemma P, the encoding facts |
| Lemma C⁺⁺, Cor. I, Theorem E′, Theorem U | confirmed, conditional; no attack | pass, re-derived (did not re-derive HP, M, TPB′ in depth) | confirmed, minor findings | everything Theorem T is conditional on, plus Lemma C⁺⁺; general τ in E′ by the text-only review's derivation only; the pair transfer for U is Theorem W |
| Theorem W | a sound corollary of Theorem U; nothing refuted; six repairs of wording and bookkeeping, applied; own numerical check of the interpolation | pass, with two repairs (the sourcing of [AW], Thm 8.4; a quantifier in (ii)), applied; re-derived the transfer and the Thm 3.17 check | none | everything Theorem U is conditional on; d ≤ 6 is a crude count; the time 2^{n/4 − 1} is not claimed; the text after the text-only review's repairs is unreviewed |
| Theorem A | confirmed, including exponential security | pass | repairable; no fatal flaw; findings applied | retuned exponents unverified; one source step not checked |
| Theorem P | confirmed; relabelled as a retuning | pass, six minor findings | confirmed, minor findings | the text-only review's and the second-reviewer findings are adjudicated and applied, with no change of statement; the text after that is unreviewed |
| Theorem EX, Prop. OB | parts (b), (a-u) confirmed; first (a-n) refuted and repaired | pass on the repair | first version: repairable; repaired version: repairable, no fatal error; adjudicated by the author | a real-world one-way function; the status of the earlier unpublished plain construction; Lemma BF, the one-test frontier and the second proof of (a-u) are unreviewed; **the advice-length tightness is contested between the text-only review and a second-reviewer read** |

**Limitations.**

- *Barriers only.* The theorems say that certain statements cannot be proved by certain
  techniques. They give no evidence for or against one-way functions and no route to circuit
  lower bounds.
- *The trivial answer.* If one-way functions exist, the empty oracle answers the first question
  of [IKK]. Theorem I₀ is of interest only because it does not assume this.
- *Random oracles.* Existence is obtained with probability 1 over the construction. No
  complexity bound on the oracles is claimed.
- *Uniform adversaries.* Every one-way function here is secure against uniform probabilistic
  machines only, and wherever NP ⊆ P/poly holds it is broken by circuits, by design.
- *Frames.* Each barrier is for the frame named. The IKK results say nothing about affine
  relativization and conversely. The pair statements are failures at a pair, not
  "non-algebrization" of an implication.
- *Conditional chains.* Theorems T and U rest on a chain of lemmas (Section 5.6), each checked
  by automated review only; the review of each link took the earlier links as stated. An error in Lemma HP
  or Lemma P would bring down Theorems E, R, T and U together.
- *Unverified items*, collected: the key-length variants of Section 5.6; the retuned exponents
  of Section 6.3; the pair transfer for Theorems E, E′, T; the time 2^{n/4 − 1} in Theorem W;
  Lemma BF and what rests on it in Section 8; the expectation that the affine oracle
  breaks over ℤ; the sketches behind Proposition L's possible improvement; the assumption behind
  the tightness remark of Section 8; all novelty claims.
- *What to attack first.* (1) Lemma HP(2): the identity Q_z(σ) = ν(σ)·E[u·ṽ] and the change of
  base from p ⊕ K to q. (2) Lemma C⁺⁺, step 1, when π_w depends on w. (3) Lemma M, step 3, and
  the minimax step of Theorem TPB′: finiteness of both strategy sets, and that one λ serves all
  c-bit protocols. (4) The invariant of Section 5.4 and the claim that every row of F_n is an
  unrevealed coordinate at the bottom of Theorem U. (5) Lemma P's path count in the normal form,
  on which Theorem N's block case depends. (6) A uniform machine of time 2^{n/4} that inverts f
  from the keys of levels up to n^{1/k}. (7) (W), on which Theorem I and all the reach arguments
  depend. (8) Any theorem of RCT + ACT∗ that contradicts a collapse together with one-wayness.
  (9) Theorem W: the cost of one extension query, the homomorphism argument in characteristic 2
  with r > 1, and whether D^Ã = D^A is all that the closure remark needs. (10) Lemma BF and the
  contested tightness claim of Section 8.

## References

Bibliographic details were not re-opened in preparing this merged draft. Entries without a mark
are carried over from the two earlier papers in this directory, whose reference lists were
checked at source by a reviewer, or were read at source (in the version stated) by the author or a reviewer.
Entries marked [verify] were not confirmed by anyone, or only their existence was confirmed by a
search.

- [AB] B. Aydınlıoğlu, E. Bach. Affine relativization: unifying the algebrization and
  relativization barriers. ACM Transactions on Computation Theory 10(1), Article 1, pp. 1–67,
  2018. DOI 10.1145/3170704. Read: ECCC TR16-040, revision 3; the journal text was not opened.
- [AIV] S. Arora, R. Impagliazzo, U. Vazirani. Relativizing versus nonrelativizing techniques:
  the role of local checkability. Manuscript, 1992.
- [AW] S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. ACM
  Transactions on Computation Theory 1(1), Article 2, pp. 1–54, 2009. DOI 10.1145/1490270.1490272.
  Preliminary versions: STOC 2008, pp. 731–740; ECCC TR08-005. Read: the authors' later version
  (PDF dated 23 May 2008), in which every item cited here was read; the first posted ECCC
  version (8 February 2008) was read by a reviewer, for Thm 8.4. The journal text was not
  opened; that its Thm 8.4 has the oracle form is taken from [IKK], footnote 5.
- [BR] M. Bellare, P. Rogaway. The security of triple encryption and a framework for code-based
  game-playing proofs. EUROCRYPT 2006. [verify]
- [BFT] H. Buhrman, L. Fortnow, T. Thierauf. Nonrelativizing separations. IEEE Conference on
  Computational Complexity, 1998. [verify]
- [CCS] M. Chen, A. Chiesa, N. Spooner. On succinct non-interactive arguments in relativized
  worlds. EUROCRYPT 2022, LNCS 13276, pp. 336–366. DOI 10.1007/978-3-031-07085-3_12. Cryptology
  ePrint Archive 2022/383.
- [CDGS] S. Coretti, Y. Dodis, S. Guo, J. Steinberger. Random oracles and non-uniformity.
  EUROCRYPT 2018. [verify]
- [CHM] D. Chawin, I. Haitner, N. Mazor. Lower bounds on the time/memory tradeoff of function
  inversion. TCC 2020. arXiv:2105.00761 (v4 read in part). [verify: proceedings details]
- [CHR] L. Chen, Y. Hu, H. Ren. New algebrization barriers to circuit lower bounds via
  communication complexity of Missing-String. ITCS 2026, LIPIcs vol. 362, 37:1–37:20.
  DOI 10.4230/LIPIcs.ITCS.2026.37. arXiv:2511.14038 (version read); ECCC TR25-184.
- [CL] A. Chiesa, S. Liu. On the impossibility of probabilistic proofs in relativized worlds.
  ITCS 2020, LIPIcs vol. 151, 57:1–57:30. DOI 10.4230/LIPIcs.ITCS.2020.57.
- [DTT] A. De, L. Trevisan, M. Tulsiani. Time space tradeoffs for attacks against one-way
  functions and PRGs. CRYPTO 2010, pp. 649–665. ECCC TR09-113. [verify: existence confirmed by
  search only]
- [F] L. Fortnow. The role of relativization in complexity theory. Bulletin of the EATCS 52,
  pp. 229–244, 1994.
- [F01] L. Fortnow. Comparing notions of full derandomization. IEEE Conference on Computational
  Complexity, 2001. [verify]
- [GLMWZ] M. Göös, S. Lovett, R. Meka, T. Watson, D. Zuckerman. Rectangles are nonnegative
  juntas. SIAM Journal on Computing, 2016. [verify]
- [GMW] O. Goldreich, S. Micali, A. Wigderson. Proofs that yield nothing but their validity or
  all languages in NP have zero-knowledge proof systems. Journal of the ACM 38(3), pp. 690–728,
  1991.
- [H] H. Heller. On relativized exponential and probabilistic complexity classes. Information and
  Control 71(3), pp. 231–243, 1986. Not opened.
- [HLR] S. Hirahara, Z. Lu, H. Ren. Bounded relativization and barriers. ECCC TR23-070. [verify:
  title and venue; only passages on [IKK] were read]
- [HW] J. Håstad, A. Wigderson. The randomized communication complexity of set disjointness.
  Theory of Computing 3, 2007. [verify]
- [IKK] R. Impagliazzo, V. Kabanets, A. Kolokolova. An axiomatic approach to algebrization. STOC
  2009, pp. 695–704. Longer version (manuscript dated 21 January 2009): Dagstuhl Seminar
  Proceedings 09421, pp. 1–19, 2010, DOI 10.4230/DagSemProc.09421.3.
- [IKW] R. Impagliazzo, V. Kabanets, A. Wigderson. In search of an easy witness: exponential time
  vs. probabilistic polynomial time. Journal of Computer and System Sciences 65(4), 2002.
  [verify]
- [IR] R. Impagliazzo, S. Rudich. Limits on the provable consequences of one-way permutations.
  STOC 1989, pp. 44–61.
- [L] S. Lovett. Communication is bounded by root of rank. arXiv:1306.1877. [verify]
- [R] A. A. Razborov. On the distributional complexity of disjointness. Theoretical Computer
  Science 106(2), pp. 385–390, 1992.
- [U] D. Unruh. Random oracles and auxiliary input. CRYPTO 2007. [verify]
- [VZ] S. Vadhan, C. J. Zheng. A uniform min-max theorem with applications in cryptography.
  CRYPTO 2013. [verify]
- [W] C. B. Wilson. Relativized circuit complexity. Journal of Computer and System Sciences
  31(2), pp. 169–181, 1985. Not opened.
