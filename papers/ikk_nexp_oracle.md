# An oracle consistent with arithmetic checkability relative to which NEXP has polynomial-size circuits

[author]

> This earlier paper is consolidated into [One-way functions and NEXP ⊆ P/poly in algebrizing worlds](owf_nexp_algebrization.md), where its Theorem 1 is Theorem N; statements below about what is open are as of this draft.

Draft of 26 November 2026. This manuscript has not been peer reviewed. The proofs are paper proofs;
nothing here is machine-checked. It has been checked by automated review only: two adversarial
passes and one separate re-derivation, none of which found an error. Automated reviewers are not
independent of the drafting process and can share its blind spots, and the result is a one-page
answer to a question stated as open in 2009. **A
read by an outside expert is needed before the result is claimed.**

## Abstract

Impagliazzo, Kabanets and Kolokolova (STOC 2009) gave an axiomatic account of algebrization: a
statement is algebrizing if it holds relative to every oracle consistent with their Arithmetic
Checkability axiom ACT. They write that they "do not know how to construct an ACT-consistent oracle
O so that NEXP^O ⊆ P^O/poly", and likewise for EXP^O ⊆ P^O/poly; they prove the first only when the
NEXP machine is restricted to oracle queries of polynomial length.

We construct such an oracle with no restriction on query length. It is the disjoint union A of the
Fortnow self-algebrizing encodings of two languages L_1, L_2, so it is consistent with the strong
axiom ACT∗. Relative to A, NTIME(2^n) has linear-size circuits with two oracle gates, and
NEXP = BPP. So neither NEXP ⊄ P/poly nor EXP ⊄ P/poly nor EXP ≠ BPP is provable from arithmetic
checkability.

The proof uses known tools. A query algorithm with oracle A is a two-party protocol on (L_1, L_2)
([IKK], after Aaronson and Wigderson). We run Wilson's force-or-not construction on rectangles of
pairs (L_1, L_2) instead of on oracle bits, and we store each answer as the XOR of one bit of L_1
and one bit of L_2. That an XOR-shared answer can be written inside any large rectangle is, in
substance, a lemma of Chen, Hu and Ren (ITCS 2026) on the XOR-Missing-String problem, who use it
for algebrization barriers in the sense of Aaronson and Wigderson. Aydınlıoğlu and Bach (2018)
already have NEXP ⊂ P/poly at an affine oracle, in a framework they state is not known to imply or
be implied by that of [IKK]. What is new here is the result at a model of [IKK]'s theory, and, in
the pair sense of Aaronson and Wigderson, an integer extension and a proof by communication.

The results are barriers. They are not a route to circuit lower bounds or to P ≠ NP.

## 1. Introduction

### 1.1 The framework

Aaronson and Wigderson [AW] introduced algebrization: a proof technique algebrizes if it still
works when one side of a statement has access to a low-degree extension Ã of the oracle A. Among
their results is that NEXP ⊄ P/poly cannot be proved by algebrizing techniques ([AW], Theorem 5.6):
"There exist A, Ã such that NTIME^Ã(2^n) ⊂ SIZE^A(n)", whence NEXP^Ã ⊂ P^A/poly by padding. In
their construction Ã is a multiquadratic extension over finite fields, built by fixing points
directly; the machine sees Ã and the circuit sees only A.

Impagliazzo, Kabanets and Kolokolova [IKK] recast algebrization model-theoretically. The base
theory is RCT of Arora, Impagliazzo and Vazirani [AIV], whose standard models are exactly the
classes P^O. To it they add an axiom of Arithmetic Checkability, in a weak form ACT and a strong
form ACT∗ (Section 2.2). In their words, "a complexity statement is algebrizing if it holds for all
oracles that satisfy the new Arithmetic Checkability axiom" ([IKK], §2). The provable consequences
of the resulting theories are closed under deduction, which the pair notion of [AW] is not known to
be. An oracle of this framework is a single language, given to both sides of every statement, whose
algebraic structure is computable from the language itself.

### 1.2 The question

[IKK] re-prove most of the non-algebrization results of [AW] in their framework, with one stated
exception. At the end of their Section 4:

> "We conclude this section by pointing out that although we are able to re-prove most of the
> results from [AW08a] for our notion of algebrization, we do not know how to construct an
> ACT-consistent oracle O so that NEXP^O ⊆ P^O/poly. We state the following much weaker result for
> the case where oracle access is restricted to polynomial-length queries only; however, such a
> restriction is very unsatisfactory, and it would be interesting to remove it."

The weaker result is their Theorem 4.10: "There is an oracle A consistent with ACT∗ such that
NEXP^{A[poly]} ⊆ P^A/poly", proved by encoding Wilson's oracle [W]. And in their conclusions:

> "However, we do not have some of the results they could prove for their notion of algebrization;
> e.g., we do not know how to get an oracle O consistent with ACT so that EXP^O ⊆ P^O/poly
> (although we do have this inclusion infinitely often.)"

(Quotations are from the Dagstuhl version of [IKK].) Aydınlıoğlu and Bach [AB] record the same gap:
in their comparison table the entry for [IKK] under NEXP ⊄ P/poly is a question mark, and they
write that the NEXP versus P/poly problem "is representative of a host of other open problems whose
provability is unknown in IKK's framework".

### 1.3 Results

**Theorem 1.** There are languages L_1, L_2 such that, for A_i the Fortnow encoding of L_i and
A = A_1 + A_2:

1. A is consistent with ACT∗, hence with ACT.
2. NTIME^A(2^n) ⊆ SIZE^A(O(n)), by circuits with two oracle gates. Hence NEXP^A ⊆ P^A/poly. The
   oracle queries of the NTIME machines are unrestricted in length.
3. NEXP^A = BPP^A.

The bound O(n) in item 2 assumes a pairing function of linear length (Section 2.3); for an
arbitrary pairing the size is polynomial. Nothing else depends on this.

**Corollary 2.** None of the following is provable in RCT + ACT∗, in the model-theoretic sense of
[IKK]: NEXP ⊄ P/poly; EXP ⊄ P/poly; EXP ≠ BPP; NEXP ≠ BPP; the existence of a one-way function.

Relative to A one also has P ≠ NP and NEXP = coNEXP (Section 5).

**Corollary 3.** Let Â be the canonical multilinear extension of A over ℤ. Then Â is computable in
polynomial time from A, and NTIME^Â(2^n) ⊆ SIZE^A(O(n)) with Â or A given to either side. The same
holds for the canonical multilinear extension over every finite field.

### 1.4 What is new and what is not

- **Not new: the ingredients.** The union of two Fortnow encodings and the two-player simulation
  are [IKK], §4. The force-or-not rule for nondeterministic machines is Wilson's [W]. The closeness
  of two dense sets is the standard blowing-up consequence of Harper's and McDiarmid's inequalities.
- **Not new: XOR sharing inside rectangles.** Chen, Hu and Ren [CHR] study the problem
  XOR-Missing-String and prove algebrization barriers in the sense of [AW] from communication lower
  bounds for it, reading "our oracles as the concatenation of Alice's and Bob's inputs". Their
  Lemma 1.9 (informal version of their Lemma 3.2) states: "For every large enough rectangle
  R = X × Y and every answer s, there is a large enough subrectangle R′ = X′ × Y′ (X′ ⊆ X and
  Y′ ⊆ Y) such that s is a wrong answer for the XOR-Missing-String problem on every input
  (X, Y) ∈ R′." Our Corollary 6 is this statement in substance, for one column at a time. They also
  remark that their rectangle-shrinking strategy "is very similar to the proof of
  NEXP^Ã ⊂ P^A/poly by [AW09]". Their theorems concern BPE (all lengths) and PostBPE (infinitely
  often) with multilinear extensions in the pair sense; they do not treat models of [IKK], and
  they have no statement for NEXP.
- **Not new: NEXP ⊂ P/poly with the extension on both sides.** [AB], Theorem 53: "NEXP ⊄ P/poly
  does not hold relative to every affine oracle." An affine oracle is the multilinear extension of
  a language over all fields GF(2^k), given to both sides. That this does not settle the question
  of [IKK] is their own statement: "Whether our definitions imply IKK's or Fortnow's, or vice
  versa, is not clear; we do not know if algebrizing in one sense can be shown to imply the other."
  The axiom of [IKK] is over ℤ; affine oracles are over characteristic 2.
- **New (if correct).** Theorem 1 itself: the collapse at an ACT∗-consistent language, with
  unrestricted queries. In the pair sense, Corollary 3 adds to [AW] Theorem 5.6 and [AB]
  Theorem 53 an extension over ℤ and a proof by communication; [AW] write that they "do not know
  how to use communication complexity to construct A, Ã such that NEXP^Ã ⊂ P^A/poly". Here "by
  communication" means a direct argument on the rectangles of a two-party protocol; it does not
  go through the transfer of [AW] from a known communication lower bound, and whether it is what
  [AW] had in mind is our reading.

### 1.5 Why polynomial-length queries were needed, and what replaces Wilson's argument

The proof of [IKK], Theorem 4.10 is the chain NEXP^{A[poly]} ⊆ NEXP^{PSPACE^L[poly]} ⊆
NEXP^{L[poly]} ⊆ P^L/poly ⊆ P^A/poly, for A the encoding of Wilson's L. Its first step uses
A ∈ PSPACE^L: a query of length s is answered in space polynomial in s. For s exponential in the
input length this costs exponential space, and Wilson's oracle says nothing about that.

The difficulty is structural. Wilson's argument freezes the few oracle bits that a computation
reads and writes its answer on untouched strings. In a Fortnow encoding, a long query returns a bit
of the value, at a non-Boolean point, of the multilinear extension of the encoding at a shorter
length. That value depends on every bit of the encoded language below. Nothing is untouched.
[AB] describe the same difficulty for affine oracles: such an oracle "is less 'dense' in its
information content then an arbitrary oracle" (sic). Moreover, in a single encoding a machine can count, with short queries, how many
entries of its own answer column are 1 (the integer extension gives exact subcube counts), and
refuse to accept unless that count is small; so "write the answer wherever possible" fails.

Two changes remove the difficulty.

1. *Freeze rectangles.* Relative to A_1 + A_2 a computation of T steps is a protocol of T bits
   between Alice, who holds L_1, and Bob, who holds L_2. Its transcript is a rectangle of pairs
   (L_1, L_2). Restricting to that rectangle fixes the computation, as freezing bits does.
2. *Share the answer.* The answer for an input q is stored as L_1(z, q) ⊕ L_2(z, q). Writing it
   means finding a point on each side whose columns differ in a prescribed pattern. Two sets of
   measure 2^{-D} in {0,1}^M lie within Hamming distance O(√(DM)), so this succeeds on all but
   O(√(DM)) rows z.

A necessary feature of any such oracle: P^O ≠ PSPACE^O. (If PSPACE^O = P^O then
EXPSPACE^O = EXP^O by padding, and EXPSPACE^O ⊄ P^O/poly by counting; this is the argument of
[IKK], Theorem 4.1(2).) So the encoding of a PSPACE-complete language cannot work, and a union of
two encodings, where P ≠ NP by communication, is the natural candidate.

## 2. Preliminaries

### 2.1 Machines and classes

All oracles are languages. A_1 + A_2 denotes the disjoint union. A nondeterministic oracle machine
with clock T makes at most T steps on every path; each step makes at most one binary
nondeterministic choice or receives one oracle answer, never both (a normal form: a machine with
wider branching is converted with a slowdown by a constant depending on the machine only).
Queries may have any length up to T. NTIME^A(t),
NEXP^A, BPP^A and SIZE^A(s) (oracle circuits, size counted with the fan-in of oracle gates) are as
usual.

### 2.2 The axioms of [IKK]

Theorem numbers are those of the Dagstuhl version of [IKK].

- **Polynomial family (Def. 2.1).** A sequence of polynomials f_n: ℤ^n → ℤ of total degree
  n^{O(1)}. It is polynomial-time computable if (n, y_1, …, y_n) ↦ f_n(y_1, …, y_n) is in FP.
- **ALG-PF∗.** L ∈ ALG-PF∗ iff there are a polynomial-time computable polynomial family {f_n}, a
  polynomial m(n) and a polynomial-time witness function g with f(x, g(x)) = 1 if x ∈ L,
  f(x, g(x)) = 0 if x ∉ L, and f(x, y) = 0 for every Boolean y ≠ g(x).
- **ACT∗ (strong axiom).** P = ALG-PF∗. A is *consistent with ACT∗* if P^A = ALG-PF∗^A. The weak
  axiom ACT is NP = ALG-PF (the same without g, with "≠ 0" for acceptance).
- **Self-algebrizing.** A is self-algebrizing if there is a polynomial family Ã in P^A that
  extends A under projection.

Facts used.

- **(Thm 2.3(3))** Every self-algebrizing oracle is consistent with ACT∗ and with ACT.
- **(Thm 2.4, after Fortnow)** For every language L there is a self-algebrizing A with L ∈ P^A and
  A ∈ PSPACE^L. [IKK] give two constructions: Fortnow's (Section 2.3), and "any
  PSPACE^L-complete language (e.g., the TQBF^L language)".
- **(Lemma 4.3)** If A_0 and A_1 are consistent with ACT∗, so is A_0 + A_1.
- **(The two-player simulation, §4)** "any algorithm with such an oracle can be simulated by two
  players, Alice and Bob, where Alice knows L_1 and Bob knows L_2. The overall communication
  complexity of the resulting protocol is exactly the number of oracle queries." And: "we actually
  won't even need any upper bound on the complexity of A_i." The owner of a query answers with one
  bit, whatever the length of the query. [IKK] apply this to arbitrary L_1, L_2.

### 2.3 Fortnow's encoding

Fix an injective pairing with |⟨y_1, …, y_k⟩| > |y_1| + … + |y_k|. Given L, the encoding A is
built in stages ([F], §5.3; [IKK], proof of Thm 2.4). At stage n, let f_n be the unique multilinear
extension over ℤ of the slice of A at length n. Then ⟨0, b_1, …, b_n⟩ ∈ A iff b_1…b_n ∈ L;
⟨1, c⟩ ∈ A iff f_n(c) > 0; ⟨i+2, c⟩ ∈ A iff bit i of f_n(c) is 1, for integer tuples c.

The proof of Theorem 1 uses the encoding only through four properties:

- (E1) A_i is a function of L_i alone.
- (E2) Each bit A_i(w) depends on finitely many bits of L_i.
- (E3) L_i(b) = A_i(⟨0, b⟩): one query, of length O(|b|) if the pairing has linear length (and
  written by a circuit of size O(|b|) if the pairing is computable in linear size; both hold for
  bit-doubling with a separator).
- (E4) A_1 + A_2 is consistent with ACT∗, for all L_1, L_2 (Thm 2.4, Thm 2.3(3), Lemma 4.3).

The alternative encoding A_i := TQBF^{L_i} has the same four properties (with a formula of length
O(|b|) in place of ⟨0, b⟩ in (E3); an arbitrary PSPACE^{L_i}-complete language gives (E3) only with
a query of polynomial length, hence polynomial-size circuits in item 2), so the theorem does not depend on which construction of [IKK], Thm 2.4 is used.
Corollary 3 uses Fortnow's.

### 2.4 Two dense sets are close

**Lemma 4.** If U, V ⊆ {0,1}^M have uniform measure at least α > 0, there are u ∈ U and v ∈ V at
Hamming distance less than √(2M ln(1/α)) + 1.

*Proof.* Let d(w) be the Hamming distance from w to U. It is 1-Lipschitz, so by McDiarmid's
inequality Pr[d ≤ E d − t] ≤ e^{-2t²/M} and Pr[d ≥ E d + t] ≤ e^{-2t²/M}. From
α ≤ Pr[d = 0] ≤ e^{-2(E d)²/M} we get E d ≤ t₀ := √(M ln(1/α)/2). If every point of V had
d ≥ 2t₀ + 1, then the measure of V would be at most e^{-2(t₀+1)²/M} < α. ∎

## 3. Two lemmas on rectangles

Let m(ℓ) := 6ℓ + 8. The languages L_1, L_2 will contain only strings 1·z·q with |z| = m(|q|) and
|q| ≥ 3. Call
(z, q) a *cell*, z a *row*, q a *column*, and |q| the *level*. Let Ω := {0,1}^{cells} with the
uniform product measure μ. A point x ∈ Ω is a choice of L_1, a point y ∈ Ω a choice of L_2, and
A_1[x], A_2[y] are their encodings. A *cylinder* is the set of points with prescribed values on
finitely many columns; measures of subsets of a cylinder are taken relative to it.

**Lemma 5 (plant or block).** Let X, Y ⊆ Ω have positive measure, and let N be a nondeterministic
oracle machine with clock T, run on an input q. Then there are X′ ⊆ X, Y′ ⊆ Y and a bit a such
that

- μ(X′) ≥ 2^{-(T+2)} μ(X) and μ(Y′) ≥ 2^{-(T+2)} μ(Y);
- for all x ∈ X′ and y ∈ Y′: N with oracle A_1[x] + A_2[y] accepts q iff a = 1;
- X′ is the intersection of X with a set that depends on finitely many coordinates, and likewise
  Y′.

*Proof.* A *path* is the interleaved string of nondeterministic choices and oracle answers of an
accepting run of N on q. Each step contributes at most one bit, so the paths are leaves of a
binary tree of depth at most T: there are at most 2^T of them. A path p determines its queries.
Let X_p be the set of x ∈ X for which A_1[x] gives the answers that p prescribes on its queries to
A_1, and define Y_p likewise. By (E1), for x ∈ X and y ∈ Y the machine accepts at (x, y) iff
x ∈ X_p and y ∈ Y_p for some path p. Put θ := 2^{-(T+2)}.

*Plant.* If some p has μ(X_p) ≥ θμ(X) and μ(Y_p) ≥ θμ(Y), let X′ := X_p, Y′ := Y_p, a := 1.

*Block.* Otherwise every path is small on at least one side. Let X′ be X minus the union of the
X_p with μ(X_p) < θμ(X), and Y′ likewise. Each union has measure at most 2^T·θ·μ = μ/4. For every
path p, X_p ∩ X′ = ∅ or Y_p ∩ Y′ = ∅. So no path accepts on X′ × Y′; let a := 0.

Finite dependence is (E2). ∎

**Corollary 6 (coding step; cf. [CHR], Lemma 1.9).** Let X and Y each have relative measure at
least 2^{-D} in a cylinder, the two cylinders being over the same set of fixed columns. Let Col be
a column of M cells that is free in both, and let a be a bit. Then there are b_X, b_Y ∈ {0,1}^{Col}
such that

- X ∩ {x|Col = b_X} and Y ∩ {y|Col = b_Y} have relative measure at least 2^{-(D+1)} in the smaller
  cylinders;
- b_X(z) ⊕ b_Y(z) = a for all but fewer than √(2 ln 2 · M (D+1)) + 1 rows z.

*Proof.* Let G_X be the set of b ∈ {0,1}^{Col} whose fiber in X has relative measure at least
μ(X)/2. By averaging, G_X has measure at least μ(X)/2 ≥ 2^{-(D+1)}. The same holds for G_Y. Apply
Lemma 4 to G_X and to G_Y ⊕ a^M. ∎

## 4. Proof of Theorem 1

**The complete language.** K^A is the set of q = ⟨M, x⟩ such that the nondeterministic oracle
machine M with oracle A accepts x within 2^{|q|} steps. Every language in NTIME^A(c·2^n) reduces to
K^A by x ↦ q_x = ⟨M, x⟩ padded to length n + O(1).

**Construction.** The state is a pair of sets X, Y ⊆ Ω, each inside a cylinder that fixes every
column processed so far, each of relative measure at least 2^{-D}. Initially X = Y = Ω and D = 0.
Process the levels ℓ = 3, 4, …, and within a level the columns q ∈ {0,1}^ℓ in order. At stage q,
with T = 2^ℓ:

1. Apply Lemma 5 to the machine and input named by q. This gives X′, Y′ and a bit a_q, and D grows
   by at most T + 2. If q names no machine in the normal form of Section 2.1, let a_q := 0 and
   leave X, Y unchanged.
2. Apply Corollary 6 to column q with a = a_q, and fix both columns. D grows by 1. A row z with
   b_X(z) ⊕ b_Y(z) ≠ a_q is *spoiled at q*.

**The limit.** The successive sets X are nested and non-empty, and each is cut out of its
predecessor by a condition on finitely many coordinates. So they are closed in the compact space
Ω, and their intersection contains a point x*. Likewise y*. Let L_1 := x*, L_2 := y*.

**Item 1.** This is (E4).

**The code is correct.** The pair (x*, y*) lies in X′ × Y′ of every stage, so K^A(q) = a_q for
every q of level at least 3. Both columns of q were fixed at stage q, so
L_1(z, q) ⊕ L_2(z, q) = a_q for every row z not spoiled at q.

**The count.** Before step 2 of any stage of level ℓ ≥ 3,

  D + 1 ≤ Σ_{ℓ′<ℓ} 2^{ℓ′}(2^{ℓ′} + 3) + 2^ℓ(2^ℓ + 3) + 1 ≤ (4/3)·4^ℓ + 6·2^ℓ + 1 ≤ 4^{ℓ+1}.

With M = 2^{m(ℓ)}, fewer than √(2 ln 2 · M · 4^{ℓ+1}) + 1 ≤ 2^{m/2+ℓ+2} rows are spoiled at q. Over
the 2^ℓ columns of the level, fewer than 2^{m/2+2ℓ+2} = 2^{5ℓ+6} rows are spoiled, a fraction less
than 2^{-ℓ-2} of the 2^{6ℓ+8} rows.

**Item 2.** Fix for each level a row z_ℓ spoiled at no column of the level. For a language in
NTIME^A(2^n) and ℓ = |q_x|, the circuit holds z_ℓ, queries A_1 and A_2 at ⟨0, 1·z_ℓ·q_x⟩ by (E3),
and outputs the XOR. Levels below 3 are finite.

**Item 3.** The probabilistic machine draws the row z uniformly instead. It errs with probability
less than 2^{-ℓ-2}. So NEXP^A ⊆ BPP^A by padding, and BPP^A ⊆ NEXP^A always. ∎

**Remarks.**

- There is no hidden key: almost every row is a correct code. The collapse needs consistency, not
  secrecy. A machine that reads a row of its own column and outputs the complement of the coded bit
  simply spoils that row; Lemma 4 leaves room for this.
- The construction does not use recursion on length. A computation at level ℓ may depend on columns
  of every level below 2^ℓ, including its own; the rectangle records what it has learned.
- With one share instead of two, step 2 would need a point of G_X close to the single point a^M,
  and the column-counting machine of Section 1.5 keeps G_X far from it.

## 5. Consequences and consistency checks

**Proof of Corollary 2.** Items 2 and 3 of Theorem 1 give NEXP^A ⊆ P^A/poly, EXP^A ⊆ P^A/poly,
EXP^A = BPP^A and NEXP^A = BPP^A at a model of RCT + ACT∗. For the last claim: NP^A ⊆ BPP^A at
every input length, so a BPP^A machine finds a preimage of any polynomial-time computable function
bit by bit, and no function is one-way relative to A. ∎

**P ≠ NP relative to A.** If P^A = NP^A, the polynomial hierarchy relative to A collapses to P^A,
so BPP^A ⊆ P^A, and then EXP^A = BPP^A = P^A, against the time hierarchy theorem.

**Consistency with theorems of the theory.** If Theorem 1 contradicted a theorem of RCT + ACT∗,
its proof would be wrong. We found no contradiction.

- *MA_EXP ⊄ P/poly* ([IKK], Thm 3.2(1)) holds at A. So MA_EXP^A ⊄ NEXP^A. The construction does not
  extend to MA_EXP: to fix the acceptance probability of one witness one must fix a protocol of
  T·2^T bits, and the rows would have to be exponentially long.
- *PP ⊄ SIZE(n^k) and promise-MA ⊄ SIZE(n^k)* ([IKK], Thm 3.2(2), (3)). A PP^A machine of time n^j
  gets circuits of size O(n^j) from Theorem 1; no fixed k bounds every j.
- *Hierarchies.* NTIME^A(2^n) ⊆ BPTIME^A(O(n)) ⊆ DTIME^A(2^{cn}) with c > 1, which no hierarchy
  theorem forbids. By padding, the doubly exponential classes coincide with BPEXP^A and
  EXPSPACE^A, which are not in P^A/poly.
- *P ≠ PSPACE* is forced (Section 1.5) and holds: PSPACE^A = BPP^A ≠ P^A.

BPP = NEXP is open in the unrelativized world, and holds relative to an oracle of Heller [H]. The
oracle of Theorem 1 is a world of that kind at a model of arithmetic checkability.

## 6. Integer and finite-field extensions: proof of Corollary 3

The Fortnow encoding A_i stores the multilinear extension fⁱ_n of its own slice at length n, at all
integer points, through its sign and bit queries. The slice of A = A_1 + A_2 at length n+1 is
(b, x) ↦ A_{b+1}(x), and its unique multilinear extension over ℤ is
Â(b, x) = (1 − b)·f¹_n(x) + b·f²_n(x). So Â is computable in polynomial time from A, has
multidegree 1, and has values of polynomial size: it is an integer extension in the sense of
[AW], Def. 6.1. A machine with oracle Â is a machine with oracle A with polynomial overhead: a
query to Â of size s ≤ 2^n costs time poly(s). So NTIME^Â(2^n) ⊆ NTIME^A(2^{cn}) for a constant
c > 1, which reduces to K^A at a level cn + O(1) after padding, and Theorem 1 gives circuits of
size O(cn) = O(n). (An earlier draft said "level n + O(1)"; corrected after review.) For a finite
field GF(p^k), the canonical multilinear extension at a point c is obtained by lifting c to integer
polynomials in a formal variable t, evaluating Â at polynomially many integer points, interpolating
over ℚ, and reducing; so it too is computable in polynomial time from A. ∎

**Scope.** This is not a new mechanism: a Fortnow encoding contains its own integer extension by
design. With the extension over ℤ, Corollary 3 is the statement of [AW], Theorem 5.6 for a
multilinear extension computable from the oracle. [AB], Theorem 53 has the analogous statement
over GF(2^k) in the affine framework.

## 7. Related work

- **[AW].** Theorem 5.6 (NEXP), Theorem 5.7 (EXP^NP, after Wilson) and Theorem 5.8 (BPEXP) give
  pairs (A, Ã) with the class relative to Ã inside P^A/poly, with multiquadratic Ã; the proofs of
  the last two are omitted there. They note that they do not know a proof of the first by
  communication complexity.
- **[IKK].** The framework, the encodings, the two-player simulation, and the statement of the
  problem (Section 1.2). Their Theorem 4.10 is the polynomial-query case; their Corollary 4.9 gives
  EXP ⊂ io-P/poly at a union of two encodings.
- **[AB].** Affine relativization. Theorem 53 is the affine counterpart of Theorem 1. Their
  Figure 3 records NEXP ⊄ P/poly as unknown for [IKK]'s framework and for Fortnow's. We make no
  claim about Fortnow's framework [F]: the union A_1 + A_2 is self-algebrizing in the sense of
  [IKK], but we have not checked it against the definition in [F].
- **[CHR].** XOR-Missing-String and algebrization barriers by communication complexity, in the pair
  sense with multilinear extensions. Their Lemma 1.9 is our Corollary 6 in substance (Section 1.4).
  They treat BPE and PostBPE, not NEXP, and not models of [IKK].
- **[W], [H].** Wilson's oracle with EXP^NP ⊆ P/poly is the source of the force-or-not rule.
  Heller's oracle has BPP = NEXP. Neither is algebraic.

We searched for a resolution of the question of [IKK] and found none; [AB] (2018) and [CHR] (2026)
both treat it as open or do not address it. This is absence of evidence only. We did not open the
STOC text of [IKK] (the quotations are from the Dagstuhl version), the proceedings text of [CHR]
(we read the arXiv version), [F], [H] or [W].

## 8. Scope and limitations

- **Review status.** Automated review only (see the note under the title). An outside expert read
  is needed.
- **The pairing.** The linear size bound needs a pairing of linear length. The inclusions
  NEXP^A ⊆ P^A/poly and NEXP^A = BPP^A do not.
- **The machine model.** Lemma 5 counts paths for machines that make one choice or receive one
  answer per step. For a model with more bits per step, replace 2^{-(T+2)} by 2^{-(2T+4)}; the
  count of Section 4 still closes for ℓ ≥ 3.
- **No one-way function.** Relative to A there is none. Whether there is an ACT∗-consistent oracle
  with both a one-way function and NEXP ⊆ P/poly is open; it would need the correct rows to be
  hidden, which the present construction does not attempt.
- **EXP^NP.** Each NP query is one application of Lemma 5, so EXP^{NP} ⊆ P/poly at a similar oracle
  seems to follow with longer rows. We have not written this out.
- **Not covered.** Barriers other than arithmetic checkability and the pair notion of [AW] over ℤ
  and finite fields. In particular nothing is claimed for the affine framework of [AB] beyond what
  [AB] prove.

## References

- [AB] B. Aydınlıoğlu, E. Bach. Affine relativization: unifying the algebrization and
  relativization barriers. ACM Transactions on Computation Theory 10(1), Article 1, pp. 1–67, 2018.
  DOI 10.1145/3170704. Read: ECCC TR16-040, revision 3.
- [AIV] S. Arora, R. Impagliazzo, U. Vazirani. Relativizing versus nonrelativizing techniques: the
  role of local checkability. Manuscript, 1992.
- [AW] S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. ACM
  Transactions on Computation Theory 1(1), Article 2, pp. 1–54, 2009. DOI 10.1145/1490270.1490272.
  Preliminary versions: STOC 2008, pp. 731–740; ECCC TR08-005.
- [CHR] L. Chen, Y. Hu, H. Ren. New algebrization barriers to circuit lower bounds via
  communication complexity of Missing-String. ITCS 2026, LIPIcs vol. 362, 37:1–37:20.
  DOI 10.4230/LIPIcs.ITCS.2026.37. arXiv:2511.14038.
- [F] L. Fortnow. The role of relativization in complexity theory. Bulletin of the EATCS 52,
  pp. 229–244, 1994.
- [H] H. Heller. On relativized exponential and probabilistic complexity classes. Information and
  Control 71(3), pp. 231–243, 1986.
- [IKK] R. Impagliazzo, V. Kabanets, A. Kolokolova. An axiomatic approach to algebrization. STOC
  2009, pp. 695–704. Longer version (manuscript dated 21 January 2009): Dagstuhl Seminar Proceedings
  09421, pp. 1–19, 2010, DOI 10.4230/DagSemProc.09421.3.
- [W] C. B. Wilson. Relativized circuit complexity. Journal of Computer and System Sciences 31(2),
  pp. 169–181, 1985.
