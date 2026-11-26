# An oracle consistent with arithmetic checkability relative to which one-way functions exist

[author]

> This earlier paper is consolidated into [One-way functions and NEXP ⊆ P/poly in algebrizing worlds](owf_nexp_algebrization.md), where its Theorems 1 and 2 are Theorems I₀ and I; statements below about what is open are as of this draft.

Draft of 26 November 2026. This manuscript has not been peer reviewed. The proofs are paper proofs;
nothing here is machine-checked. It has been checked by automated review only; a read by an
outside expert is needed before the result is claimed.

## Abstract

Impagliazzo, Kabanets and Kolokolova (STOC 2009) gave an axiomatic account of algebrization: a
statement is algebrizing if it holds relative to every oracle consistent with their Arithmetic
Checkability axiom ACT. They asked whether there is an ACT-consistent oracle O relative to which
there is a one-way function in P^O secure against BPP^O.

We construct one, with no hypothesis. The oracle is the disjoint union of the Fortnow
self-algebrizing encodings of two independent random functions F¹ and F². It is consistent with the
strong axiom ACT∗ (hence with ACT), and with probability 1 the function f = F¹ ⊕ F² is one-way
against probabilistic oracle machines running in time 2^{n/4}. The proof uses only known tools: the
reduction of query algorithms to two-party protocols, due to Aaronson and Wigderson and used by
Impagliazzo, Kabanets and Kolokolova for pairs of self-algebrizing encodings, together with the
linear lower bound for unique disjointness.

Adding an XOR-shared, masked "lock" to the same oracle gives an ACT∗-consistent oracle A at which
the one-way function persists while NP^A ⊆ P^A/poly and every function in FP^A is invertible by
P^A/poly circuits. So "one-way functions exist ⇒ NP ⊄ P/poly" is not provable from arithmetic
checkability. The canonical multilinear extension of A over ℤ and over every finite field is
computable in polynomial time from A. So A with these extensions is an algebrizing pair in the
sense of Aaronson and Wigderson at which the same implication fails, whichever of the oracle and
its extension is given to each class. (Their notion is defined for inclusions and separations and
is not known to be closed under inference; we claim only the failure at a pair.)

If one-way functions exist, the empty oracle already answers the question. What is new is an
unconditional construction. The results are barriers; they are not a route to one-way functions or
to P ≠ NP.

## 1. Introduction

### 1.1 The framework

Aaronson and Wigderson [AW] introduced algebrization: a proof technique algebrizes if it still
works when one side of a statement has access to a low-degree extension Ã of the oracle A. Most
non-relativizing results based on arithmetization algebrize, and several open problems cannot be
settled by algebrizing techniques.

Impagliazzo, Kabanets and Kolokolova [IKK] recast this model-theoretically. The base theory is RCT
of Arora, Impagliazzo and Vazirani [AIV], whose standard models are exactly the classes P^O. To it
they add an axiom of Arithmetic Checkability, in a weak form ACT and a strong form ACT∗ (Section
2.2). In their words, "a complexity statement is algebrizing if it holds for all oracles that
satisfy the new Arithmetic Checkability axiom" ([IKK], §2). The resulting theories are closed under
deduction, which the pair notion of [AW] is not known to be. What they prove ([IKK], Thms 3.1–3.3):

- from ACT: IP = PSPACE (Thm 3.1); MA_EXP ⊄ P/poly (Thm 3.2(1)); and the
  Goldreich–Micali–Wigderson theorem [GMW] in the form "if there is a one-way function in P^O
  secure against BPP^O, then NP^O has zero-knowledge proofs" (Thm 3.3);
- from ACT∗: the fixed-polynomial circuit lower bounds for PP and promise-MA, and NEXP ⊆ MIP for
  polynomial-length queries (Thm 3.2(2)–(4)). [IKK] note that they do not know whether the weak
  axiom suffices for these.

The oracles of this paper are consistent with ACT∗, so they are models of both theories.

Independence results in this framework are proved by exhibiting an ACT-consistent oracle at which
the statement fails. The oracles used are *self-algebrizing* languages, built by a construction of
Fortnow [F]: every language L has an encoding A with L ∈ P^A that contains its own low-degree
extension ([IKK], Thm 2.4).

### 1.2 The question

Section 5 of the STOC 2009 version of [IKK] ends with a list of open questions. The first of that
closing list reads:

> "Is there an ACT-consistent oracle O relative to which there exist one-way functions in P^O
> secure against BPP^O?" ([IKK], STOC 2009 version, §5)

There is a trivial conditional answer. Arithmetization is a theorem, so the empty oracle is
consistent with ACT and ACT∗; if one-way functions exist, it is the required oracle. (That the
empty oracle is ACT-consistent is implicit in [IKK]: another question in the same list asks for
an "ACT-consistent (nonempty) oracle".) The same remark applies to their Theorem 3.3: it is
non-vacuous in the ACT frame if one-way functions exist.

We therefore read the question as asking whether such an oracle can be built **unconditionally**.
This is our reading; [IKK] do not comment on the conditional answer. The unconditional form
matters for barrier arguments. To show that a statement of the form "one-way functions exist ⇒ Φ"
is not provable from ACT, one needs a model in which a one-way function exists and Φ fails, and one
needs it without assuming what is to be discussed. A conditional model gives only a conditional
barrier.

### 1.3 Results

**Theorem 1.** For each n ≥ 1 let F¹_n, F²_n: {0,1}^n → {0,1}^{3n} be uniform and independent. Let
A⁰_i be the Fortnow encoding of the table of Fⁱ, and A⁰ = A⁰_1 + A⁰_2 their disjoint union. Then:

1. for every choice of F¹, F², the oracle A⁰ is consistent with ACT∗ (hence with ACT);
2. with probability 1, the function f = F¹ ⊕ F² ∈ FP^{A⁰} is one-way almost everywhere against
   probabilistic A⁰-oracle machines of time 2^{n/4}: every such machine inverts f on a uniform
   input of length n with probability less than 2^{-n/4}, for all sufficiently large n.

In particular there is an ACT∗-consistent oracle O with a one-way function in P^O secure against
BPP^O. No hypothesis is used.

**Theorem 2.** There is a distribution on languages A such that:

1. every A in the support is consistent with ACT∗;
2. with probability 1, a length-tripling f ∈ FP^A is one-way almost everywhere against
   probabilistic A-oracle machines of time 2^{n/4}, with success probability below 2^{-n/4};
3. for every A in the support, NP^A ⊆ AP^A ⊆ P^A/poly, by circuits that make two oracle queries
   (AP is alternating polynomial time);
4. for every A in the support, every g ∈ FP^A is inverted on its whole image by P^A/poly circuits.

**Corollary 3.** The following are not provable in RCT + ACT∗, in the model-theoretic sense of
[IKK]: "if a one-way function secure against probabilistic polynomial time exists, then
NP ⊄ P/poly" (also with "infinitely often" P/poly, and with PSPACE in place of NP); and "if a
one-way function secure against probabilistic polynomial time exists, then one secure against
polynomial-size circuits exists". Since the theory is closed under deduction, none of these
follows from any collection of its theorems.

**Corollary 4.** For A as in Theorem 2, the canonical multilinear extension of A over ℤ, and over
every finite field GF(p^k), is computable in polynomial time with oracle A. So A with these
extensions is an algebrizing pair in the sense of [AW] (their Def. 6.1 for ℤ, Def. 2.2 for finite
fields) at which the implications of Corollary 3 fail, whichever of the oracle and its extension is
given to each class. The security of f is then against time 2^{εn} for a small constant ε > 0.

### 1.4 The relativized baseline

The oracle A of Theorem 2 is a language. So Theorem 2 shows in particular that the implications of
Corollary 3 do not relativize. This part should not be regarded as new. We do not know a reference
that states an oracle with a uniformly secure one-way function and NP ⊆ P/poly, but both
ingredients are standard and combine directly:

- relative to a random oracle, a random function is one-way against query-bounded adversaries
  (Impagliazzo and Rudich [IR]);
- circuit collapses relative to an oracle are obtained by storing the answers of a solver in the
  oracle (Wilson [W]); placing the answers in a row indexed by a random key, among uniform rows,
  gives small circuits with the key as advice, while a machine making T queries finds the key row
  at level L with probability at most T·2^{-L}.

So an ordinary (non-algebraic) version of the lock of Section 5, with no sharing and no encoding,
is expected to give the relativized statement by query counting alone. We regard that as folklore
and do not claim it. A neighbouring relativized result on one-way functions is [AW], Thm 8.3, an
oracle relative to which a one-way function exists and NP does not have computational
zero-knowledge proofs.

What the algebraic frame adds is the following difficulty. The oracle must be consistent with
ACT∗, and the known way to achieve this is Fortnow's encoding, which hands the adversary the
integer values of low-degree extensions of the oracle. A single query to an extension can depend on
exponentially many bits of the encoded language (for instance, it can return an exact sum over a
subcube), so query counting against the encoded language does not apply directly. The proofs below
replace query counting by communication complexity between two shares.

### 1.5 What is new and what is not

No new technique is introduced.

- The simulation of an oracle algorithm by two players, each holding part of the oracle together
  with its extension, is due to Aaronson and Wigderson ([AW], §4.3, Thm 4.11). [IKK], §4 apply it
  to the disjoint union of two self-algebrizing encodings; in their words, "Similarly to [1], we
  prove these non-algebrization results by reduction to communication complexity" (their [1] is
  [AW]). The encoding and the disjoint union are from [F] and [IKK]. ACT∗-consistency of the
  oracles here is [IKK], Thm 2.3(3), Thm 2.4 and Lemma 4.3 and uses no property of the encoded
  languages.
- The closest prior statement is [IKK], Lemma 4.6. It takes two *random* languages L_1, L_2, their
  two self-algebrizing encodings A_1, A_2, and a distributional lower bound for disjointness
  ([BPSW], as cited there), and concludes NP^{A_1 + A_2} ⊄ io-SIZE(2^{n/4}). Theorem 1 is a short
  step from that argument: the hard instance is replaced by a planted one that can be sampled
  together with its solution (y = F¹(x) ⊕ F²(x) for a random x), so that the hard problem becomes
  the inversion of a function in FP^A, and the bound is applied to uniform probabilistic machines
  on average. Lemma 8 is the planted form of the disjointness bound that this needs.
- What goes beyond [IKK], §4 is therefore modest. In Theorem 1 it is the planted, samplable
  instance, obtained by XOR-sharing the values of the function between the two components. In
  Theorem 2 it is the lock: a solver table that is XOR-shared and masked in the same way, and the
  resulting collapse alongside the one-way function. Each share alone is uniformly random, so
  access to a single component, however powerful, is useless; recovering the secret is a two-party
  problem. XOR sharing across two oracle halves, in the [AW] frame and for circuit upper bounds,
  appears in Chen, Hu and Ren [CHR] (Section 8).
- That a random function remains cryptographically hard when a low-degree extension of it is given
  is known in a related setting: Chen, Chiesa and Spooner [CCS] prove collision resistance of
  low-degree encodings of a random oracle against query-bounded adversaries (Section 8). Their
  result is for field-valued functions with an extension over one large field; the canonical
  ℤ-extension of a Boolean function is not covered, and their argument does not transfer to
  Fortnow's encoding (Section 8). With that qualifier, the security half of Corollary 4, taken
  alone, is in the vein of known results. What Corollary 4 adds is that it holds at the oracle of
  Theorem 2, together with the collapse.
- The collapse in Theorem 2(3), taken alone, is already in [IKK]: PSPACE^A = P^A at an ACT∗ model
  (Thm 4.1(1)), and an ACT∗-consistent oracle with NEXP^{A[poly]} ⊆ P^A/poly (Thm 4.10). Neither
  says anything about one-way functions. What is new in Theorem 2 is the **conjunction** of items
  3 and 4 with item 2.
- Theorem 2(3) is a PSPACE-level statement. It does not address the problem, left open in [IKK],
  of an ACT-consistent oracle with NEXP^O ⊆ P^O/poly for unrestricted queries (Section 9).

**Search for an earlier answer.** We searched for the text of the question; went through lists of
papers citing [IKK] (the lists available to us were incomplete); and read [AB], [CHR], [AW], [CL]
and [CCS] for oracles with one-way functions in an algebraic frame. None answers the question of
Section 1.2. We were not able to consult Kolokolova's 2017 survey "Complexity barriers as
independence" to see whether it reports the status of the question. This is absence of evidence
only.

## 2. Preliminaries

### 2.1 Oracle machines and one-way functions

All oracles are languages. A + B denotes the disjoint union {0x : x ∈ A} ∪ {1x : x ∈ B}. A
*clocked* probabilistic oracle machine is one equipped with an explicit time bound; there are
countably many.

Let f ∈ FP^A map {0,1}^n to {0,1}^{3n} for every n. For a probabilistic oracle machine M let

  succ_n(M, A) = Pr[ f(M^A(f(x))) = f(x) ],

over uniform x ∈ {0,1}^n and the coins of M. The input of M has length 3n; throughout, time bounds
T(n) are measured in the preimage length n. We say f is *one-way almost everywhere against time
2^{n/4}* (relative to A) if for every probabilistic oracle machine M whose running time satisfies
T(n) ≤ 2^{n/4} for all sufficiently large n, there is n₀ with succ_n(M, A) < 2^{-n/4} for all
n ≥ n₀. Every polynomial time bound satisfies the condition on T. So such an f is "a one-way
function in P^A secure against BPP^A", the phrase used in [IKK] (which gives no formal definition).

### 2.2 The axioms of [IKK]

Theorem numbers are those of [IKK]; they are the same in the STOC 2009 and the Dagstuhl versions.

- **Polynomial family ([IKK], Def. 2.1).** A sequence of polynomials f_n: ℤ^n → ℤ of total degree
  n^{O(1)}. It is polynomial-time computable if (n, y_1, …, y_n) ↦ f_n(y_1, …, y_n) is in FP.
- **ALG-PF.** L ∈ ALG-PF iff there are a polynomial-time computable polynomial family {f_n} and a
  polynomial m(n) such that x ∈ L iff f_{n+m}(x, y) ≠ 0 for some y ∈ {0,1}^m.
- **ACT (weak axiom).** NP = ALG-PF. An oracle A is *consistent with ACT* if NP^A = ALG-PF^A.
- **ALG-PF∗.** As ALG-PF, with a polynomial-time witness function g: f(x, g(x)) = 1 if x ∈ L,
  f(x, g(x)) = 0 if x ∉ L, and f(x, y) = 0 for every Boolean y ≠ g(x).
- **ACT∗ (strong axiom).** P = ALG-PF∗. A is *consistent with ACT∗* if P^A = ALG-PF∗^A.
- **Self-algebrizing.** A is self-algebrizing if there is a polynomial family Ã in P^A that
  extends A under projection (A(x) = Ã_{n+1}(0, x) for Boolean x). The family may be any
  polynomial family of polynomial degree.

Facts used.

- **([IKK], Thm 2.3(3))** Every self-algebrizing oracle is consistent with ACT∗ and with ACT.
- **([IKK], Thm 2.4, after Fortnow)** For every language L there is a self-algebrizing A with
  L ∈ P^A and A ∈ PSPACE^L.
- **([IKK], Lemma 4.3)** If A_0 and A_1 are consistent with ACT∗, so is A_0 + A_1.
- **(The two-player simulation; [AW], §4.3, Thm 4.11, in the form of [IKK], §4)** Let A_1, A_2 be
  encodings of L_1, L_2. A query to A_1 + A_2 goes to A_1, which is a function of L_1 only, or to
  A_2, which is a function of L_2 only. So an algorithm with oracle A_1 + A_2 is simulated by Alice
  holding L_1 and Bob holding L_2, and the communication is the number of queries. No bound on the
  complexity of the A_i is needed.

Nothing else from [IKK] is used.

### 2.3 Fortnow's encoding

Fix a pairing with |⟨y_1, …, y_k⟩| > |y_1| + … + |y_k|, with each component coded by at least one
bit, and injective on the set of all tuples (so tuples of different arity have different codes).
Given L, the encoding A is built in stages ([F], §5.3; [IKK], proof of Thm 2.4). The slice of A at
length 1 is empty. At stage n, let f_n be the unique multilinear extension over ℤ of the slice of A
at length n. Then

- ⟨0, b_1, …, b_n⟩ ∈ A iff b_1…b_n ∈ L;
- ⟨1, c_1, …, c_n⟩ ∈ A iff f_n(c) > 0;
- ⟨i+2, c_1, …, c_n⟩ ∈ A iff bit i of f_n(c) is 1,

for all integer tuples c. No other strings are in A.

Neither [F] nor [IKK] says what "bit i" means when f_n(c) is negative. We fix a convention: the bits
are those of |f_n(c)|. Together with ⟨1, c⟩, which records whether f_n(c) > 0, they determine
f_n(c) (it is negative iff ⟨1, c⟩ ∉ A and some bit is 1). Since f_n is multilinear with values in {0,1} on the cube, |f_n(c)| ≤
∏_i (|c_i| + |c_i − 1|), so the number of bits is polynomial in the size of c. That A is
self-algebrizing is stated in [IKK] ("easy to see"). With our convention the witnessing family is
Ã_{n+1}(z, x) := f_n(x), which is in P^A by the sign and bit queries.

**Fact 5 (reduction).** b ∈ L iff ⟨0, b_1, …, b_n⟩ ∈ A. So L reduces to A by a polynomial-time
many-one reduction.

**Lemma 6 (locality).** For every N, the restriction of A to lengths ≤ N is a function of the
restriction of L to lengths ≤ N − 2.

*Proof.* A string added at stage n is a tuple of n+1 components, each of length at least 1, so its
length exceeds n+1. The pairing is injective across arities, so each string belongs to at most one
stage. Hence the slice of A at length N is determined by L at lengths ≤ N−2 and by A at lengths
≤ N−2. Induct on N. ∎

Lemma 6 is not a new reading of the construction: the diagonalization in [IKK] rests on it ("the
portions of the self-algebrizing encodings before the length n_{i+1} depend only on the portions of
L′₁ and L′₂ before the length n_i", proof of Lemma 4.8).

### 2.4 Unique disjointness

UDISJ_N is the promise problem in which Alice holds S ⊆ [N], Bob holds T ⊆ [N], |S ∩ T| ≤ 1, and
they must decide whether S ∩ T = ∅. Let R^pub_{1/3} denote public-coin randomized communication
complexity with error 1/3 on every promise input.

**Fact 7 (Razborov [R]).** There is a constant β > 0 with R^pub_{1/3}(UDISJ_N) ≥ βN for all N ≥ 1.

Razborov proves a linear lower bound on the distributional complexity of disjointness, for all
sufficiently small error ε > 0, under a distribution μ supported on pairs of ⌊N/4⌋-sets that are
disjoint (weight 3/4) or intersect in exactly one element (weight 1/4). An O(1)-fold majority vote
reduces error 1/3 to such an ε, and Yao's principle then gives a bound Ω(N) for large N. Razborov's
theorem is asymptotic and for sets of that size; instances of UDISJ_{N′} with N′ ≤ N embed in
UDISJ_N by padding, and for the finitely many small N the complexity is at least 1, so a single
β > 0 works for all N ≥ 1 after decreasing it. The constant β is the one obtained after these
steps. It cannot be read off the distributional bound at error 1/3, which is false for μ: the
constant answer "disjoint" errs with probability 1/4. The bound for general disjointness is due to
Kalyanasundaram and Schnitger [KS]; only the promise version is needed here.

## 3. A planted equal row is hidden from short protocols

**Setup.** There are N rows, each a string in {0,1}^m, m ≥ 1. Alice holds X = (X_k)_{k∈[N]} and Bob
holds Y = (Y_k)_{k∈[N]}.

- *Null distribution ν.* All 2N rows are uniform and independent.
- *Planted distribution π.* κ is uniform in [N]; X is uniform; Y_κ = X_κ; the other rows of Y are
  uniform and independent.

**Lemma 8.** Let Π be a deterministic protocol in which at most c bits are exchanged. Then the
total variation distance between the transcript of Π under π and under ν is at most
2·√(c / (βN)), with β as in Fact 7.

*Proof.* Let D be a test on transcripts with δ := Pr_π[D = 1] − Pr_ν[D = 1] > 0. We bound δ.

*Reduction.* Let (S, T) be an input of UDISJ_N. With public coins the players draw a uniform
permutation σ of [N] and uniform strings ρ_k ∈ {0,1}^m for k ∈ [N]. Alice sets X_{σ(k)} = ρ_k for
k ∈ S, and a private uniform string for k ∉ S. Bob sets Y_{σ(k)} = ρ_k for k ∈ T, and a private
uniform string for k ∉ T. (Private coins can be replaced by public ones.)

Row by row:
- k ∈ S ∩ T: X_{σ(k)} = Y_{σ(k)} = ρ_k, uniform;
- k ∈ S ∖ T, k ∈ T ∖ S, or k ∉ S ∪ T: the two strings are independent and uniform.

Rows are independent across k. So if S ∩ T = ∅ the pair (X, Y) has distribution ν exactly. If
S ∩ T = {k₀}, it has distribution π exactly, with planted index κ = σ(k₀), uniform and independent
of the rows.

*Amplification.* Let r = ⌈3/δ²⌉. The players run the reduction and Π independently r times and
answer "intersecting" iff the frequency of D = 1 exceeds the midpoint of Pr_π[D = 1] and
Pr_ν[D = 1]. By Hoeffding's inequality the error is at most exp(−2r(δ/2)²) = exp(−rδ²/2) ≤
e^{-3/2} < 1/3, on every promise input. This protocol exchanges at most r·c bits.

*Conclusion.* r·c ≥ βN. Since δ ≤ 1, r ≤ 3/δ² + 1 ≤ 4/δ². So δ ≤ 2√(c/(βN)). ∎

**Remarks.**
- *Shifted form.* Suppose Y_κ = X_κ ⊕ a for a string a ∈ {0,1}^m that is fixed in advance, so in
  particular known to Bob. Bob XORs a into every row first. This maps the shifted planted
  distribution to π and maps ν to ν. The same bound holds.
- *Public data.* If the protocol also depends on a string that is independent of (X, Y) and has the
  same distribution in both worlds, apply the lemma for each value of the string and average.
- *Tightness.* The square root is probably not needed. Braverman and Moitra [BM] prove that
  advantage ε for disjointness needs Ω(εN) bits, which would suggest a bound of order c/N. We have
  not verified that their result applies to the promise version and do not use it.

## 4. Proof of Theorem 1

### 4.1 The oracle

For i = 1, 2 let L⁰_i be the language that encodes the table of Fⁱ: under a fixed injective
encoding, the pair (x, j) with |x| = n and 1 ≤ j ≤ 3n is a string of length 4n+2, and it is in L⁰_i
iff bit j of Fⁱ_n(x) is 1. L⁰_i contains nothing else. Let A⁰_i be the Fortnow encoding of L⁰_i and
A⁰ = A⁰_1 + A⁰_2.

Put f(x) = F¹_n(x) ⊕ F²_n(x) for |x| = n. By Fact 5, f ∈ FP^{A⁰}, with 6n queries.

### 4.2 ACT∗-consistency

A⁰_1 and A⁰_2 are self-algebrizing ([IKK], Thm 2.4), hence consistent with ACT∗ ([IKK],
Thm 2.3(3)), hence so is A⁰_1 + A⁰_2 ([IKK], Lemma 4.3). This holds for every choice of F¹ and F².

### 4.3 One-wayness

Fix a clocked probabilistic machine M with running time T(n), and fix n large enough that
T := T(n) ≤ 2^{n/4}. Let x* be uniform in {0,1}^n and y = f(x*).

**Lemma 9.** E[succ_n(M, A⁰)] ≤ 2√((T + 3n + 1)/(β·2^n)) + 2^{-2n}, the expectation being over the
oracle.

*Proof.* Condition on Fⁱ_{n′} for all n′ ≠ n and on the coins of M. These are independent of
(F¹_n, F²_n, x*). Put

  X = F¹_n,  Y′(x) = F²_n(x) ⊕ y  (x ∈ {0,1}^n).

So X and Y′ are tables with N = 2^n rows of m = 3n bits, and Y′(x*) = X(x*).

*The joint distribution.* Given (X, x*), the map F²_n ↦ (y, (Y′(x))_{x ≠ x*}) is a bijection: y
determines F²_n(x*) = X(x*) ⊕ y, and then Y′(x) determines F²_n(x) for x ≠ x*. So y is uniform and
independent of (X, Y′, x*), and the rows of Y′ other than x* are uniform and independent. That is,
(X, Y′) has the planted distribution π with κ = x*, and y is an independent public string.

*The protocol.* The string y, the coins and the conditioned tables are public. Alice holds X, so
she knows L⁰_1 and therefore every bit of A⁰_1. Bob holds Y′ and y, so he knows F²_n = Y′ ⊕ y, L⁰_2
and every bit of A⁰_2. They simulate M on input y: each oracle query is determined by the
transcript so far, and its owner answers with one bit. This costs at most T bits. Let x̂ be the
output of M. Alice then sends X(x̂) (3n bits), and Bob sends the bit e = [X(x̂) = Y′(x̂)]. (If x̂ is
not a string of length n, e = 0.) The protocol exchanges at most T + 3n + 1 bits.

*Under π.* f(x̂) = y iff F¹_n(x̂) ⊕ F²_n(x̂) = y iff X(x̂) = Y′(x̂). So e = 1 exactly when M outputs a
preimage of y, and Pr_π[e = 1] is the success probability of M.

*Under ν.* With X, Y uniform and independent and y independent, e = 1 requires X(x) = Y(x) for some
x, which has probability at most 2^n · 2^{-3n} = 2^{-2n}.

*Lemma 8*, with y as public data, gives Pr_π[e = 1] ≤ Pr_ν[e = 1] + 2√((T + 3n + 1)/(β·2^n)). ∎

*Conclusion.* For all large n, T ≤ 2^{n/4} and Lemma 9 gives E[succ_n] ≤ c₀·2^{-3n/8} for a
constant c₀. By Markov's inequality, Pr[succ_n ≥ 2^{-n/4}] ≤ c₀·2^{-n/8}, which is summable in n.
By Borel–Cantelli, with probability 1 succ_n(M, A⁰) < 2^{-n/4} for all large n. There are countably
many clocked machines, so with probability 1 this holds for all of them. ∎

**Remarks.**
- The argument uses one fact about the oracle: every bit of A⁰ is a function of L⁰_1 alone or of
  L⁰_2 alone. The algebraic content of the encoding (integer values of the multilinear extensions
  of each share, exact sums over subcubes, and so on) is available to the adversary, and is charged
  one bit of communication per query like everything else.
- Sharing the *values* of the function is what makes this work. If instead the domain were split
  between the components, the component holding x* would determine f(x*), and the communication
  argument would say nothing. Whether the Fortnow encoding of a single random function is
  one-way against BPP is left open: we know neither an attack nor a proof (Section 8).
- Security against non-uniform adversaries at A⁰ is not claimed. The union over countably many
  machines does not give it.

## 5. The oracle of Theorem 2

The oracle of Theorem 2 adds to A⁰ a *lock*: a table whose rows are indexed by keys, with one
secret row that holds the answers of a solver for alternating computations relative to the oracle
itself. The lock is XOR-shared between the two components, and every row other than the key row is
uniform (the lock is *masked*: nothing marks the key row as valid).

**Randomness**, all independent:
- F¹_n, F²_n: {0,1}^n → {0,1}^{3n} uniform, for each n ≥ 1;
- key_L ∈ {0,1}^L uniform, for each L ≥ 1;
- T¹_L: {0,1}^L × {0,1}^L → {0,1} uniform, for each L ≥ 1;
- U_L of the same shape, uniform, for each L ≥ 1.

**Shares of the lock.** With the solver a_L: {0,1}^L → {0,1} defined below,
- T²_L(k, q) := U_L(k, q) for k ≠ key_L;
- T²_L(key_L, q) := T¹_L(key_L, q) ⊕ a_L(q).

So T¹_L ⊕ T²_L holds a_L in the key row and is uniform in every other row.

**Languages.** For i = 1, 2, the language L_i contains
- at length 4n+2: the bits of Fⁱ_n, as in Section 4.1;
- at length 2L+1: the string 1·k·q, for k, q ∈ {0,1}^L, iff Tⁱ_L(k, q) = 1;
- nothing else.

The two kinds of strings do not collide: 4n+2 is even and 2L+1 is odd.

**Oracle.** A_i is the Fortnow encoding of L_i, and A := A_1 + A_2.

**Solver.** For q = ⟨M, x, 1^t⟩ ∈ {0,1}^L with t < L, a_L(q) is the acceptance value of the
alternating oracle machine M on input x with oracle A, every computation path being cut off after
t steps. For malformed q, a_L(q) = 0.

**Lemma 10 (well-foundedness).** a_L is a function of L_1 and L_2 restricted to lengths < L. That
is, it depends only on the tables Fⁱ_n with 4n+2 < L and Tⁱ_{L′} with 2L′+1 < L.

*Proof.* A run of t < L steps queries A only at lengths ≤ t. A string of A of length ≤ t is a
string of some A_i of length ≤ t−1, and by Lemma 6 the restriction of A_i to these lengths is a
function of L_i at lengths ≤ t−3 < L. ∎

The table of level L sits at length 2L+1 > L. So the definition is a recursion on length: the
slices of L_1, L_2 at a given length are determined by the base randomness and by L_1, L_2 at
smaller lengths, and A is well defined. The keys enter only through the position of the planted
row.

**The one-way function.** f(x) := F¹_n(x) ⊕ F²_n(x) for |x| = n, in FP^A by Fact 5.

## 6. Proof of Theorem 2

### 6.1 Item 1: ACT∗-consistency

As in Section 4.2, by [IKK], Thm 2.4, Thm 2.3(3) and Lemma 4.3: A_1 and A_2 are Fortnow encodings
of *some* languages, and no property of L_1, L_2 is used. This holds for every point of the support.

### 6.2 Items 3 and 4: the collapse

Let L′ ∈ AP^A be decided by an alternating machine M in time n^c. Fix the encoding of queries so
that q_x := ⟨M, x, 1^{n^c}⟩ has length ℓ(n) > n^c for |x| = n, with ℓ a polynomial. Then
a_ℓ(q_x) = L′(x).

The circuit C_n has key_ℓ hard-wired. On input x it queries A_1 at ⟨0, w_1, …, w_{2ℓ+1}⟩ and A_2 at
the same tuple, where w = 1·key_ℓ·q_x, and outputs the XOR of the two answers. By Fact 5 this is

  T¹_ℓ(key_ℓ, q_x) ⊕ T²_ℓ(key_ℓ, q_x) = a_ℓ(q_x) = L′(x).

So NP^A ⊆ AP^A ⊆ P^A/poly, for every point of the support and at every input length. Under the
usual convention for space-bounded oracle machines (polynomially bounded queries), AP^A = PSPACE^A,
so item 3 reads PSPACE^A ⊆ P^A/poly.

For item 4, let g ∈ FP^A. The language of triples (y, 1^n, w) such that w is a prefix of some
x ∈ {0,1}^n with g(x) = y is in NP^A, hence has P^A/poly circuits. Prefix search with these
circuits finds a preimage of every y in the image of g.

Two things are not claimed. The lock has no validity column, so AP^A ⊆ NP^A is not claimed, and
neither is NP^A = coNP^A. And the solver's clock is below the key length (t < L), which Lemma 10
needs; this is why the collapse stops at alternating polynomial time.

### 6.3 Item 2: one-wayness

Fix a clocked probabilistic M with running time T(n), fix n large enough that T := T(n) ≤ 2^{n/4},
let x* be uniform in {0,1}^n and y = f(x*).

**Simulation.** Alice holds L_1 and Bob holds L_2; y and the coins are public. As in Section 4.3
the run of M is a protocol of at most T bits. A T-step run queries A at lengths ≤ T only, so by
Lemma 6 only lengths < T of L_1 and L_2 matter. In particular the tables of level L with
2L+1 ≥ T are not read.

**Hybrid worlds.** Call level L *fresh* if T²_L is replaced by the uniform table U_L in every row
(no planted row). For j ≥ 1 let W_j be the world in which every level L ≥ j is fresh and every
level L < j is as in Section 5. In W_j the solvers a_L with L < j, and the tables of levels below
j, are the same as in the real world: by Lemma 10, a_L depends only on levels below L/2.

- Let L_top = max(⌈T/2⌉, n+1). The real world and W_{L_top} differ only at levels L ≥ ⌈T/2⌉, which
  M does not read. So the transcript, and the success probability, are the same in both.
- For L* from L_top − 1 down to n+1 we pass from W_{L*+1} to W_{L*}. The last world is W_{n+1}.

**One step.** W_{L*+1} and W_{L*} differ only in T²_{L*}. Let Ω consist of x*, the coins, and all
base randomness except (T¹_{L*}, U_{L*}, key_{L*}).

- In both worlds every level above L* is fresh, so those levels are given by T¹_L and U_L, which
  are in Ω, and do not depend on level L*. (This is why the hybrid runs from the top: in the real
  world the solver of a level L′ > L* reads the tables of level L*, so the key row of T²_{L′}
  depends on them.)
- Levels below L*, the function tables, and the row a := a_{L*} depend only on lengths < L* (Lemma
  10). They are functions of Ω. In particular a is fixed given Ω, hence public.
- So, given Ω, L_1 is a function of X := T¹_{L*} and L_2 is a function of Y := T²_{L*}. The run is
  a deterministic protocol of at most T bits on (X, Y), which are tables with N = 2^{L*} rows of
  m = 2^{L*} bits each.
- The tables F¹_n, F²_n and x* are in Ω (they are in Ω for every L*). So y is fixed by Ω, and the
  event "M outputs a preimage of y" is a function of the transcript.
- In W_{L*+1}, given Ω: X is uniform, κ := key_{L*} is uniform and is used nowhere else,
  Y_κ = X_κ ⊕ a, and the other rows of Y are uniform and independent. This is the planted
  distribution with the fixed shift a. In W_{L*}, (X, Y) has the null distribution.

By Lemma 8 in its shifted form, the success probabilities in W_{L*+1} and W_{L*} differ by at most
2√(T/(β·2^{L*})).

**Sum.** The hybrid stops at level n+1, so that the sum is small:
Σ_{L* > n} 2√(T/(β·2^{L*})) = 2(√2 + 1)·√(T/(β·2^n)) < 5·√(T/(β·2^n)).

**The last world W_{n+1}.** Levels L ≤ n are real, but then a_L depends only on lengths
< L ≤ n < 4n+2, so not on F¹_n, F²_n. Levels L > n are fresh. So everything except (F¹_n, F²_n, x*)
is independent of that triple. Condition on it and on the coins, and repeat the proof of Lemma 9:

  Pr_{W_{n+1}}[M inverts] ≤ 2√((T + 3n + 1)/(β·2^n)) + 2^{-2n}.

An adversary with time 2^{n/4} may well recover the keys of the low levels L ≤ n by brute force.
This is harmless, for the reason just given. More generally a known key of level L only helps with
levels below L/2: the solver of level L handles runs of fewer than L steps, and the table of level
L′ sits at length 2L′+1.

**Total.** E[succ_n(M, A)] ≤ 7·√((T + 3n + 1)/(β·2^n)) + 2^{-2n} ≤ c₀′·2^{-3n/8} for a constant c₀′.
Markov, Borel–Cantelli and a union over the countably many clocked machines give item 2, as in
Section 4.3. The statement covers this countable class of uniform machines; non-uniform algorithms
break f, by item 4. ∎

### 6.4 Why the lock is shared and masked

- *One share alone is noise.* The Fortnow encoding gives exact integer sums of each share over
  subcubes. Each share is uniform and independent of the key, so these sums carry no information
  about it. A count over T¹ ⊕ T² needs Σ T¹·T², which is a two-party quantity. Lemma 8 covers every
  strategy.
- *The mask is needed, not only the sharing.* Suppose the off-key rows of the combined lock were 0
  (a lock with a validity marker). Then the two shares would agree in every row but one, and
  hashing with binary search finds the differing row with poly(L) bits of communication. With
  uniform off-key rows, the planted row is one *equal-up-to-shift* row among independent ones,
  which is the situation of Lemma 8.

### 6.5 Proof of Corollary 3, and consistency checks

At A, a one-way function secure against BPP^A exists by item 2, while NP^A ⊆ P^A/poly at every
length by item 3 and no function in FP^A is one-way against P^A/poly by item 4. A is a standard
model of RCT + ACT∗ by item 1. So each implication in Corollary 3 fails at a model of the theory.
This is unprovability in the model-theoretic sense, which [IKK] note is the stronger sense for
independence results. Any statement S′ such that the theory proves S′ ⇒ S, for S one of these
implications, is unprovable as well.

The implications are in fact independent of the theory: their negations are not provable either. At
the Fortnow encoding of a PSPACE-complete language, P^A = PSPACE^A ([IKK], Thm 4.1(1)), so there is
no one-way function and the implications hold vacuously.

The theorems of the theory hold at A, as they must. Three checks:

- IP = PSPACE holds at A; with item 3 it gives PSPACE^A = MA^A. This does not contradict item 2:
  prefix search with an NP^A oracle inverts f, and only BPP^A machines are barred.
- MA_EXP ⊄ P/poly and the fixed-polynomial lower bounds for PP and promise-MA hold at A. This is
  consistent with item 3: the key length ℓ(n) grows with the exponent of the language, so there is
  no collapse at a fixed polynomial size or at exponential time.
- The GMW implication ([IKK], Thm 3.3) has a true hypothesis at A and at A⁰. So that theorem is
  non-vacuous in the ACT frame unconditionally.

## 7. Integer and finite-field extensions: proof of Corollary 4

Recall from [AW]: an *integer extension* of A (Def. 6.1) is a family Â_m: ℤ^m → ℤ that agrees
with A on {0,1}^m, has multidegree bounded by a constant, and has size(Â_m(x)) polynomial in
m + size(x). An extension over finite fields (Def. 2.2) is a family Ã_{m,F}: F^m → F, for all m and
all finite fields F, that agrees with A on the cube and has bounded multidegree. (Definition
numbers are those of the authors' full version of [AW].)

**Integer extension.** The Fortnow encoding A_i stores the multilinear extension fⁱ_n of its own
slice at length n, at all integer points, through the sign and bit queries of Section 2.3. By the
magnitude bound there, there are O(size(c)) bits. The slice of A = A_1 + A_2 at length n+1 is
(b, x) ↦ A_{b+1}(x), and its unique multilinear extension is

  Â(b, x) = (1 − b)·f¹_n(x) + b·f²_n(x).

So Â ∈ FP^A, it has multidegree 1, and its values have polynomial size: Â is an integer extension
in the sense of [AW], and it is the canonical one.

**Finite fields.** Let F = GF(p^k) = GF(p)[t]/(h) with h irreducible of degree k, and let
c ∈ F^m. The canonical multilinear extension of A_m over F is Â_m reduced modulo p, evaluated at c.
It is computed as follows.

1. Lift each c_i to a polynomial c_i(t) ∈ ℤ[t] of degree < k with coefficients in [0, p).
2. P(t) := Â_m(c_1(t), …, c_m(t)) is in ℤ[t], because Â_m has integer coefficients, and has degree
   at most m(k−1).
3. Evaluate Â_m at the integer tuples c(0), c(1), …, c(m(k−1)). These are m(k−1)+1 queries to Â, at
   points of size O(m(log p + k log(mk))).
4. Interpolate P over ℚ; reduce its coefficients modulo p and reduce modulo h.

For k = 1 this is reduction mod p of one integer value, which is the simulation noted in [AW]
after Def. 6.1. For k > 1 the remark there asserts the simulation for fields of order q^k but
defines it only at integer points; the interpolation above supplies the step from field points to
integer points. The definition in [AW] fixes no encoding of field elements, and the canonical
extension commutes with field isomorphisms, so the choice of h does not matter. The same argument
works for any integer extension of bounded multidegree.

**Consequences.** Â and Ã are in FP^A, and a query of size s costs poly(s) queries to A. So every
complexity class relative to the extension equals the same class relative to A, and a machine
running in time T with the extension as oracle is an A-oracle machine making poly(T) queries. At
the pair:

- f ∈ FP^A is one-way against probabilistic polynomial time with oracle Â or Ã, and against such
  machines of time 2^{εn} for a small constant ε > 0. The bound is **not** 2^{n/4}: the simulation
  loses a polynomial.
- NP ⊆ P/poly holds with any assignment of A or its extension to the two classes, and likewise
  item 4 of Theorem 2.

So the implications of Corollary 3 fail at an algebrizing pair in the sense of [AW], over ℤ and
over all finite fields, in every assignment of oracle and extension to the classes involved.

**Scope.** This is not a new mechanism. A language whose canonical multilinear ℤ-extension is
computable from the language itself is automatically an [AW] pair, and Fortnow's oracles have this
property by design. [AW] define algebrization for inclusions and separations, not for
implications, and their pair notion is not known to be closed under inference. So we do not say
that the implication "does not algebrize"; the statement is that it fails at a pair, under every
assignment.

## 8. Related work

**Aaronson–Wigderson [AW].** The reduction of oracle algorithms with access to an extension to
two-party communication protocols is theirs ([AW], §4.3, Thm 4.11: Alice holds one half of the
oracle and Bob the other). They construct pairs (A, Ã) with NEXP^Ã ⊂ P^A/poly, the model for
collapses at algebrizing pairs, and they treat the GMW theorem with an explicit one-way function;
their Thm 8.3 is a relativized world with a one-way function in which NP has no computational
zero-knowledge proofs. [IKK] write that they "cannot prove that 'being a consequence of ACT'
characterizes algebrizing techniques in the sense of [1]" (their [1] is [AW]); Corollary 4 covers
the [AW] notion separately for this reason.

**Impagliazzo–Kabanets–Kolokolova [IKK].** The axioms, the use of Fortnow's encoding for models of
ACT∗, the disjoint union ([IKK], Lemma 4.3), and the application of the two-player simulation to
two self-algebrizing encodings are theirs. The closest statement to Theorem 1 is their Lemma 4.6:
for random L_1, L_2 with self-algebrizing encodings A_1, A_2, a distributional disjointness bound
[BPSW] gives NP^{A_1 + A_2} ⊄ io-SIZE(2^{n/4}). That is a worst-case circuit lower bound for NP at
an oracle of the same shape as A⁰. Theorem 1 replaces the hard instance by a planted, samplable
one, which turns the hard problem into a one-way function (Section 1.5). Their Thm 4.1(1) gives P^A = PSPACE^A at an ACT∗ model.
Their Thm 4.10 gives an ACT∗-consistent oracle with NEXP^{A[poly]} ⊆ P^A/poly, by encoding an
oracle of Wilson [W]. So a circuit collapse at an ACT∗ model is theirs, in a stronger form than
Theorem 2(3) as far as the collapsing class is concerned. At those oracles nothing is said about
one-way functions, and at the Thm 4.1(1) oracle there are none. The question answered by Theorem 1
appears in the STOC 2009 version. It is absent from the text in the Dagstuhl proceedings, which is
the older manuscript (dated 21 January 2009, before the STOC version, although the proceedings
volume appeared in 2010). So the question was added, not withdrawn.

**Chen–Hu–Ren [CHR].** They build algebrized worlds in the sense of [AW] in which certain classes
have small circuits, from the communication complexity of a two-party problem (XOR-Missing-String).
They write "We interpret our oracles as the concatenation of Alice's and Bob's inputs", and their
small circuits are obtained by hard-wiring a pair of indices, querying both halves and taking the
XOR. This is a precedent for XOR sharing across two oracle halves as a device for algebrization
barriers, and also for the shape of the two-query circuit in Theorem 2(3). The differences: their
objects are [AW] pairs with multilinear extensions, not models of ACT; and there is no one-way
function. Their results do not give Theorem 1 or Theorem 2. We have relied on the arXiv version of
their paper.

**Low-degree random oracles: Chen–Chiesa–Spooner [CCS] and Chiesa–Liu [CL].** These two papers
study oracles that are random low-degree polynomials, that is, low-degree encodings of a random
oracle. We read both (for [CCS], the ePrint version dated 24 March 2022; for [CL], the ITCS
proceedings version).

- [CCS] introduce the low-degree random oracle model: all parties query a uniformly random
  polynomial of bounded individual degree over a field F, whose restriction to the Boolean cube is
  a random function. They prove that such oracles are collision-resistant on the cube: a t-query
  adversary finds a collision with probability at most t²/|F| (their Lemma 2.2; Lemma 4.15 in the
  body, for all full-rank linear codes). They also show that, for general linear codes, one query
  to an encoding can reveal what needs exponentially many queries to the plain random oracle
  (their example is a code with an extra symbol for the sum, not the low-degree code). This is
  prior work for the
  general fact that a random function can stay cryptographically hard when a low-degree extension
  of it is given, with a query-counting proof. It is the closest precedent we know for the security
  half of Corollary 4.
- The differences. The statement in [CCS] is collision resistance, for a single field per security
  parameter, with a bound that is meaningful for large fields; one-wayness is not stated, though it
  is the kind of property their method addresses. Their oracle is the polynomial itself, not a
  language containing extensions of its own slices as in Fortnow's encoding, and no extension over
  ℤ or over all finite fields is involved. There is no statement about ACT, and no circuit
  collapse. [CCS] describe their setting as "incomparable" to that of [AW].
- Why the [CCS] argument does not give Theorem 1. There are three obstacles, each sufficient.
  (1) No theorem of [IKK] makes the [CCS] oracle consistent with ACT. The axiom concerns
  polynomial families over ℤ that extend the oracle as a language; the [CCS] oracle is a
  field-valued polynomial over one field per security parameter. The known route to
  ACT∗-consistency is self-algebrization. (2) The [CCS] proof uses that the cube values are
  uniform field elements, so that values not determined by the queries stay uniform. In Fortnow's
  encoding the slices are Boolean and the extension is over ℤ. A query is then an integer linear
  form in Boolean unknowns, and that step fails: an exact count over a subcube, for example,
  biases exponentially many table bits at once. (3) Fortnow's encoding is iterated. The
  polynomial f_n extends a slice of A that already contains the sign and bit strings of earlier
  stages, so the encoding is not a linear code in the random function. [CCS] also remark that
  their oracles can be simulated efficiently and grant no additional computational power; no such
  statement is known for Fortnow's encoding.
- Accordingly, one-wayness of a single Fortnow-encoded random function against BPP is left open
  here. We know neither an attack nor a proof, and we do not claim that a single encoding leaks.
  The two-share construction avoids the question.
- [CL] define the random low-degree oracle over F_q (their Def. 36) and prove separations between
  nondeterministic time and PCPs relative to it (their Thm 37). They cite [IKK] among frameworks
  for non-relativizing techniques. There is no one-way function and no security statement in that
  paper.

Neither paper constructs an ACT-consistent oracle or addresses the question of Section 1.2.

**Aydınlıoğlu–Bach [AB].** Affine relativization is a third formalization, also closed under
inference, in which the oracle is replaced by its canonical extension over fields of
characteristic 2. They write that "Whether our definitions imply IKK's or Fortnow's, or vice
versa, is not clear" (a remark in the introduction of ECCC TR16-040, revision 3; we did not check
the journal text). Accordingly a barrier in one frame is not known to give a barrier in the other,
and the results here are stated for the theory of [IKK] and, through Corollary 4, for the pairs of
[AW]. We make no claim about affine relativization.

**Relativized worlds.** See Section 1.4 for the baseline without algebraic structure ([IR], [W]).

## 9. Scope and limitations

- **Unconditional, but only a barrier.** Theorems 1 and 2 are unconditional. They say that certain
  statements cannot be proved from arithmetic checkability. They give no evidence for or against
  the existence of one-way functions, and no route to P ≠ NP. Any proof that one-way functions
  imply NP ⊄ P/poly must use a property that fails at the oracle A. At A, the advice that puts NP
  in P/poly is a key whose discovery is a two-party communication problem between two halves of
  the oracle.
- **The trivial answer.** If one-way functions exist, the empty oracle answers the question of
  Section 1.2. Theorem 1 is of interest only because it does not assume this.
- **The relativized statement is not the point.** That the implications of Corollary 3 do not
  relativize is expected from standard tools (Section 1.4).
- **The oracle is random.** The existence statements are obtained with probability 1 over the
  construction. No complexity bound on the resulting oracle is claimed.
- **Uniform adversaries.** The one-way function is secure against uniform probabilistic machines.
  In Theorem 2 it is broken by non-uniform ones, by design. In Theorem 1 non-uniform security is
  not claimed.
- **Level of the collapse.** Theorem 2(3) is at the level of alternating polynomial time. [IKK]
  write that "we do not know how to construct an ACT-consistent oracle O so that
  NEXP^O ⊆ P^O/poly", and similarly for EXP. These problems are untouched.
- **What the theory does not capture.** Proofs from RCT + ACT∗ only are excluded. Not excluded, for
  example: arguments using NEXP = MIP with unrestricted queries, which is not provable from ACT∗
  ([IKK], Thm 4.1(3)); and arguments using local checkability in the sense of [AIV]. For the
  latter, [IKK] (§2, citing [AIV]) record that every oracle consistent with the local checkability
  axiom is in NP/poly ∩ coNP/poly and that NP^O then reduces to NP; so an analogous oracle
  construction in that frame, with a one-way function, would itself separate P from NP.
- **Constants.** The bound 2√(c/(βN)) in Lemma 8 is probably loose by a square root. Only its
  exponential decay is used.
- **Status.** The arguments have been checked on paper only. The shortest way to refute Theorems 1
  and 2 as written is to refute Lemma 8 or Lemma 6.

## References

- [AB] B. Aydınlıoğlu, E. Bach. Affine relativization: unifying the algebrization and
  relativization barriers. ACM Transactions on Computation Theory 10(1), Article 1, pp. 1–67, 2018.
  DOI 10.1145/3170704. Preliminary version: ECCC TR16-040.
- [AIV] S. Arora, R. Impagliazzo, U. Vazirani. Relativizing versus nonrelativizing techniques: the
  role of local checkability. Manuscript, 1992.
- [AW] S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. ACM
  Transactions on Computation Theory 1(1), Article 2, pp. 1–54, 2009. DOI 10.1145/1490270.1490272.
  Preliminary versions: STOC 2008, pp. 731–740; ECCC TR08-005.
- [BM] M. Braverman, A. Moitra. An information complexity approach to extended formulations. STOC
  2013, pp. 161–170. ECCC TR12-131.
- [BPSW] P. Beame, T. Pitassi, N. Segerlind, A. Wigderson. A strong direct product theorem for
  corruption and the multiparty communication complexity of disjointness. Computational Complexity
  15(4), 2006.
- [CCS] M. Chen, A. Chiesa, N. Spooner. On succinct non-interactive arguments in relativized
  worlds. EUROCRYPT 2022, LNCS 13276, pp. 336–366. DOI 10.1007/978-3-031-07085-3_12. Cryptology
  ePrint Archive 2022/383.
- [CHR] L. Chen, Y. Hu, H. Ren. New algebrization barriers to circuit lower bounds via
  communication complexity of Missing-String. ITCS 2026, LIPIcs vol. 362, 37:1–37:20.
  DOI 10.4230/LIPIcs.ITCS.2026.37. arXiv:2511.14038; ECCC TR25-184.
- [CL] A. Chiesa, S. Liu. On the impossibility of probabilistic proofs in relativized worlds. ITCS
  2020, LIPIcs vol. 151, 57:1–57:30. DOI 10.4230/LIPIcs.ITCS.2020.57. Cryptology ePrint Archive
  2019/1430.
- [F] L. Fortnow. The role of relativization in complexity theory. Bulletin of the EATCS 52,
  pp. 229–244, 1994.
- [GMW] O. Goldreich, S. Micali, A. Wigderson. Proofs that yield nothing but their validity or all
  languages in NP have zero-knowledge proof systems. Journal of the ACM 38(3), pp. 690–728, 1991.
- [IKK] R. Impagliazzo, V. Kabanets, A. Kolokolova. An axiomatic approach to algebrization. STOC
  2009, pp. 695–704. Longer version (manuscript dated 21 January 2009): Dagstuhl Seminar Proceedings
  09421, pp. 1–19, 2010, DOI 10.4230/DagSemProc.09421.3.
- [IR] R. Impagliazzo, S. Rudich. Limits on the provable consequences of one-way permutations. STOC
  1989, pp. 44–61.
- [KS] B. Kalyanasundaram, G. Schnitger. The probabilistic communication complexity of set
  intersection. SIAM Journal on Discrete Mathematics 5(4), pp. 545–557, 1992.
- [R] A. A. Razborov. On the distributional complexity of disjointness. Theoretical Computer
  Science 106(2), pp. 385–390, 1992.
- [W] C. B. Wilson. Relativized circuit complexity. Journal of Computer and System Sciences 31(2),
  pp. 169–181, 1985.
