# Hard zero knowledge without one-way functions, relative to an oracle: the GapMCSP condition of Hirahara–Nanashima cannot be dropped by relativizing proofs

Draft of 16 December 2026, version 3 (revised 17 December 2026).

**Status.** Draft; in-house automated checks only, not peer reviewed, not machine-checked; priority not confirmed.
For each of Theorem 1 and Theorem 4 (with Theorem 5 and Corollary 6), two independent in-house checks were made before
the write-up: one searched adversarially for errors, and one was a fresh check by a reader given only a written
account. Neither found a mathematical error. Both required repairs of framing, citations and wording, which are
applied. Version 1 of this paper (not published) then had one independent whole-text check. It found no error
in the main arguments and required repairs: an index-padding gap, a polarity slip, an unquoted definition, a
conditional proposition, and citation gaps. Version 2 applied them; Section 10 lists the changes.

Four parts were written after that check. Each has since had one additional independent in-house check as written
(17 December 2026), which found no mathematical error:
- Theorem 7 (exponential security of the auxiliary-input one-way function, and the failure of relativized [HN24,
  Theorems 2.4–2.5]). Its derivation had two independent in-house checks, which found no mathematical error.
- Theorem 8 (zero-knowledge arguments, Section 6.6; added in version 3), with conditions M and H of Section 2.4. Its
  derivation had two independent in-house checks of the two kinds above, which found no mathematical error. The form
  stated here (the classes as literally defined, soundness against uniform provers), and the two remarks after it,
  were checked only in the additional check (Section 10).
- The written-out relativization of [GSV98] in Section 4.1.
- The direct proof of Proposition 3.

The comparison with [RS22] in Sections 1.3 and 8 was also made after the earlier checks. The additional check of 17
December 2026 revised it and added [CGY26] (Sections 1.3 and 8). The conditional derivations it introduced, at the
oracles of [RS22] and at oracles without AIOWFs, have not themselves been checked. Three further passages come from
that check's own derivations. They were written in afterwards, and their written form has not been re-checked:
- the [HN24, Theorem 6.1] form of Theorem 7 part 3 (Section 6.5);
- the note on what condition M gives (Section 2.4);
- the statement that reading (iii) with condition H alone excludes nothing (Section 2.4).

None of these checks is journal peer review. An outside expert should read this before any result is claimed.

Citations marked [verify] were not confirmed at source. Theorem and page numbers of the other citations were checked
at source, in the version named in the reference list. For [GGM86], [GMW91], [HILL99], [Ost91] and [RR97], which we
cite only for their main results and without theorem numbers, the bibliographic data were checked against the
publishers' records.

**Scope.** These are oracle results: relativization barriers. They are not a route to one-way functions or to
P ≠ NP by themselves, and they say nothing about whether worst-case hardness of zero knowledge implies one-way
functions in the real (unrelativized) world, which remains open. What they do is constrain routes: any proof that
worst-case hardness of SZK, CZK or their argument versions yields an ordinary one-way function, any proof of
Hirahara and Nanashima's average-case target $(\mathrm{Gap}_\epsilon\mathrm{MCSP},U)\in\mathrm{AvgCZK}$ or of its
argument versions, and any construction of zero-knowledge arguments for $\mathrm{Gap}_\epsilon\mathrm{MCSP}$ from
hypotheses that hold at the oracle, must use an ingredient that fails relative to the oracle constructed here.
Section 9 says which ingredients are not excluded. No assumption about the existence of one-way functions or about
P versus NP is made anywhere.

## Abstract

Ostrovsky and Wigderson (1993) showed that zero knowledge outside BPP gives auxiliary-input one-way functions, and
remarked that for a worst-case result non-uniformity in the definition of the one-way function seems unavoidable.
Hirahara and Nanashima (STOC 2024) call the gap between the worst-case complexity of zero knowledge and the existence
of a one-way function "a major open problem", and close it under one additional meta-complexity condition: for
$\mathcal C\in\{\mathrm{CZK},\mathrm{CZKA},\mathrm{SZKA}\}$, a one-way function secure against polynomial-size
circuits exists if and only if $\mathrm{Gap}_\epsilon\mathrm{MCSP}\in\mathcal C$ and
$\mathcal C\not\subseteq\mathrm{i.o.P/poly}$, and also if and only if the same holds with uniform average-case
GapMCSP in $\mathrm{Avg}\mathcal C$.

We show that the GapMCSP condition cannot be removed by a relativizing proof. We construct an oracle $A$ (a TQBF
oracle together with hidden random keys, each carrying a permutation and a small-image map, one of the two chosen by
a hidden bit) such that, with probability one over the construction:

1. **(Theorem 1.)** There is a total language
   $L\in(\mathrm{NISZK}\cap\mathrm{coNISZK}\cap\mathrm{SZK}\cap\mathrm{NP}\cap\mathrm{coNP})^A$ on which every
   polynomial-size oracle circuit has accuracy below $0.60$ on the valid keys of every large length;
   auxiliary-input one-way functions exist relative to $A$; and there is no infinitely-often one-way function against
   uniform inverters relative to $A$, hence none secure against $\mathrm{P}^A/\mathrm{poly}$.
2. **(Corollary 2.)** After padding, $\mathrm{SZK}^A$, $\mathrm{SZKA}^A$, $\mathrm{CZK}^A$ and $\mathrm{CZKA}^A$ are
   not contained in $\mathrm{i.o.P}^A/\mathrm{poly}$. So "$\mathcal C\not\subseteq\mathrm{i.o.P/poly}$ implies a
   one-way function secure against P/poly" has no relativizing proof for any of these four classes. The remark of
   Ostrovsky and Wigderson becomes a relativized theorem.
3. **(Theorems 4–5, Corollary 6.)** Relative to the same oracle, uniform $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ is not
   in errorless $\mathrm{AvgCZK}^A$, even infinitely often; it is not in infinitely-often errorless
   $\mathrm{AvgBPP}^A$; and interactive proofs for its worst-case version have computational knowledge complexity at
   least $N^{\alpha}$ for every $\alpha<\epsilon$. So Hirahara and Nanashima's average-case target, which they say
   "might be within reach of current techniques", has no relativizing proof (in the reading of their definition
   adopted in Section 2.4).
4. **(Theorem 7.)** The auxiliary-input one-way function is exponentially secure against oracle circuits. This is an
   instance of Impagliazzo's bound (CCC 2011) for inverting random permutations with advice. So the relativized form
   of Hirahara and Nanashima's Theorem 2.4 fails at $A$, and so does that of their Theorem 2.5 if "increasing" there
   is read as nondecreasing; those theorems take an auxiliary-input one-way function to interactive proofs for NP of
   knowledge complexity $n^\epsilon$, resp. $\omega(\log n)$. Their Theorem 6.1, from which Theorem 2.5 is derived,
   fails at $A$ in every reading. The failing step is their auxiliary-input form of the Goldreich–Micali–Wigderson
   protocol, applied to $\mathrm{NP}^A$ relations.
5. **(Theorem 8.)** The same holds for arguments. Uniform $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ is not in
   $\mathrm{AvgSZKA}^A$ or $\mathrm{AvgCZKA}^A$ as Hirahara and Nanashima define these classes, even infinitely often
   and even if soundness is required only against uniform provers. For verifiers other than the honest one, the proof
   uses only what their definition states: each has its own simulator, which must work on every YES input. In the
   worst case $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ has no zero-knowledge argument, and no argument of
   honest-verifier knowledge complexity $O(\log N)$. With Theorems 1, 4 and 5, every item of their Theorem 2.1 fails
   at $A$ for each of CZK, SZKA and CZKA. Every item of their Theorem 2.3, which concerns interactive proofs, fails by
   Theorems 1 and 5.

The proofs use standard techniques:
- hidden-key oracles as in Nanashima (ITCS 2021);
- truncation of the oracle to short keys for inversion;
- Impagliazzo's compression bound;
- the random-selection transformation of Goldreich, Sahai and Vadhan (STOC 1998), written out relative to the oracle;
- the hit-versus-simulation dichotomy that Aaronson and Wigderson (STOC 2008) describe for an oracle with one-way
  functions and $\mathrm{NP}\not\subseteq\mathrm{CZK}$;
- for arguments, the polynomial-space computation of an optimal prover, which becomes a polynomial-time cheating
  prover once the oracle is truncated at logarithmic block length.

We found no earlier statement of the results; the search was not exhaustive. Ren and Santhanam (STACS 2022) give
relativized worlds without auxiliary-input one-way functions in which uniform MCSP is hard for zero-error heuristics.
These contain the barrier content of Corollary 6 for each fixed exponent. If Hirahara and Nanashima's passage from
average-case zero knowledge to errorless heuristics relativizes, they plausibly also contain, for each fixed exponent,
that of Theorem 4 and of Theorem 8 part 1 with an honest-abort bound. If the theorems of Ostrovsky–Wigderson and
Ong–Vadhan relativize, they plausibly also contain the worst-case zero-knowledge clauses of Theorems 5 and 8 (Section 8;
our derivation, not checked). Those worlds have no auxiliary-input one-way functions, so they do not bear on removing
the GapMCSP condition. What this paper adds there is a single oracle for all exponents at which auxiliary-input one-way
functions and hard SZK exist, proofs that assume no relativization of earlier results, the knowledge bounds, and the
exclusion for arguments under the literal definition alone, which we have not derived at those worlds.

## 1. Introduction

### 1.1 The question

Ostrovsky and Wigderson [OW93] proved that if zero knowledge contains a language outside BPP then auxiliary-input
one-way functions (AIOWFs) exist, and that if no uniform one-way function exists then zero knowledge is easy on
average over samplable distributions. About the gap between the two they wrote [OW93, extended version, p. 3,
Remarks]:

> "it seems that to obtain a worst case complexity result it is impossible to avoid non-uniformity in the definition
> of one-way function, due to the (non-uniform) input to the proof system".

Applebaum and Raykov [AR16, ECCC p. 3] note that basing infinitely-often one-way functions on worst-case hardness in
SZK would improve Ostrovsky's theorem [Ost91]. Hirahara and Nanashima [HN24, printed p. 1, ECCC PDF p. 3] write:

> "Their results leave as a major open problem the gap between the worst-case complexity of zero-knowledge and the
> existence of a one-way function."

Their main theorem [HN24, Theorem 2.1, ECCC PDF p. 4] closes the gap under an additional condition. Fix
$0<\epsilon<1/2$ and $\mathcal C\in\{\mathrm{CZK},\mathrm{CZKA},\mathrm{SZKA}\}$. The following are equivalent:

1. a uniform one-way function secure against polynomial-size circuits exists;
2. $\mathrm{NP}\subseteq\mathcal C$ and $\mathrm{NP}\not\subseteq\mathrm{i.o.P/poly}$;
3. $\mathrm{Gap}_\epsilon\mathrm{MCSP}\in\mathcal C$ and $\mathcal C\not\subseteq\mathrm{i.o.P/poly}$;
4. $(\mathrm{Gap}_\epsilon\mathrm{MCSP},U)\in\mathrm{Avg}\mathcal C$ and $\mathcal C\not\subseteq\mathrm{i.o.P/poly}$.

Here $\mathrm{Gap}_\epsilon\mathrm{MCSP}$ asks, given the truth table of length $N=2^\ell$ of a function on $\ell$
bits, to distinguish circuit size at most $N^\epsilon$ (YES) from circuit size at least $N^{1-\epsilon}$ (NO); $U$ is
the uniform distribution on truth tables; and $\mathrm{Avg}\mathcal C$ is an errorless average-case version of
$\mathcal C$ (Section 2.4). On the average-case condition they write [HN24, printed p. 3, ECCC PDF p. 5] that "there is
evidence that proving $(\mathrm{Gap}_\epsilon\mathrm{MCSP},U)\in\mathrm{AvgCZK}$ unconditionally might be within
reach of current techniques", citing an average-case result of Ilango, Ren and Santhanam [IRS22] and an instance
checker of [HS22].

Two natural questions are therefore: can the GapMCSP conjunct of item 3 (or item 4) be dropped, so that worst-case
hardness of $\mathcal C$ alone gives a one-way function? And is the average-case conjunct of item 4 provable by
standard techniques? We answer both negatively for relativizing proofs.

### 1.2 Results

All statements are relative to one oracle $A$, built at random in Section 3, and hold with probability one over the
construction. Relativized classes are defined in Section 2.1.

**Theorem 1 (hard zero knowledge, no one-way function).** There is a total language $L$ with
$$
 L\in\mathrm{NISZK}^A\cap\mathrm{coNISZK}^A\cap\mathrm{SZK}^A\cap\mathrm{NP}^A\cap\mathrm{coNP}^A,
 \qquad L\notin\mathrm{BPP}^A,
$$
such that:

1. *(Hardness against advice.)* For every $a$, at all sufficiently large $n$, every oracle circuit of size $n^a$ has
   accuracy below $0.60$ on $L$ under the uniform distribution on the valid keys of length $3n$.
2. *(AIOWF.)* An auxiliary-input one-way function secure against uniform inverters exists, in the sense of [HN24,
   Definition 4.6]: at every large index length, every high index (one per valid key) is hard. Theorem 7 extends this
   to oracle circuits of size $2^{\nu/32}$ at index length $\nu$.
3. *(No one-way function.)* There is no weak infinitely-often one-way function against uniform probabilistic
   polynomial-time inverters that are given the input length. A fortiori there is no one-way function, infinitely
   often or almost everywhere, secure against $\mathrm{P}^A/\mathrm{poly}$.

**Corollary 2 (padding).** Let $L'(x)=L(x_1\cdots x_{3\lfloor|x|/3\rfloor})$. Then
$L'\in(\mathrm{NISZK}\cap\mathrm{coNISZK}\cap\mathrm{SZK}\cap\mathrm{NP}\cap\mathrm{coNP})^A$, hence
$L'\in\mathrm{SZKA}^A\cap\mathrm{CZK}^A\cap\mathrm{CZKA}^A$, and $L'\notin\mathrm{i.o.P}^A/\mathrm{poly}$. So for every
$\mathcal C\in\{\mathrm{SZK},\mathrm{SZKA},\mathrm{CZK},\mathrm{CZKA}\}$:
$\mathcal C^A\not\subseteq\mathrm{i.o.P}^A/\mathrm{poly}$, and no one-way function secure against
$\mathrm{P}^A/\mathrm{poly}$ exists. Hence:

- the implication "$\mathcal C\not\subseteq\mathrm{i.o.P/poly}\Rightarrow$ a one-way function secure against P/poly
  exists" has no relativizing proof, for each of the four classes;
- in [HN24, Theorem 2.1] the conjunct $\mathrm{Gap}_\epsilon\mathrm{MCSP}\in\mathcal C$ of item 3, and the conjunct
  $(\mathrm{Gap}_\epsilon\mathrm{MCSP},U)\in\mathrm{Avg}\mathcal C$ of item 4, cannot be removed by a relativizing
  proof. This does not require [HN24] itself to relativize.

**Proposition 3 (samplable laws).** Every $A$-samplable law hits the valid keys with probability below $2^{-k}$ at
all large lengths $3k$. So the hard law of Theorem 1 is not $A$-samplable. On every $A$-samplable law, $L$ has an
errorless deterministic polynomial-time heuristic that answers $\perp$ with probability below $2^{-k}$ at all large
lengths $3k$; in particular $L\in\mathrm{AVBPP}^A$ in the sense of [OW93].

**Theorem 4 (uniform GapMCSP is not in AvgCZK).** For every fixed $0<\epsilon<1/2$,
$(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)\notin\mathrm{AvgCZK}^A$, under the adopted reading of the definition
(Section 2.4). The obstruction holds on every infinite set of table lengths, so it also excludes
infinitely-often $\mathrm{AvgCZK}^A$. It uses only honest-verifier simulation.

**Theorem 5 (knowledge complexity).** For every $0<\alpha<\epsilon<1/2$, no interactive proof for the worst-case
problem $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ with completeness and soundness errors at most $1/3$ has
honest-verifier computational knowledge complexity at most $N^\alpha$. In particular
$\mathrm{Gap}_\epsilon\mathrm{MCSP}^A\notin\mathrm{CZK}^A$, so items 2 and 3 of [HN24, Theorem 2.1] fail at $A$ for
$\mathcal C=\mathrm{CZK}$, as they must (item 1 fails there).

**Corollary 6 (errorless AvgBPP).** $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)$ is not in infinitely-often errorless
$\mathrm{AvgBPP}^A$, although no uniform infinitely-often one-way function exists relative to $A$.

**Theorem 7 (exponential security; relativized [HN24, Theorems 2.4–2.5]).** At all large index lengths $\nu$, every
oracle circuit of size at most $2^{\nu/32}$ inverts the auxiliary-input one-way function at every high index with
probability at most $2^{-3\nu/4+3}$. This is an instance of [Imp11, Appendix, Theorem 14]. Consequently:
- the hypothesis of [HN24, Theorem 2.4] holds relative to $A$ and its conclusion fails;
- the same holds for [HN24, Theorem 2.5], reading "increasing $k$" as nondecreasing; relativized [HN24, Theorem
  6.1], from which it is derived, fails at $A$ in every reading.

The step of their proof that fails relative to $A$ is [HN24, Theorem 6.3], the auxiliary-input form of [GMW91],
applied to an $\mathrm{NP}^A$ relation.

**Theorem 8 (arguments).** For every $0<\epsilon<1/2$:
1. *(Average case, the classes as defined.)*
   $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)\notin\mathrm{AvgCZKA}^A\cup\mathrm{AvgSZKA}^A$ under [HN24, Definitions
   4.2, 5.13 and 5.14] as written, even infinitely often. The proof uses condition M (Section 2.4): the simulator of
   each verifier other than the honest one must simulate on every YES input, including those on which the
   honest-verifier simulator outputs $\perp$. The literal text implies condition M, since the exception in [HN24,
   Definition 5.14] names only the honest-verifier simulator. This branch uses no abort flag. Under readings (i) and
   (ii) of Section 2.4, the exclusion also holds under an honest-abort bound (condition H), with honest-verifier
   simulation only.
2. *(Worst case.)* No interactive argument for $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ with completeness and soundness
   errors at most $1/3$ has honest-verifier computational knowledge complexity $O(\log N)$, even at all lengths of an
   infinite set. In particular $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A\notin\mathrm{CZKA}^A$, which contains
   $\mathrm{SZKA}^A$ and $\mathrm{CZK}^A$.

Both parts hold even if soundness, and in part 1 the average-case requirement, are required only against uniform
deterministic polynomial-time provers. With Theorems 1, 4 and 5, every item of [HN24, Theorem 2.1] fails relative to
$A$ for each $\mathcal C\in\{\mathrm{CZK},\mathrm{SZKA},\mathrm{CZKA}\}$. Every item of [HN24, Theorem 2.3]
(interactive proofs) fails by Theorems 1 and 5 (Section 7). Two remarks follow the proof (Section 6.6). First, the
literal honest-verifier analogue of the average-case argument classes, in our reading of [HN24, Definition 5.13] and
without condition H, contains every distributional problem at $A$. That is a convention note on [HN24, footnote 6],
not an error claim. Second, the logarithmic bound of part 2 is tight at $A$ for arguments whose designated prover is
unbounded.

**Consequences for routes.**
- *Worst-case hardness.* By Corollary 2, any proof of "worst-case hardness of zero knowledge implies a one-way
  function" must use a non-relativizing step. Proposition 3 shows where the obstruction sits at $A$. The hard language
  $L$ is hard on a law that no $A$-sampler produces, and easy, even errorlessly, on every $A$-samplable law. So a
  relativizing step from worst-case hardness of a zero-knowledge language to hardness of the same language on a
  samplable law fails at $A$. In our reading, the GapMCSP condition is where the proof of Hirahara and Nanashima
  makes this passage.
- *The average-case condition.* By Theorems 4 and 8, proving that condition in its average-case form also needs a
  non-relativizing ingredient, for each $\mathcal C\in\{\mathrm{CZK},\mathrm{SZKA},\mathrm{CZKA}\}$ (for SZKA and
  CZKA with the classes as defined, or with condition H under readings (i)–(ii)).
- *Arguments in the worst case.* [HN24, printed p. 5] say they "do not know how to construct SZKA systems for
  meta-computational problems themselves, such as $\mathrm{Gap}_\epsilon\mathrm{MCSP}$". By Theorem 8 part 2, such
  a construction, or a CZKA construction, needs a non-relativizing ingredient or a hypothesis that fails at $A$.
  Worst-case hardness of SZK, SZKA, CZK and CZKA (Corollary 2) and an exponentially secure auxiliary-input one-way
  function (Theorem 7) all hold at $A$.
- *What is not excluded.* In the oracle world the verifier "hits a secret address". A proof that uses the explicit
  gates of a plain Boolean circuit basis (for example arithmetization, or a commitment to an ordinary circuit
  relation) is not excluded (Section 9).
- *Theorem 7.* It shows the same mechanism inside a proof that is already known: with an exponentially secure
  auxiliary-input one-way function present, the auxiliary-input GMW step cannot reach $\mathrm{NP}^A$.
- *Theorem 8.* For arguments a cheating prover must be efficient. At $A$, where no ordinary one-way function exists,
  the optimal cheating prover against the oracle truncated at logarithmic block length is efficient, so the
  hit-versus-simulation dichotomy reaches arguments.

### 1.3 What is new and what is not

**Labels.**
- **NEW RESULT (known technique):** Theorem 1, Corollary 2, Proposition 3, Theorems 4 and 5, Corollary 6, parts 2
  and 3 of Theorem 7, and Theorem 8 with the two remarks after it. To our knowledge (search not exhaustive; Section 8)
  no published paper states them. Every method is standard for oracle constructions of this kind (method provenance:
  standard). Some of them contain known parts, as the bullets below say.
- **KNOWN RESULT:** part 1 of Theorem 7, in substance. It is a direct instance of [Imp11, Appendix, Theorem 14].

Reach:
- barrier (relativization): Theorem 1, Corollary 2, Theorem 4 and Theorem 8. For a fixed $\epsilon$, the barrier
  content of Theorem 4, of part 1 of Theorem 8 under condition H and of the zero-knowledge clause of its part 2 is
  plausibly derivable at the oracles of [RS22], conditionally (Section 8);
- precision: Proposition 3, Theorem 5, Corollary 6, Theorem 7, the logarithmic-knowledge clause of Theorem 8 part 2,
  and the two remarks after Theorem 8 (Sections 6.3, 6.5, 6.6 and 8).

**Prior art and the delta.**

- *Nanashima [Nan21, Theorem 12].* Relative to an oracle, an AIOWF exists and no one-way function exists. That
  separation alone is a **KNOWN RESULT**, and Theorem 1 items 2 and 3 restate it for our oracle. His oracle is TQBF
  plus a random function at one hidden auxiliary input per length [Nan21, Definition 31]. His paper does not mention
  SZK, and we saw no hard SZK problem in it (not checked in detail). Our oracle uses the same design (TQBF plus sparse
  hidden auxiliary data); the random function is replaced by a permutation / small-image pair selected by a hidden
  bit, and one hidden input per length by $2^n$ keys. **The delta:** the hard problem is a *total* language in SZK,
  NISZK, coNISZK, NP and coNP; it is hard against advice at all large lengths; and after padding it answers the
  worst-case question in the form [HN24] state it (all-length hardness against i.o. circuits, one-way functions secure
  against P/poly).
- *Aaronson–Wigderson [AW08, Theorem 8.3].* An oracle relative to which one-way functions exist and
  $\mathrm{NP}\not\subseteq\mathrm{CZK}$. It is stated after one intuition paragraph (the verifier must either query
  the secret oracle location, which a simulator cannot reproduce, or learn nothing; "By formalizing this intuition
  one can show the following", ECCC PDF p. 39); no proof is written there. Section 6 writes out this dichotomy in a
  different setting: uniform distributional GapMCSP, the errorless abort quantifier of [HN24], leakage up to
  $N^{\alpha}$, i.o. robustness, and coexistence with hard CZK and the absence of ordinary one-way functions. It is the
  closest prior technique we found. Theorem 7 locates the same phenomenon inside the proof of [HN24, Theorems
  2.4–2.5].
- *Ren–Santhanam [RS22] (read at source).*
  - *Their barrier for CZK.* They ask whether some gap version of MCSP or MINKT has a computational zero-knowledge
    proof [RS22, Question 12]. They note that showing $\mathrm{GapMINKT}\in\mathrm{CZK}$, "or even that GapMINKT can
    be solved on average by a CZK protocol, on infinitely many input lengths", needs nonrelativizing techniques: their
    oracles have no AIOWF, and [OW93] then gives $\mathrm{CZK}=\mathrm{BPP}$ [RS22, STACS p. 54:6].
  - *Pessiland I.* One of their oracles ([RS22, full version, Theorem 5.1, first item]) has no AIOWF and, for a fixed
    $\delta$, no natural property useful against $\mathrm{SIZE}[2^{\delta n}]$. By the correspondence with zero-error
    heuristics that they recall, uniform MCSP is hard there for errorless heuristics, even for circuits of size
    $2^{o(N^\delta)}$.
  - *What is known.* So the barrier content of Corollary 6 is **KNOWN** for each fixed exponent. Corollary 6 adds one
    oracle for all $\epsilon<1/2$ at which AIOWFs exist and SZK is hard. It excludes uniform heuristics only, where
    [RS22] exclude circuits.
  - *Theorem 4 and the zero-knowledge clauses.* Under reading (i) of Section 2.4, Theorem 4 for a fixed $\epsilon$ also
    follows from Pessiland I, through the containment in errorless AvgBPP noted there. Under the adopted reading (ii) it
    plausibly follows too, by the conditional chain of the bullet "Relativized [HN24]" below, applied at the oracle of
    [RS22] instead of at $A$. If [HN24, Theorem 5.15] (which rests on [OV07] and [Ost91]) and [HN24, Lemma 5.6]
    relativize, membership in AvgCZK gives errorless heuristics at all large lengths at an oracle where one
    polynomial-time algorithm inverts every circuit ([RS22, full version, Claim 2.10]), as at Pessiland I. Pessiland I
    with $\delta=\epsilon$ excludes these heuristics. The same chain gives part 1 of Theorem 8 under condition H. In the
    worst case, the [OW93] route that [RS22] cite gives $\mathrm{Gap}_\epsilon\mathrm{MCSP}\notin\mathrm{CZK}$ at
    Pessiland I, and [HN24, Theorem 5.11] gives $\notin\mathrm{CZKA}$, if they relativize. This is our derivation and
    has not been checked (Section 8).
  - *What [RS22] do not give.* Their oracles have no AIOWFs, so CZK = BPP there if [OW93] relativizes, and CZKA ⊆ BPP if
    [HN24, Theorem 5.11] relativizes; then all four items of [HN24, Theorem 2.1] are false there. Those oracles say
    nothing about removing the GapMCSP conjunct (Corollary 2). Our oracle has exponentially secure AIOWFs and hard SZK.
    We also add:
    - one oracle for all $\epsilon<1/2$;
    - proofs that assume no relativization of [OW93], [OV07], [Ost91] or [HN24];
    - the knowledge bounds of Theorem 5 and of Theorem 8 part 2;
    - part 1 of Theorem 8 under condition M alone (not derived at the oracles of [RS22]; Section 8);
    - soundness required only against uniform provers.

  Section 8 gives details. These comparisons are ours; the conditional derivation at the oracles of [RS22] was added
  in the additional check of 17 December 2026 and has not itself been checked.
- *Hirahara–Nanashima [HN22].* Their oracle also combines auxiliary-input one-way functions (against circuits of size
  $2^{an/\log n}$) with errorless hardness of DistNP and no one-way function. Errorless hardness of uniform GapMCSP
  there plausibly follows from their auxiliary-input pseudorandom function, in the almost-everywhere form only (our
  derivation, not checked; Section 8).
- *Relativized [HN24].* If the proof of [HN24, Theorem 2.1, $4\Rightarrow1$] relativizes, Theorem 1 with Corollary 2
  already implies the almost-everywhere form of Theorem 4. We have not checked that chain for relativization. The
  direct proof of Theorem 4 does not depend on it, and adds the i.o. form, the knowledge bound and Corollary 6. The
  same chain would give part 2 of Theorem 8 at zero leakage, and part 1 under condition H, in their almost-everywhere
  forms; Section 6.6 lists what the direct proof of Theorem 8 adds, including part 1 under condition M alone.
- *Arguments.* [AW08, Theorem 8.3] concerns proofs, at an oracle with one-way functions. For arguments the cheating
  prover must be efficient; Theorem 8 obtains one at $A$ by truncating the oracle at logarithmic block length.
  Oracles with $\mathrm{NP}\not\subseteq\mathrm{CZKA}$ exist in other settings:
  - *Without AIOWFs.* Take any oracle without AIOWFs at which $\mathrm{NP}\not\subseteq\mathrm{BPP}$, for example
    those of [RS22]. There [HN24, Theorem 5.11] ([OV07] with [Ost91]) puts $\mathrm{CZKA}\cap\mathrm{NP}$ in BPP,
    if it relativizes (our derivation, not checked; Section 8).
  - *A random oracle, efficient provers.* [CGY26] (CLAIMED: unrefereed preprint, October 2026) state that in the
    random oracle model a relation in $\mathrm{NTIME}^U[t]$ has no witness-hiding relativized argument with an
    efficient honest prover, hence no zero-knowledge one [CGY26, Theorems 1 and 4.1, Lemma 3.19]. One-way functions
    exist there, and the relation is not GapMCSP. [BCG25] (TCC 2025; not read by us) rule out succinct relativized
    arguments in the same model.

  Theorem 8 differs from both:
  - AIOWFs exist at $A$ and ordinary one-way functions do not;
  - the designated prover may be unbounded, as [HN24, Definition 4.1] allows;
  - it covers the average-case classes of [HN24] for uniform $\mathrm{Gap}_\epsilon\mathrm{MCSP}$, and logarithmic
    honest-verifier knowledge.

  Our search for oracle results on zero-knowledge arguments was targeted but not exhaustive.
- *The part of Corollary 2 about NP.* At $A$, $\mathrm{NP}^A\not\subseteq\mathrm{i.o.P}^A/\mathrm{poly}$ and no
  one-way function exists, so the NP conjunct of item 2 of [HN24, Theorem 2.1] cannot be dropped by a relativizing
  proof either. This part is not specific to zero knowledge, and we make no novelty claim for it.

**Applebaum–Raykov.** [AR16, Theorem 1.3] give infinitely-often one-way functions from worst-case hardness of SRE,
the class of problems with a statistically private randomized encoding in which all YES inputs of a length encode to
one simulator law and all NO inputs to another. The simulators take only $1^n$, so the instance is erased; this is
what lets them reach a uniform one-way function. Our language $L$ has two one-sided instance-independent encodings
($h\mapsto F_{h,1}(U_{4n})$ is exactly uniform on members, and $h\mapsto F_{h,0}(U_{4n})$ on valid non-members) but,
relative to $A$, no ordinary one-way function. Whether $L\in\mathrm{SRE}^A$ is open here (Section 9).

## 2. Preliminaries

### 2.1 Relativized classes

Fix an oracle $A$. All machines are oracle machines with access to $A$; oracle circuits have $A$-gates of any fan-in,
and size counts wires, including the wires into oracle gates.

- $\mathrm{SZK}^A$ (and $\mathrm{CZK}^A$): promise problems with an interactive proof between an unbounded prover and
  a probabilistic polynomial-time verifier with access to $A$. The zero-knowledge condition: for every probabilistic
  polynomial-time verifier $V^*$ with access to $A$ there is a probabilistic polynomial-time simulator $S^*$ with
  access to $A$ such that, on YES inputs $x$ and for every auxiliary input $w$ of polynomial length given to $V^*$,
  $S^*(x,w)$ is statistically (computationally, against nonuniform distinguishers with access to $A$)
  indistinguishable from the view of $V^*(w)$. This is [HN24, Definition 4.2], relativized.
  - *Errors.* [HN24, Definition 4.1] take negligible completeness and soundness errors unless stated otherwise. Our
    membership results meet that convention. The lower bound of Theorem 5 holds even with errors up to $1/3$.
  - *Arguments.* The argument versions ($\mathrm{SZKA}^A$, $\mathrm{CZKA}^A$) require soundness only against
    efficient nonuniform provers. The designated prover need not be efficient [HN24, Definition 4.1]; efficient
    provers are a separate notion [HN24, Definition 4.4].
  - *Inclusions.* Statistical proofs are computational arguments, so
    $\mathrm{SZK}^A\subseteq\mathrm{CZK}^A\cap\mathrm{SZKA}^A$, and both are contained in $\mathrm{CZKA}^A$.
- $\mathrm{NISZK}^A$: non-interactive statistical zero knowledge with a uniform reference string; the simulator
  outputs the pair (reference string, proof).
- $\mathrm{i.o.P}^A/\mathrm{poly}$: languages decided by some family of polynomial-size oracle circuits on infinitely
  many input lengths.

### 2.2 One-way functions

A *function family* is a uniform polynomial-time oracle machine $f$, evaluated on uniform inputs of length $N$.

- $f$ is *weakly infinitely-often one-way* (against uniform inverters given the length) if there is a polynomial $p$
  such that every uniform probabilistic polynomial-time inverter, given $1^N$ and $f(x)$ for uniform $x$, fails to
  output a preimage with probability greater than $1/p(N)$ for infinitely many $N$. "No weak io-OWF" means: for every
  $f$ and every polynomial $p$ some uniform inverter fails with probability at most $1/p(N)$ at all large $N$. A
  one-way function secure against $\mathrm{P}^A/\mathrm{poly}$ (infinitely often or almost everywhere) is in
  particular weakly infinitely-often one-way in this sense.
- An *auxiliary-input one-way function secure against a class $\mathcal A$ of adversaries* is a family $f_z$
  evaluable in polynomial time from the index $z$ with the following property [HN24, Definition 4.6]: for every
  adversary in $\mathcal A$ and every sufficiently large index length $\nu$, some index $z$ of length $\nu$ has
  negligible inversion probability.
  - Theorem 1 item 2 takes $\mathcal A$ to be the uniform probabilistic polynomial-time inverters; Theorem 7 takes
    oracle circuits.
  - Either form implies the notion of [Nan21, Definition 6]. There a polynomial $p$ is fixed, and no
    polynomial-time randomized algorithm may invert $f_z$ with probability at least $1-1/p$ on every index $z$.
  - We prove more: every index in a large set is hard.

### 2.3 The truth-table problem relative to $A$

$\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ is the gap problem of Section 1.1 for oracle circuits with $A$-gates: YES
tables have oracle circuits of size at most $N^\epsilon$, NO tables have none of size below $N^{1-\epsilon}$. Both the
truth-table problem and the machines are relativized. Counting circuit descriptions, for every oracle at most
$2^{O(N^{1-\epsilon}\log N)}$ tables of length $N$ fail to be NO instances.

### 2.4 Errorless average-case zero knowledge (convention note)

We follow [HN24, Definitions 4.1, 4.2, 4.4, 5.13 and 5.14 and the proof of Theorem 5.15, ECCC PDF pp. 17–18 and
26–27]. [HN24, Definition 5.13] reads in full (ECCC PDF p. 26; notation transcribed):

> "An average-case interactive proof system $(P,V)$ for a distributional problem $(\Pi,\mathcal D)$ is an interactive
> proof system satisfying the following: • (Completeness) For every $n,\delta^{-1}\in\mathbb N$ and every
> $x\in\Pi_{yes}\cap\mathrm{supp}(\mathcal D_n)$,
> $\Pr_{P,V}[\langle P,V(1^{\delta^{-1}})\rangle(1^n,x)\in\{1,\perp\}]\ge1-\mathrm{negl}(n)$. • (Soundness) For every
> $n,\delta^{-1}\in\mathbb N$, every $x\in\Pi_{no}\cap\mathrm{supp}(\mathcal D_n)$, and every prover $P^*$,
> $\Pr_{P,V}[\langle P^*,V(1^{\delta^{-1}})\rangle(1^n,x)\in\{0,\perp\}]\ge1-\mathrm{negl}(n)$. • (Average-case
> requirement) For every $\delta^{-1}\in\mathbb N$, every prover $P^*$, and for every sufficiently large
> $n\in\mathbb N$,
> $\Pr_{x\sim\mathcal D_n}[\Pr_{P^*,V}[\langle P^*,V(1^{\delta^{-1}})\rangle(x)=\perp]\ge2/3]\le\delta$.
> An average-case interactive argument system is defined in the same manner as above except that $P^*$ is restricted
> to be a nonuniform polynomial-time prover. We may omit $1^n$ from the input for readability."

So the abort bound of the average-case requirement holds for every prover strategy $P^*$, fixed before the length.
For proof systems $P^*$ is unrestricted; only the argument version restricts it to nonuniform polynomial-time provers.
Theorem 4 (Section 6.2) applies the bound to one unbounded prover, which this quantifier allows.

For argument systems two further points matter.
- *Which clauses the restriction covers.* The last sentence of the definition restricts $P^*$ without naming a
  clause, and $P^*$ occurs both in the soundness clause and in the average-case requirement. We read the restriction
  as applying to both. The other reading applies it to soundness only, as in the computational soundness of [HN24,
  Definition 4.1].
- *The designated prover.* [HN24, Definition 4.1] (ECCC PDF p. 17) bounds the rounds and the verifier, and asks
  computational soundness "for every $x\in\Pi_{no}$ and every nonuniform polynomial-time algorithm $P^*$". It puts no
  efficiency requirement on the designated prover $P$. Efficient provers are a separate notion, for problems in NP
  [HN24, Definition 4.4, ECCC PDF p. 18].

So in our reading, when the designated prover of an argument system is not efficient, the average-case requirement
bounds the abort probability of every efficient prover but says nothing about that of $P$ (condition H below).
Theorem 8 applies the requirement only to one uniform polynomial-time prover, so it holds under either reading.

[HN24, Definition 5.14] asks the system to be "statistically (resp. computationally) zero-knowledge on
$(\Pi_{yes}\cup\Pi_{no})\cap\mathrm{supp}(D)$ with the following exception: For every $\delta^{-1}\in\mathbb N$, an
honest-verifier simulator S outputs ⊥ (with a negligible error) if and only if
$\Pr_{P,V}[\langle P,V(1^{\delta^{-1}})\rangle(x)=\perp]\ge 2/3$." The zero-knowledge condition it refers to is
[HN24, Definition 4.2] (ECCC PDF p. 17; notation transcribed):

> "An interactive proof (or argument) system $(P,V)$ for a promise problem $\Pi$ is said to be statistically (resp.
> computationally) zero-knowledge if for every polynomial-time randomized verifier $V^*$, there exists a
> polynomial-time randomized algorithm $S^*$ such that $\{S(x,\alpha)\}_{x,\alpha}$ is statistically (computationally)
> indistinguishable from $\{\mathrm{view}_{V^*}(\langle P,V^*(\alpha)\rangle(x))\}_{x,\alpha}$ for $x\in\Pi_{yes}$ and
> advice $\alpha\in\{0,1\}^{\mathrm{poly}(|x|)}$."

Definition 4.2 then defines the honest-verifier version, with $V$ in place of every $V^*$, and says: "We call the
simulator with respect to V an honest-verifier simulator." So each verifier has its own simulator, and the exception
of Definition 5.14 names only the honest-verifier simulator. We use two conditions.
- **Condition M.** For every polynomial-time verifier other than $V$, its simulator simulates its views on every
  promised YES input in the support, including the inputs on which the honest-verifier simulator outputs $\perp$. For
  those verifiers this is the literal text with the NO side dropped. So the class defined with condition M contains
  the class defined by the literal text, and an exclusion under condition M is an exclusion from the classes as
  defined.

  Condition M is strong. Applied to the verifier $V'$ that flips a fair coin and follows $V$ on heads (Section 6.6),
  it gives an honest-verifier simulator on every YES input, flagged or not: run the simulator of $V'$ until its view
  shows heads. So under condition M the exception of Definition 5.14 constrains only the flag. The H branch of
  Theorem 8 covers the relaxation in which every verifier is exempt on flagged inputs.
- **Condition H (honest abort bound).** At the lengths considered, the inputs $x$ with
  $\Pr_{P,V}[\langle P,V(1^{\delta^{-1}})\rangle(x)=\perp]\ge2/3$ have mass at most $\delta+o(1)$ under
  $\mathcal D$. For proof systems this is the average-case requirement applied to $P$. For argument systems, in our
  reading of Definition 5.13, it follows if $P$ is itself a nonuniform polynomial-time prover; in the other reading it
  is part of the definition. The proof sketch of [HN24, Theorem 5.15] (ECCC PDF p. 27) uses it. There their
  algorithm $M$ (not our condition M) runs the honest-verifier simulator, and the sketch says: "By the average-case
  requirement of $(P,V)$, the algorithm $M(x,1^n,1^\gamma)$ outputs ⊥ with probability at most $1/\gamma$ over
  $x\sim D_n$."

For the flag and the NO side, Definition 5.14 admits three readings. This is a convention note, not an error in
[HN24].

- *(i) Literal: honest views are simulated on promised NO inputs too.* Then $\mathrm{AvgCZK}$ is contained in errorless
  $\mathrm{AvgBPP}$:
  - *The decision procedure.* Run the simulator and output $\perp$ if it does. Otherwise recompute the verifier's
    decision from the simulated view (an efficient test of the view) and output it.
  - *Errorless.* By completeness and soundness, the answer is wrong only with negligible probability.
  - *Few aborts.* On an unflagged input, the verifier's own decision is $\perp$ with probability below $2/3$, up to
    negligible terms. Repeating and taking the first answer other than $\perp$ makes the $\perp$ probability small.

  Now suppose a one-way function secure against P/poly exists. Then item 3 holds, by [HN24, Theorem 2.1]
  ($1\Rightarrow3$). But uniform GapMCSP is not in errorless AvgBPP. An errorless heuristic would give a natural
  property [RR97] that breaks the pseudorandom functions built from the one-way function by [HILL99] and [GGM86], with
  key length $N^{\epsilon/c}$ for a suitable constant $c$.

  So under this reading, the implication $3\Rightarrow4$ would imply that no one-way function secure against P/poly
  exists, which is an open question. It could not then be the step that [HN24] call trivial: "Item 3 ⇒ Item 4 is
  trivial" [HN24, §5.5, PDF p. 27], and "Item 3 implies Item 4 just because an average-case problem is easier than its
  worst-case counterpart" [HN24, PDF p. 4]. Also, [HN24, Definition 4.2] simulates only on YES inputs.

  The containment argument above is made for proof systems. For arguments, recomputing the decision on a simulated NO
  view needs the honest prover to be sound on NO inputs, and the bound on $\perp$ needs condition H, so the collapse
  is not automatic. Reading (i) implies condition M.
- *(ii) Adopted: the literal text without the NO side.* The abort flag is correct on all promised inputs in the
  support; the honest-verifier simulator simulates honest views on unflagged YES inputs; and condition M holds. This
  reading is consistent with both remarks (a worst-case protocol never outputs $\perp$, and Definition 4.2 simulates
  every verifier on YES inputs) and with the proof of [HN24, Theorem 5.15], which uses only the honest-verifier
  simulator.
- *(iii) The flag is required to be correct on YES inputs only.* This trivializes the honest-verifier part of the
  target. Take the protocol where the prover sends a circuit of size $N^\epsilon$, the verifier checks it and outputs
  $\perp$, and the honest-verifier simulator always outputs $\perp$. That part of the definition is then met by every
  NP problem whose YES set has negligible mass. Condition M is not met in general: a verifier that follows $V$ sees
  the circuit on flagged YES inputs, so its simulator must produce one. The proof of [HN24, Theorem 5.15] uses flag
  correctness on the NO-dominated support.

**Theorem 4 holds under readings (i) and (ii).** It uses only the flag on promised inputs and honest-verifier
simulation on unflagged YES inputs, and reading (i) defines a smaller class. We use only $\delta=1/16$, the fixed
honest verifier with empty auxiliary string, and one uniform polynomial-time distinguisher (Section 6.2). So Theorem 4
holds also when indistinguishability is required only against uniform distinguishers. A simulator advice string of
length at most $N^{\alpha}$ for any $\alpha<\epsilon$ is covered by the leakage bound in the proof; longer secret
simulator advice is not.

Theorem 4 does not use condition M. So it also holds under the relaxation in which every verifier, not only the
honest one, is exempt from simulation on flagged inputs. That relaxation is not a reading of the text. For arguments
without condition H it makes the average-case classes trivial at $A$ (Section 6.6, Remark 1).

**Theorem 8 holds under condition M, and under condition H with readings (i)–(ii).** The M branch uses neither the flag
nor the honest-verifier simulator. So it holds under each of readings (i)–(iii) together with condition M, for proofs as
well as arguments; under reading (iii) with condition M it gives the conclusion of Theorem 4. The H branch uses the flag
on promised inputs and honest-verifier simulation as Theorem 4 does, so it holds under readings (i) and (ii). Under
reading (iii) with condition H but without condition M, the class contains $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)$.
The protocol described under (iii) flags exactly the YES inputs, which have negligible mass under $U$, so it meets
condition H. Both branches use one uniform polynomial-time distinguisher. Simulator advice of $O(\log N)$ bits is
covered by the leakage bound in the proof; longer secret simulator advice is not.

**Knowledge complexity.** We use [HN24, Definition 2.2, ECCC PDF p. 5]: honest-verifier views on YES inputs are
simulated, up to computational indistinguishability, by an efficient simulator that also receives a hint
$\kappa_n(x,r)\in\{0,1\}^{k(n)}$, where $r$ is the simulator's random tape. So $k$ is integer-valued. Our proof allows
the hint to have at most $k$ bits and to depend arbitrarily on the input, the simulator's random tape and the oracle.

## 3. The oracle

Independently for each $n\ge1$ (the *block* $n$):

- Choose a uniform set $H_n$ of $V=2^n$ distinct *valid keys* in $\{0,1\}^{3n}$. A validity query answers whether a
  given $3n$-bit string is in $H_n$. There is no enumeration of $H_n$.
- Each valid $h$ independently gets a fair hidden bit $\eta_h$ and two *rows* $F_{h,0},F_{h,1}$ from $4n$ bits to $4n$
  bits. Row $\eta_h$ (the *high row*) is a uniform permutation. The other row (the *low row*) uses a fresh uniform
  $V$-element set $S_h\subseteq\{0,1\}^{4n}$ of labels: writing an input as a $3n$-bit prefix and an $n$-bit suffix,
  for each prefix independently choose a uniform bijection from suffixes onto $S_h$. So the low row has image exactly
  $S_h$, of density $2^{-3n}$.
- A query specifies $n$ in unary, the full address, and for a row bit the side, the input and the bit position.
  Invalid or malformed queries answer zero. There is no query for $\eta_h$ or for $S_h$, and only forward evaluation of
  the rows.

Separately, $A$ contains an ordinary TQBF oracle, with no access to the tables. All choices are independent subject to
these rules.

**The language.** $L$ accepts exactly the valid keys $h$ with $\eta_h=1$. Strings of length not divisible by 3 and
invalid strings are rejected.

## 4. Theorem 1

### 4.1 Membership

*NP and coNP.* If $\eta_h=1$, the low row is $F_{h,0}$, and any two inputs with the same suffix image under
different prefixes collide; a collision on side 0 certifies membership. If $\eta_h=0$, side 0 is a permutation and has
no collision. Symmetrically, a collision on side 1 certifies non-membership of a valid key. Validity is checked
directly.

*NISZK.* On a valid key, with a uniform $4n$-bit reference string $y$, the prover sends $z$ with $F_{h,1}(z)=y$. If
$\eta_h=1$, $F_{h,1}$ is a permutation, so completeness is perfect, and the simulator outputs $(F_{h,1}(z),z)$ for a
uniform $z$, which has exactly the real joint law. If $\eta_h=0$, $F_{h,1}$ has image $S_h$, so $y$ has a preimage
with probability $2^{-3n}$ against any prover. Exchanging the sides gives coNISZK; invalid keys are handled directly.

*SZK against all verifiers: [GSV98] written out relative to $A$.* The relativization is the content here, so we give
the case we need in full. The verifier rejects strings that are not valid keys (one validity query), and decides
blocks $n<2$ by reading them completely. Fix a valid key $h$ of block $n\ge2$ and write $F=F_{h,1}$.

1. *Base protocol $\Pi_1$.*
   - *The protocol.* The verifier sends a uniform $y\in\{0,1\}^{4n}$, and the prover returns $z$. The verifier accepts
     iff $F(z)=y$, which takes $4n$ oracle queries.
   - *If $\eta_h=1$.* $F$ is a permutation. Completeness is perfect, and $(F(z),z)$ for uniform $z$ is an exact
     honest-verifier simulation.
   - *If $\eta_h=0$.* The image of $F$ is $S_h$, of size $2^n$, and no prover succeeds unless $y\in S_h$.
   - *Why it is not enough.* $\Pi_1$ is public-coin, but a cheating verifier may choose $y$ as a function of $h$ and
     $A$, and so learn preimages it cannot compute.
2. *Random selection [GSV98, Proposition 1].*
   - *The protocol.* For polynomials $q,\ell$ in a parameter $n$, with $\ell>n$, $\mathrm{RS}_{q,\ell}(n)$ is a
     two-round public-coin protocol between Arthur and Merlin with output $\alpha\in\{0,1\}^\ell$:
     - Arthur sends a random function $f$ from a hash family of [DGW94];
     - Merlin names a cell of $f$; the honest Merlin picks it uniformly;
     - Arthur sends a uniform element $g$ of that cell, an affine map from $\{0,1\}^\ell$ to $\{0,1\}^{\ell-n}$;
     - Merlin sends a uniform $\alpha\in g^{-1}(0)$, or $0^\ell$ if this set is empty.

     The honest parties use no oracle.
   - *What [GSV98, Proposition 1] states.* Among other properties:
     - *Soundness:* for every Merlin strategy and every set $S\subseteq\{0,1\}^\ell$, the output lies in $S$ with
       probability at most $2^n|S|/2^\ell+1/q$.
     - *Strong simulability:* there is a black-box simulator $S_{\mathrm{RS}}$, running in time $\mathrm{poly}(n)$,
       with the following property. For every deterministic Arthur strategy $A^*$, consider the pair (Arthur's view of
       an execution of $A^*$ with the honest Merlin, its output $\alpha$). It is within statistical distance
       $2^{-\Omega(n)}$ of $(S_{\mathrm{RS}}^{A^*}(\alpha),\alpha)$ for uniform $\alpha\in\{0,1\}^\ell$.
   - *Source of the proof.* [GSV98] prove the proposition in their Section 5. The soundness part rests on [DGW94,
     Prop. 1] ("a cheating Merlin can cause at most a 1/q statistical difference from the uniform distribution on
     H", as quoted in [GSV98]), which we have not read. [GSV98] refer for [DGW94] to Part 1 of [DGOW95].
3. *The protocol $\bar\Pi$.* One *run* executes $\mathrm{RS}_{6,4n}(n)$ with the verifier as Arthur, obtaining
   $\alpha\in\{0,1\}^{4n}$; then the prover sends $\beta$, and the verifier accepts the run iff $F(\beta)=\alpha$. The
   protocol $\bar\Pi$ consists of $n$ sequential runs, with fresh coins for both parties, and accepts iff every run
   accepts.
   - *Completeness* is perfect. If $\eta_h=1$, $F$ is a permutation, so every $\alpha$, including $0^{4n}$, has a
     preimage.
   - *Soundness.* If $\eta_h=0$, a run accepts only if $\alpha\in S_h$. Soundness with $S=S_h$ bounds this by
     $2^n\cdot2^n/2^{4n}+1/6=2^{-2n}+1/6$. The bound holds for every prover strategy and conditioned on any history of
     the earlier runs, because the verifier's coins in each run are fresh. So the soundness error of $\bar\Pi$ is at
     most $(1/6+2^{-2n})^n\le4^{-n}$.
   - *Zero knowledge against every verifier: the simulator.* Fix $A$, a probabilistic polynomial-time verifier $V^*$
     with access to $A$, and an auxiliary input $w$. The simulator picks coins $c$ for $V^*$ uniformly. Then, for each
     run $j$ in turn, it:
     - samples a uniform $\beta_j$ and sets $\alpha_j=F(\beta_j)$;
     - runs $S_{\mathrm{RS}}$ on $\alpha_j$, with Arthur's strategy given by $V^{*A}(h,w;c)$ continued from the
       transcript so far;
     - appends the result and $\beta_j$.

     It outputs $c$ and the transcript.
   - *Zero knowledge: the error.* Given the history, $V^{*A}(h,w;c)$ is a deterministic Arthur strategy, so Strong
     simulability applies to it. In a real run, $\beta_j$ is the unique preimage of $\alpha_j$, so a function of
     $\alpha_j$; in the simulation, $\alpha_j=F(\beta_j)$ for uniform $\beta_j$ is uniform. So, conditioned on the
     history, the real and simulated contributions of run $j$ to the view are within $2^{-\Omega(n)}$. The honest
     prover uses fresh coins in each run, so the later runs are the same randomized function of the history in both
     cases. A hybrid argument over the $n$ runs bounds the distance between the simulated and the real view by
     $n2^{-\Omega(n)}$, which is negligible in $|h|=3n$.
   - *Zero knowledge: efficiency.* The simulator runs in strict polynomial time and calls $V^*$ a fixed polynomial
     number of times. It depends on $V^*$ and $w$ only through these calls.

*Why this relativizes.* Every probability bound above is information-theoretic and holds for each fixed oracle:
- *Soundness* of Proposition 1 holds for every Merlin strategy and every set $S$, in particular for $S_h$, which is
  defined from $A$.
- *Strong simulability* holds for every deterministic Arthur strategy, with no bound on its complexity, in particular
  for one that queries $A$.
- *The simulator* uses $V^*$ only through its next-message function, which it evaluates with its own access to $A$.
  Otherwise it uses $A$ only to evaluate $F$.
- No step uses the code of $V^*$, a circuit for $A$, or an expansion of a table.

So $L\in\mathrm{SZK}^A$, with perfect completeness, negligible soundness error, and one black-box simulator for every
verifier and auxiliary input, as [HN24, Definition 4.2] requires. The same argument with side 0 gives
$\overline L\in\mathrm{SZK}^A$.

[GSV98, Theorem 3] gives the transformation for every honest-verifier public-coin protocol. We apply it only to the
$n$-fold sequential repetition of $\Pi_1$, an $n$-round honest-verifier public-coin protocol. The simulator above is
the outer simulator of [GSV98, Section 6]. The hybrid argument above is the induction that [GSV98, Claim 6.1] states
and defers to the full version; we gave it in full for this case. CZK membership of $L'$ in Corollary 2 depends on this
step (through $\mathrm{SZK}\subseteq\mathrm{CZK}$).

*Statistical Difference (not used).*
- *Side 0.* Side 0 also maps $L$ itself to Statistical Difference relative to $A$. In [SV03, Section 3.1], YES pairs
  are at distance above $2/3$ and NO pairs below $1/3$. The pair $(F_{h,0}(U_{4n}),U_{4n})$ is at distance
  $1-2^{-3n}$ when $\eta_h=1$ and $0$ when $\eta_h=0$, and invalid keys map to $(U_{4n},U_{4n})$.
- *Side 1.* Side 1 maps $\overline L$ in the same way.

We do not use this route.

### 4.2 Hardness, including advice

Condition on all key sets and on all blocks other than $n$. The TQBF gates are independent of the tables. Fix a
deterministic circuit of size $\sigma$, hence with at most $\sigma$ wired probes, and give it full row replies (an
upper bound). For a fresh test key, even conditioned on every other key's rows, the circuit predicts its bit with
probability at most
$$
 \tfrac12+O(\sigma^2/V).
$$
Compare with two independent permutations. Repeated probes are memoized. A new suffix under a prefix already probed in
the low row avoids that prefix's earlier labels; its chance to repeat a label from another prefix is at most
$\sigma/(V-\sigma)$. Until such a repeat, the distinct labels are uniform by symmetry, even under adaptive probes,
because $S_h$ is a uniform $V$-subset. In the comparison experiment the hidden bit is independent of the transcript.

To handle advice, take $\sigma=n^a$ for a fixed $a$. Test on $\ell=\lfloor V/(100(\sigma+1))\rfloor$ sequential keys,
each uniform among those not yet touched. After each test, reveal and discard that key and every valid key of block
$n$ addressed during the test; at most $V/100$ keys are discarded in total. Adaptive revelation leaves the untouched
rows independent. Each conditional success probability is at most $0.51$ eventually, so empirical success above $0.55$
has probability $\exp(-\Omega(\ell))$ by bounded martingale differences. Conversely, on a table where the circuit has
accuracy at least $0.60$ on valid keys, at each step its conditional success over the next test key is at least
$0.59$ (at most $V/100$ keys were discarded), so it passes $0.55$ with probability at least $1-\exp(-\Omega(\ell))$.
Hence the probability of such a table is $\exp(-\Omega(\ell))$ for each circuit. Item 1 then holds almost surely, by
three steps:
- a union bound over the $2^{O(\sigma\log(n+\sigma))}$ circuits of size $\sigma$ on $3n$ inputs;
- summation over $n$;
- intersection over the countably many $a\in\mathbb N$.

A $\mathrm{BPP}^A$ machine correct on every input would, for some fixing of its coins, have accuracy at least $2/3$
under the valid-key law; that fixing is a polynomial-size oracle circuit. So $L\notin\mathrm{BPP}^A$. Fairness and
concentration also give at least $V/3$ keys of each sign eventually.

### 4.3 The auxiliary-input one-way function

*The family.* Indices of every length $\nu\ge4$ are used.
- *Well-formed indices.* Put $n=\lfloor\nu/4\rfloor$. A well-formed index of length $\nu$ is
  $z=(h,i,0^{\nu-3n-1})$ with $h\in\{0,1\}^{3n}$ and $i\in\{0,1\}$.
- *Evaluation.* $f_z$ maps $x\in\{0,1\}^\nu$ to $F_{h,i}(x_1\cdots x_{4n})$, followed by the at most three bits
  $x_{4n+1}\cdots x_\nu$, passed through.
- *Malformed indices.* On these $f_z$ is the identity.
- *High indices.* The high indices of length $\nu$ are the $2^n$ indices $(h,\eta_h,0^{\nu-3n-1})$ with $h\in H_n$.
  So every index length $\nu\ge4$ has high indices.

*Hardness against uniform inverters.* Take a high index, and condition on every other row and on the designation of
the high side. A uniform image is then a uniform target independent of the permutation, and the passed-through bits
carry no information about the row. By deferred exposure, an inverter with $q$ probes succeeds with mean probability
at most $(q+1)/(2^{4n}-q)$, counting its final guess. Apply Markov's inequality at $2^{-n}$, and a union bound over the
$V$ high rows of block $n$ and its four index lengths $4n,\dots,4n+3$. This gives failure probability at most
$4(q+1)2^{2n}/(2^{4n}-q)$, which is summable for each polynomial $q$. Now intersect over the countably many uniform
inverters. Almost surely, for every uniform inverter, at all large $\nu$, every high index of length $\nu$ has
inversion probability below $2^{-\lfloor\nu/4\rfloor}$.

This is [HN24, Definition 4.6] for uniform adversaries, and it implies [Nan21, Definition 6]. It proves item 2
directly; [OW93, Theorem 1] is not needed, and the construction is consistent with it. Theorem 7 (Section 6.5)
extends the hardness to oracle circuits of size $2^{\nu/32}$. The hard indices are not efficiently findable, as
Ostrovsky and Wigderson already allow [OW93, pp. 2–3].

### 4.4 No ordinary one-way function

Fix a uniform function machine $f$ running in time at most $N^e$ on $N$ bits, and an integer $c>0$. Put
$\lambda_N=\lceil(e+c+5)\log_2(N+2)\rceil$. The inverter:

1. queries every address and every row entry in blocks $n\le\lambda_N$, in time $2^{O(\lambda_N)}=\mathrm{poly}(N)$,
   and defines the *truncated* function, which answers zero on all larger blocks;
2. counts preimages of the target under the truncated function at every successive prefix, by a polynomial-space
   enumeration with the explicit small tables, one TQBF query per count bit (TQBF calls inside $f$ compose, since
   polynomial space composes);
3. unranks a uniform preimage up to statistical error $2^{-N}$ by reducing a uniform $2N$-bit integer modulo the
   positive count, with an arbitrary fallback at count zero.

Conditional on the retained data, the truncated trace is independent of larger key sets. Valid keys of block
$n>\lambda_N$ have density $2^{-2n}$, so the expected fraction $\delta_N$ of inputs on which $f$ addresses an omitted
valid key is at most $N^e2^{-2\lambda_N}$. By Markov's inequality and summability, almost surely $\delta_N\le
N^{-c-2}$ eventually. With an ideal truncated challenge and exact unranking, the returned input is marginally uniform;
coupling the true challenge with the same original input, the original and the returned inputs each touch an omitted
valid address with probability at most $\delta_N$. So the inversion failure is at most $2\delta_N+2^{-N}$.
Intersecting the probability-one events over machines and $c$ gives, for each precision, a uniform inverter of running
time $N^{O(e+c)}$ that succeeds at all large lengths. This proves item 3. The inverter returns near-uniform preimages,
so it is also a distributional inverter. It cannot be applied with a valid key fixed in advance; that is exactly the
gap between items 2 and 3.

## 5. Corollary 2, Proposition 3 and consistency

**Proof of Corollary 2.** Membership of $L'$ follows from that of $L$ by the trivial reduction that drops the last
$|x|\bmod 3$ bits. For $L'\notin\mathrm{i.o.P}^A/\mathrm{poly}$: a circuit of size $m^a$ for $L'$ at length
$m=3n+i$, $0\le i<3$, gives one for $L$ at length $3n$ of size at most $n^{a+1}$ by fixing the ignored bits; such
circuits do not exist at any large $n$ by Theorem 1 item 1, so $L'$ is hard at all large lengths. The one-way function
clause is Theorem 1 item 3. In [HN24, Theorem 2.1], item 1 is false at $A$ and the conjunct
$\mathcal C^A\not\subseteq\mathrm{i.o.P}^A/\mathrm{poly}$ of items 3 and 4 is true; so any relativizing proof that
this conjunct alone implies item 1 is impossible. $\square$

**Inhabitation.** The conjunction "$\mathcal C\not\subseteq\mathrm{i.o.P/poly}$ and no one-way function secure
against P/poly" holds at $A$ and fails relative to a TQBF oracle (where these classes collapse to $\mathrm P$); so the
barrier is not vacuous.

**Proposition 3 (samplable laws).** With probability one over $A$, the following holds for every probabilistic
polynomial-time oracle sampler $D$ that outputs a string of length $3k$ on input $1^k$: $\Pr[D^A(1^k)\in H_k]<2^{-k}$
at all large $k$. Hence:
- the uniform law on valid keys is not $A$-samplable, even approximately;
- for every $A$-samplable ensemble $\mathcal D$, the pair $(L,\mathcal D)$ has an errorless deterministic
  polynomial-time heuristic. It answers 0 on invalid strings (one validity query) and $\perp$ on valid ones, so it
  answers $\perp$ with probability below $2^{-k}$ at all large lengths $3k$. At the finitely many smaller lengths it
  decides $L$ by reading the blocks completely.

In particular $L\in\mathrm{AVBPP}^A$ in the sense of [OW93], where $\mathcal D_n$ is a law on $\{0,1\}^n$ and an
algorithm must be correct with probability at least $3/5$.

*Proof.* Fix a sampler with running time $q(k)$.
1. *Replaced trace.* Follow its trace with block $k$ replaced by the all-invalid table (zero answers). Until the trace
   queries a valid key of block $k$, the true and replaced traces agree. The replaced trace, including its output, is
   independent of $H_k$.
2. *Mean bound.* Each of its at most $q+1$ addresses and outputs is a valid key with probability $2^{-2k}$. So
   $\mathbb E_A\Pr[D^A(1^k)\in H_k]\le(q(k)+1)2^{-2k}$.
3. *Almost sure bound.* Markov's inequality at $2^{-k}$ gives failure probability at most $(q(k)+1)2^{-k}$, which is
   summable. Intersect over the countably many samplers. $\square$

For samplers whose output length varies, run the same argument on the blocks above
$\lambda_n=\lceil c\log_2(n+2)\rceil$, where $1^n$ is the sampler's input. Read the blocks up to $\lambda_n$
completely, as in Section 4.4. For a constant $c$ depending on the sampler's running time, this gives the same
conclusion with $\perp$-probability below $n^{-2}$.

**Consistency with [OW93, Theorem 2].** [OW93, Theorem 2, p. 3] (informal there) states that if uniform one-way
functions do not exist, then zero knowledge is in AVBPP, that is, easy on average over every samplable distribution.
Their p. 4 remark extends it to honest-verifier zero knowledge.
- *What holds at $A$.* There is no uniform one-way function (Theorem 1 item 3) and $L\in\mathrm{SZK}^A$. Proposition 3
  confirms $L\in\mathrm{AVBPP}^A$ directly, without assuming that [OW93, Theorem 2] relativizes.
- *Where the hardness sits.* The hardness of Theorem 1 is on the uniform law over valid keys, which no $A$-sampler
  produces.
- *Consequence.* Consider a relativizing argument that derives, from worst-case hardness of a language in SZK,
  hardness of the same language on some samplable law. At $A$ it would give a samplable law on which $L$ is hard,
  contradicting Proposition 3. So such an argument fails at $A$.

**Remark (relativized Pessiland).** Relative to $A$ no one-way function exists (Theorem 1 item 3), and
$\mathrm{DistNP}^A\not\subseteq\mathrm{AvgP}^A$. To see the second claim, let $\mathrm{MCSP}^A[N^\epsilon]$ be the
total language of tables with an $A$-circuit of size at most $N^\epsilon$.
- *The language.* It contains every YES instance of $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ and no NO instance, so an
  errorless heuristic for it is one for the gap problem. By Corollary 6, $(\mathrm{MCSP}^A[N^\epsilon],U)$, which is
  in $\mathrm{DistNP}^A$, is not in infinitely-often errorless $\mathrm{AvgBPP}^A$.
- *From AvgP.* An average-polynomial-time algorithm, stopped at a suitable polynomial clock, is an errorless heuristic
  of that kind. No assumption that a published theorem relativizes is needed.
- *A second derivation.* [HN22, Theorem 3, p. 25:4] reads: "If DistNP ⊆ AvgP, then there is no auxiliary-input
  one-way function. Furthermore, this result is relativized." Auxiliary-input one-way functions exist relative to $A$
  (Theorem 1 item 2 and Theorem 7), so their theorem gives the same conclusion. We did not compare their definitions
  of AvgP and of auxiliary-input one-way functions with ours in detail.

So $A$ is a relativized Pessiland in Impagliazzo's sense in which auxiliary-input one-way functions exist. [RS22]
construct relativized Pessilands, so named there, without auxiliary-input one-way functions. The oracle of [HN22] is
also errorless-hard with auxiliary-input one-way functions, and there DistNP is easy for error-prone heuristics
(Section 8).

## 6. Theorems 4, 5, 7 and 8 and Corollary 6

### 6.1 Test tables and three estimates

Fix $0<\epsilon<1/2$ and a rational $\beta\in(0,\epsilon)$ (for Theorem 5, $\alpha<\beta<\epsilon$). For a table
length $N=2^\ell$ put $m=\lceil N^\beta\rceil$. The *truncated oracle* keeps the TQBF part and all blocks of index
below $m$, and answers zero on all others. (It may be enormous; we never compute it efficiently.)

For a valid $h$ in block $m$, let $X_h\in\{0,1\}^N$ be the first bits of the high row $F_{h,\eta_h}$ at the $N$
zero-extended $\ell$-bit arguments, in order. Hardwiring $h$ and the side gives an oracle circuit with $O(m+\ell)$ wires
up to logarithmic factors, so every $X_h$ is a YES instance eventually. Conditioned on the retained oracle and on the
block's key set and signs, the $X_h$ are independent across $h$, and each law is within total variation
$\binom N2 2^{-4m}$ of $U_N$ (compare the permutation outputs with independent uniform labels before taking first
bits). By the counting bound of Section 2.3, uniform tables are NO instances except with probability
$2^{-N+o(N)}$.

Fix a uniform verifier $V$, simulator $S$, tolerance and polynomial time bounds. All estimates hold almost surely
eventually; $o(1)$ denotes losses tending to zero along table lengths.

1. *(Averaging.)* For any fixed score $f(x)\in[0,1]$ defined from the retained oracle alone, the mean of $f(X_h)$ over
   valid $h$ equals the uniform mean $\mathbb E_{U_N}f$ up to $o(1)$: the conditional variance of the empirical mean is
   at most $2^{-m}$; apply Chebyshev at $1/N$, the total-variation bound and summability. This is used only for the
   finitely many scores below per pair $(V,S)$, not for tests chosen after seeing the block.
2. *(Hits.)* Run $S$ followed by a replay of $V$ on the proposed view, counting all queries of both and rejecting
   malformed views. A *hit* is any query addressing a valid key of an omitted block, even when the answer is zero. For
   independent uniform $x$ the expected hit probability is at most $q2^{-2m}$ for $q$ probes, following the truncated
   trace until first contact. For $x=X_h$ with uniform valid $h$ the same bound $q2^{-2m}$ holds. Mark a uniform
   valid address before revealing the key set. Its high row, hence $x$, is independent of the addresses, and
   conditioned on the retained data and $x$ the key set is still a uniform $2^m$-subset. So each fixed address of
   block $m$ is valid with probability exactly $2^{-2m}$, and one of a later block with smaller probability. For the
   knowledge version take a union over all hint strings of length at most $m$ on the same random tape, at cost at most
   $2^{m+1}$; this covers hints that depend arbitrarily on $x$, the tape and $A$. Markov's inequality and summability
   make the mean hit probabilities $o(1)$. In particular the real and truncated flag probabilities of $S$ agree in mean
   up to $o(1)$, on both distributions.
3. *(Value of the truncated game.)* Let $v(x)$ be the maximum, over prover strategies, of the probability that $V$
   outputs in $E=\{1,\perp\}$ when $V$ and the prover use the truncated oracle (for Theorem 5, $E=\{1\}$). Take the
   lexicographically first maximizing deterministic strategy; it exists by finiteness, even for private verifier
   coins, and uses only the retained oracle and $x$. For uniform $x$ the mean probability that the true verifier,
   against this strategy, hits an omitted valid key is $o(1)$ by the same trace argument. So
   $\mathbb E_{U_N}v\le\mathbb E_{U_N}[\text{true probability of }E\text{ against this prover}]+o(1)$. This is one
   unbounded prover for all inputs and lengths, which the proof-system quantifier allows. Estimate 1 applies to $v$.

Intersect over machines, clocks and rational $\beta$. In the leakage union the hint length is fixed by $\beta$, so no
intersection over leakage functions is needed.

The estimates depend on $\beta$ (through $m$), on the machines and on the clocks, but not on $\epsilon$ or $\alpha$.
Whether $X_h$ is a YES instance and whether a uniform table is a NO instance are deterministic facts once
$\beta<\epsilon$ is fixed. So one probability-one event, the intersection over the countably many rational
$\beta\in(0,1/2)$, machines and clocks, serves all real $0<\alpha<\epsilon<1/2$ at once. Given $\epsilon$ (and
$\alpha$), choose a rational $\beta$ with $\beta<\epsilon$ (and $\alpha<\beta$).

### 6.2 Proof of Theorem 4

Suppose $(V,S)$ is an errorless AvgCZK system for $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)$ with $\delta=1/16$, under
reading (i) or (ii) of Section 2.4, at all lengths of some infinite set.

*Few flagged keys.* On uniform tables the flag has mean at most $\delta+o(1)$, by the abort condition for the honest
prover, the promise density and flag correctness. By estimates 1 and 2 applied to the truncated flag probability, at
most a $\delta+o(1)$ fraction of the test keys $h$ have high honest abort probability on $X_h$.

*Unflagged keys: the real verifier rarely hits.* A distinguisher replays $V$ from a view (input, coins, messages) and
checks the validity of each omitted address it queried. With the validity interface this is a uniform polynomial-time
test, since $m$ is computable from $N$ and the fixed rational $\beta$. On simulated views its mean is $o(1)$ by
estimate 2. A noticeable gap on a sequence of unflagged YES inputs would violate the required simulation. So,
weighted over all test keys, the real honest-verifier hit probability on unflagged keys is $o(1)$. (An
expected-polynomial-time simulator can be truncated by Markov's inequality with fixed error below the constant gaps
used here.)

*Lower bound on the value.* On an unflagged YES input, a prover in the truncated game can follow the true honest
strategy, with its full-oracle information fixed in the strategy tree; until a verifier hit, the two plays agree. The
honest prover leads to an outcome in $\{1,\perp\}$ except with negligible probability. Hence
$$
 \mathbb E_{U_N}v=\mathbb E_h v(X_h)+o(1)\ \ge\ 1-\delta-o(1).
$$

*Upper bound on the value.* On uniform tables (NO except with negligible probability) apply soundness and the abort
condition to the single strategy of estimate 3: acceptance has negligible probability, and outside a $\delta$ fraction
of tables its abort probability is below $2/3$. The abort bound applies to this unbounded strategy because the
average-case requirement of [HN24, Definition 5.13] quantifies over every prover $P^*$, fixed before the length
(Section 2.4). Hence
$$
 \mathbb E_{U_N}v\ \le\ 2/3+\delta/3+o(1).
$$
The two bounds are incompatible when $\delta<1/4$. The argument used the full quantifier over provers; the maximizing
strategy need not be efficient. Arguments need the shorter truncation of Section 6.6 (Theorem 8). $\square$

### 6.3 Proof of Theorem 5, and its reach

Drop flags and aborts, take $E=\{1\}$, and use estimate 2 with the hint union (hints of at most $N^\alpha\le m$ bits).
Completeness and soundness give the lower bound $2/3-o(1)$ and the upper bound $1/3+o(1)$ for the same quantity, a
contradiction. The argument allows an unbounded prover and private coins. It does not give a lower bound for ordinary
(unrelativized) GapMCSP: a commitment-based proof of an ordinary Boolean circuit relation cannot be applied to a
secret oracle address unless the verification of the oracle gate can also be hidden.

*Tightness (elementary; not separately checked).* The protocol in which the prover sends a circuit of size
$N^\epsilon$ and the verifier evaluates it has knowledge complexity $O(N^\epsilon\log N)$ with perfect completeness and
soundness; and taking $m\approx N^\epsilon/\mathrm{polylog}\,N$ keeps $X_h$ a YES instance, so the hint union works up
to about $2m-\log q$ bits. So relative to $A$ the knowledge complexity of $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$ is
$N^{\epsilon\pm o(1)}$.

*Reach: precision, not a barrier between $O(\log n)$ and $n^{\epsilon}$.* [HN24, remark after Theorem 2.4, PDF p. 6]
compose [OW93] with their Theorem 2.4: worst-case CZK hardness gives an AIOWF, which gives NP interactive proofs of
knowledge complexity $n^{\epsilon'}$ for every $\epsilon'>0$. So in the real world, under the hypothesis of
Corollary 2, GapMCSP already has $N^{\alpha}$-knowledge proofs for every $\alpha>0$, by non-relativizing GMW-type means.
Theorem 5 therefore excludes relativizing proofs of a statement that is already proved; it does not separate [HN24,
Theorem 2.3]'s open $O(\log n)$ knowledge target from the known $n^{\epsilon}$ bound. Theorem 7 (Section 6.5) shows
that at $A$ the hypothesis of that known bound holds and its conclusion fails, and locates the failing step.

*CircuitSAT.* Theorem 5 also gives an oracle relative to which $\mathrm{CircuitSAT}^A$ has no interactive proof of
knowledge complexity $O(\log n)$.
- *The problem.* $\mathrm{CircuitSAT}^A$ is satisfiability of circuits with $A$-gates. Plain CNF satisfiability is in
  $\mathrm P^A$, through the TQBF part.
- *The reduction.* The oracle-free Karp reduction maps a table to a circuit that checks a candidate circuit of size
  $N^\epsilon$ against the table on all $N$ inputs.
- *Variable fan-in.* A universal circuit for $A$-circuits of size $s$ simulates each gate with $s$ parallel $A$-gates,
  of fan-ins $1,\dots,s$, and selects the right one.

*Zero knowledge itself.* For knowledge complexity 0 and GapMINKT, a relativization barrier is stated in [RS22, STACS
p. 54:6]. It goes through their oracles without AIOWFs and a relativized [OW93] (Section 1.3). Theorem 5 differs in
three ways:
- it bounds knowledge complexity up to $N^\alpha$, not only zero knowledge;
- it is about GapMCSP;
- it holds at an oracle where AIOWFs exist (Theorem 7), so the route through [OW93] is not available.

### 6.4 Proof of Corollary 6

Let $M$ be a uniform probabilistic polynomial-time scheme with outputs in $\{0,1,\perp\}$ and $\delta\le1/16$, and
suppose that at infinitely many lengths it is (a) errorless on promised inputs (wrong answers with probability $o(1)$)
and (b) of abort probability at least $2/3$ on at most a $\delta$ fraction of uniform tables. Use $M$ as a verifier
that ignores the prover, or compare its truncated output probabilities directly: on $X_h$,
$\Pr[M\in\{1,\perp\}]\ge1-o(1)$; on uniform tables, $\Pr[M\in\{1,\perp\}]\le2/3+\delta/3+o(1)$; hits are bounded by
estimate 2, and estimate 1 transfers the means. Contradiction. $\square$

The constant answer "NO" is a good *two-sided* heuristic for uniform tables, by counting. The obstruction is specific
to the errorless setting, where the rare YES tables must be answered.

### 6.5 Theorem 7: exponential security, and relativized [HN24, Theorems 2.4–2.5]

[HN24, Theorem 2.4] reads: "If there exists an auxiliary-input one-way function secure against P/poly, then NP has an
interactive proof system of computational knowledge complexity $n^\epsilon$ (with negligible completeness and
soundness error) for every constant $\epsilon>0$." [HN24, Theorem 2.5] reads: "If there exist a constant $\epsilon>0$
and an auxiliary-input one-way function exponentially secure against $\mathrm{SIZE}[2^{\epsilon n}]$, then for every
increasing function $k(n)=\omega(\log n)$, NP has an interactive proof system of computational knowledge complexity
$k(n)$ (with negligible completeness and soundness error)." (ECCC PDF p. 6.)

**Theorem 7.** With probability one over $A$:

1. *(Exponential security.)* At all sufficiently large index lengths $\nu$, every high index $z$ of length $\nu$
   (Section 4.3) has the following property. Every oracle circuit of size at most $2^{\nu/32}$, deterministic or
   randomized, given $(z,f_z(x))$ for uniform $x$, outputs a preimage with probability at most $2^{-3\nu/4+3}$. So the
   family of Section 4.3 is an auxiliary-input one-way function in the sense of [HN24, Definition 4.6]:
   - secure against $\mathrm{P}^A/\mathrm{poly}$;
   - exponentially secure against $\mathrm{SIZE}^A[2^{\nu/32}]$, with success at most $2^{-\nu/32}$.
2. *(Relativized [HN24, Theorem 2.4] fails.)* The hypothesis of [HN24, Theorem 2.4] holds relative to $A$, and its
   conclusion fails. Let $L_{1/4}\in\mathrm{NP}^A$ be the language of truth tables that have an $A$-circuit of size at
   most $N^{1/4}$. It has no interactive proof (verifier, prover and simulator relative to $A$) with completeness and
   soundness errors at most $1/3$ and computational knowledge complexity at most $N^{\alpha}$, for any $\alpha<1/4$;
   in particular none of knowledge complexity $N^{1/16}$.
3. *(Relativized [HN24, Theorem 2.5] fails, in one reading.)* The hypothesis of [HN24, Theorem 2.5] holds relative to
   $A$, with their constant $\epsilon=1/32$. Its conclusion fails for $k(N)=\lceil\log_2^2(N+2)\rceil$, if
   "increasing" in that theorem is read as nondecreasing; with $k=\omega(\log n)$ such a $k$ is unbounded.
   - *Why this reading.* Knowledge complexity is integer-valued (Section 2.4), and an integer-valued strictly
     increasing function grows at least linearly. So we take nondecreasing to be the intended reading.
   - *The strict reading.* Under it, every admissible $k$ grows at least linearly, and Theorem 5 says nothing about
     it.
   - *A form that needs no reading.* [HN24, Theorem 6.1], from which their Corollary 6.4 derives Theorem 2.5, has no
     monotonicity hypothesis: "Let s,k: N → N be functions satisfying that s(k(n)) = n^{ω(1)}" (ECCC PDF p. 39). Its
     relativized form fails at $A$ for $k(N)=\lceil\log_2^2(N+2)\rceil$ and $s(m)=2^{\lceil m/\log_2(m+2)\rceil}$.
     Then $s(k(N))=N^{\omega(1)}$. Since $\mathrm{poly}(s(m))\le2^{m/32}$ and $2^{-3m/4+3}=\mathrm{negl}(s(m))$ for
     large $m$, part 1 gives its hypothesis, and Theorem 5 refutes its conclusion for $L_{1/4}$. The proof of [HN24,
     Corollary 6.4] also goes through for nondecreasing $k$. Their $s$ then satisfies
     $s(k(n))\ge n^{\sqrt{k(n)/\log n}}$, which is all Theorem 6.1 needs, and still $\log s(j)=o(j)$.

*Proof of part 1.*
- *Setup.* Fix a block $n$ and a valid key $h$. Condition on all of $A$ except the high row $\pi=F_{h,\eta_h}$, which
  is then a uniform permutation of $\{0,1\}^{4n}$. Let $\sigma=2^{(4n+3)/32}$, which covers the four index lengths
  $\nu\in\{4n,\dots,4n+3\}$.
- *The circuit as an oracle machine.* Take a deterministic oracle circuit of size at most $\sigma$, together with the
  fixed rest of $A$. It is an oracle algorithm that makes at most $\sigma$ queries to $\pi$, one per $A$-gate; we let
  each query read a whole value of $\pi$, an upper bound. Its description, with the index and the passed-through
  bits, fits in $a=10\sigma^2\log_2\sigma$ bits of advice.
- *The instance of [Imp11, Appendix, Theorem 14].* Apply it with $D=R=\{0,1\}^{4n}$, the random bijection $\pi$,
  running time $q=\sigma^2$, advice length $a$, and failure probability $2^{-2n}$ (the $\delta$ of Theorem 14).
- *Why the theorem applies here.* Theorem 14 is stated for oracle machines with access to the random map alone. Its
  proof (through Lemma 15) is a counting argument in which the machine enters only through its at most $q$ queries to
  the map. So it holds unchanged for machines that also have access to a fixed oracle chosen independently of the
  map, here the rest of $A$.
- *One key.* With probability at least $1-2^{-2n}$ over $\pi$, for every advice string, fewer than
  $8e^2q(a+2n)=2^{n/2+O(\log n)}$ targets $r$ satisfy $\pi(C(r))=r$ (the constant $8e^2$ is from the proof of
  Theorem 14). Since $\pi(x)$ is uniform for uniform $x$, every circuit of size at most $\sigma$ inverts on a
  fraction at most $2^{-3.5n+O(\log n)}$ of inputs. A randomized circuit does no better than its best fixing of coins.
- *All keys and all lengths.* A union bound over the $2^n$ valid keys of block $n$ gives failure probability at most
  $2^{-n}$, which is summable. By the Borel–Cantelli lemma the event holds at all large $n$.
- *The bound in terms of $\nu$.* Finally, $2^{-3.5n+O(\log n)}\le2^{-3n}\le2^{-3\nu/4+3}$ for large $n$, as
  $\nu\le4n+3$, and this is at most $2^{-\nu/32}$. $\square$

*Proof of parts 2 and 3.*
- *The hypotheses hold.* By part 1, the family of Section 4.3 satisfies the hypothesis of [HN24, Theorem 2.4] relative
  to $A$ (negligible success for every $\mathrm{P}^A/\mathrm{poly}$ adversary at all large lengths). It satisfies the
  hypothesis of [HN24, Theorem 2.5] with their constant $\epsilon=1/32$. Here we read "exponentially secure against
  $\mathrm{SIZE}[2^{\epsilon n}]$" with the quantifiers of [HN24, Definition 4.6]: for each circuit family of that
  size and each large index length $n$, some index of length $n$ has inversion probability at most $2^{-\epsilon n}$.
  Part 1 gives this at every high index. The paragraph "Which step fails" below also checks the security level that
  the proof of [HN24, Theorem 2.5] uses.
- *The language.* $L_{1/4}\in\mathrm{NP}^A$: a witness is the circuit, checked on all $N$ inputs. Every YES instance of
  $\mathrm{Gap}_{1/4}\mathrm{MCSP}^A$ is in $L_{1/4}$, and no NO instance is (as $N^{3/4}>N^{1/4}$). So an interactive
  proof for $L_{1/4}$ is one for $\mathrm{Gap}_{1/4}\mathrm{MCSP}^A$, with the same errors and knowledge complexity.
- *The contradiction.* Theorem 5 with $\epsilon=1/4$ excludes knowledge complexity at most $N^\alpha$ for every
  $\alpha<1/4$. This covers $N^{1/16}$, the conclusion of Theorem 2.4 with their constant $\epsilon=1/16$. It also
  covers $\lceil\log_2^2(N+2)\rceil\le N^{1/16}$, for large $N$, the instance of the conclusion of Theorem 2.5. The
  negligible errors of [HN24] are below $1/3$. $\square$

**Which step fails.** [HN24, Corollaries 6.4 and 6.5] derive Theorems 2.5 and 2.4 from [HN24, Theorem 6.1]. Its proof
combines four steps:
- (a) [HN24, Theorem 6.3], a form of the [GMW91] protocol with an auxiliary input. For $\Pi\in\mathrm{NP}$ and an
  auxiliary-input function $f$, it gives an interactive proof $(P_z,V_z)$, a simulator $S_z$ and an oracle machine
  $R$. If an efficient distinguisher tells $S_z(x)$ from the real view, then $R$, given that distinguisher, inverts
  $f_z$.
- (b) A zero-sum game between indices and circuits of size $s(m)$. Its value is bounded through $R$ and the security
  of $f$.
- (c) The small-support min-max theorem of Lipton and Young [HN24, Theorem 6.2].
- (d) A prover who finds a small multiset of good indices by exhaustive search and sends one of them, which is the
  hint.

Steps (b)–(d) relativize. Step (c) is a statement about finite matrices, (d) uses an unbounded prover, and (b) uses
the oracle only through circuits with $A$-gates and the oracle machine $R$. So the relativized form of [HN24,
Theorem 6.3] is false at $A$ for $\Pi=L_{1/4}$, with $f$ the family of Section 4.3. Otherwise steps (b)–(d) would give
the excluded proof system, with the function $s$ of [HN24, Corollary 6.4]. For that $s$, $\log s(m)=o(m)$, so part 1
gives the security against $\mathrm{SIZE}^A[\mathrm{poly}(s(m))]$, with success $\mathrm{negl}(s(m))$, that [HN24,
Theorem 6.1] asks for. Its proof uses this security at the index length $m=k(n)$: no circuit of size
$\mathrm{poly}(s(m))$ inverts at every index of length $m$ with probability $1/\mathrm{poly}(s(m))$. Every length
$m\ge4$ has high indices (Section 4.3), so part 1 gives this. In our reading (an interpretation, not proved here),
the obstacle is the one that [AW08, Section 8] describe for GMW: committing to a witness of an $\mathrm{NP}^A$
relation would require the verifier to check oracle answers, which reveals the queries.

**Labels and inhabitation.**
- *Labels.* Part 1 is a direct instance of [Imp11, Appendix, Theorem 14], applied relative to the rest of $A$:
  **KNOWN RESULT** in substance. Parts 2 and 3: **NEW RESULT (known technique)**.
- *Reach: precision.* [HN24, Theorems 2.4–2.5] are proved, and Theorem 7 shows that their proofs cannot relativize
  and where they stop. Method provenance: standard. That the [GMW91] construction does not relativize is known [AW08,
  Theorem 8.3]. Parts 2 and 3 give this for [HN24]'s knowledge-complexity statements, with an auxiliary-input one-way
  function secure against exponential-size circuits present.
- *Inhabitation.* The hypothesis of [HN24, Theorems 2.4–2.5] is inhabited at $A$ (part 1). At a PSPACE-complete
  oracle it fails, since every function computable in polynomial time can be inverted there, and both theorems hold
  there vacuously. So the two oracles separate.
- *Status.* The derivation had two independent in-house checks, which found no mathematical error. It was added to
  this paper after the paper-level check.

### 6.6 Theorem 8: arguments

The statement is in Section 1.2. As in Section 6.1, fix $0<\epsilon<1/2$, a rational $\beta\in(0,\epsilon)$,
$m=\lceil N^\beta\rceil$, and the test tables $X_h$ of block $m$. Every $X_h$ is a YES instance eventually. For every
oracle, uniform tables are NO instances except with probability $2^{-N+o(N)}$. The distributional support is the
whole cube, so the pointwise guarantees of a scheme apply at every $X_h$.

**Two scales.**
- *Parameters.* Fix the verifier $V$, the tolerance $\delta$, and the simulator used below: the simulator of the
  verifier $V'$ defined below for the M branch, and the honest-verifier simulator for the H branch and for part 2.
  Fix $a$ such that $N^a$ bounds the queries made by $V$ in one run, and those made by the simulator followed by the
  test below (a replay of $V$ on the simulated view, with one validity query per replayed query; this count does not
  depend on $r$). In part 2 the hint has at most $d\log_2N+O(1)$ bits; in part 1 put $d=0$. Choose an integer $c$
  with $2c>a+d+6$, and put $r=\lceil c\log_2 N\rceil$.
- *The short truncation* keeps the TQBF part and the blocks $j<r$, and answers zero on all other blocks. Eventually
  $r<m$, so block $m$ is omitted.

The scale $r$ makes the cheating prover efficient. The scale $m$ keeps every $X_h$ a YES instance and close to
uniform.

**An efficient maximizing prover.** Let $E=\{1,\perp\}$ in part 1 and $E=\{1\}$ in part 2. Let $v_r(x)$ be the
maximum, over prover strategies, of the probability that $V$ outputs in $E$ when $V$ uses the short truncation. A
deterministic maximizing strategy $\widehat P$ is computed by a uniform deterministic polynomial-time oracle machine,
as follows.
- *Reading the retained blocks.* For each $j<r$ it makes the $2^{3j}$ validity queries of block $j$, then reads both
  rows of each of the $2^j$ valid keys at all $2^{4j}$ inputs. That is $N^{O(c)}$ queries, all into retained blocks,
  as in the inverter of Section 4.4.
- *The optimal strategy in polynomial space.* This is the standard computation of an optimal prover in polynomial
  space [Fel86].
  - Pad $V$'s random tape to a fixed polynomial length. A tape is *consistent* with a public history if $V$, run with
    that tape on the history's prover messages, produces the history's verifier messages. Consistency is checked by
    replay, with the retained data, with TQBF queries evaluated in polynomial space, and with zero answers on the
    omitted blocks.
  - The value of a history is the number of consistent tapes that end in $E$ under optimal play. At a prover step it
    is the maximum over the prover's messages; at a verifier step, the sum over the possible next verifier messages
    and terminations.
  - The strategy uses one message for all tapes consistent with what the prover has seen.
- *Answering with the TQBF part.* Each bit of the lexicographically first maximizing next message is a
  polynomial-space predicate of $x$, the history and the retained data. So one query of size $N^{O(c)}$ to the TQBF
  part of $A$ answers it.

So $\widehat P$ runs in time $N^{O(c)}$, never queries a block $j\ge r$, and its messages are a function of $x$, the
history and the retained data. It is one machine for all lengths. Its exponent depends on $c$, which is fixed after
$V$ and the simulator; this is not circular, because the queries of $\widehat P$ are not counted in $a$. So
$\widehat P$ is a legal prover for soundness and for the average-case requirement, even when these are required only
against uniform deterministic polynomial-time provers.

**Three estimates with the short truncation.** For fixed machines and parameters, almost surely at all large table
lengths:
1. *(Averaging.)* For a score $f(x)\in[0,1]$ defined from the short truncation alone, the mean of $f(X_h)$ over the
   valid keys $h$ of block $m$ equals $\mathbb E_{U_N}f$ up to $o(1)$. The proof is that of estimate 1 of
   Section 6.1. Block $m$ is omitted, so, given the retained data and the key set and signs of block $m$, the $X_h$
   are independent, and each is within total variation $\binom N2 2^{-4m}$ of $U_N$. We apply this only to $v_r$ and
   to the truncated flag probability.
2. *(Hits.)* A *hit* is a query that names a valid key of a block $j\ge r$, even when the answer is zero. Follow the
   trace of the simulator and then of the test, with the short truncation, until the first hit.
   - *One query.* Each query into block $j\ge r$ names a valid key with probability $2^{-2j}$. This holds for
     independent uniform $x$, and also for $x=X_h$ with $h$ a uniform valid key of block $m$: as in estimate 2 of
     Section 6.1, the high row of $h$, hence $X_h$, is independent of the key set of block $m$, and the other omitted
     blocks are independent of $X_h$.
   - *All queries.* The mean hit probability is at most $N^a\sum_{j\ge r}2^{-2j}\le\tfrac43N^{a-2c}$.
   - *Hints.* A hint of at most $d\log_2N+O(1)$ bits may depend arbitrarily on $x$, the random tape and $A$. It costs
     a union over all hint strings on the same tape, a factor $O(N^d)$. The total is $O(N^{-6})$.
   - *Almost surely.* Markov's inequality at $1/N$ and summability make the mean hit probability $o(1)$, on uniform
     tables and on the test tables.
3. *(Against $\widehat P$.)* $\widehat P$ never queries an omitted block. So $V$'s trace against $\widehat P$ with the
   short truncation depends only on $x$, $V$'s coins and the retained data, and the true play and the short-truncated
   play agree until $V$ hits. As in estimate 2,
   $$
    \mathbb E_{U_N}v_r\ \le\ \mathbb E_{U_N}\Pr[\langle\widehat P,V^A\rangle(x)\in E]+o(1).
   $$

**Upper bounds.** In part 1, apply soundness and the average-case requirement to $\widehat P$. On NO tables
acceptance has probability $o(1)$, and outside a set of mass at most $\delta$ the abort probability is below $2/3$.
With estimate 3,
$$
 \mathbb E_{U_N}v_r\ \le\ 2/3+\delta/3+o(1).
$$
In part 2, soundness alone gives $\mathbb E_{U_N}v_r\le1/3+o(1)$.

**Lower bound under condition M (part 1).** Let $V'$ be the verifier that flips a fair private coin, follows $V$ on
heads, and halts at once on tails. (If a convention requires $V'$ to differ from $V$ in its messages, it sends one
malformed message on tails before halting; nothing below changes.) By condition M, the simulator $S'$ of $V'$
simulates its views on every YES input in the support, flagged or not. Let $T$ be the test that outputs 1 iff the
coin in the view is heads and the replay of $V$ from the view (input, coins, messages) queries a valid key of a block
$j\ge r$. $T$ uses validity queries, and it is uniform polynomial time because $r$ is computable from $N$.
- *Real views.* $\Pr[T=1]$ is exactly half the probability that the honest interaction $\langle P,V\rangle(x)$ hits.
  The coin is independent of the honest play, and on heads $V'$ acts as $V$, so on heads the view has the law of the
  honest view.
- *Simulated views.* Estimate 2, applied to $S'$ followed by $T$, bounds the mean of $\Pr[T(S'(X_h))=1]$ over the
  test tables by $o(1)$.
- *Hence.* Every $X_h$ is a YES instance in the support. So the mean over $h$ of the probability that
  $\langle P,V\rangle(X_h)$ hits is $o(1)$.

In the short-truncated game, a prover can follow the true honest strategy, with its full-oracle information fixed in
the strategy. Until $V$ hits, the two plays agree. Completeness gives
$v_r(X_h)\ge1-o(1)-\Pr[\langle P,V\rangle(X_h)\text{ hits}]$, and estimate 1 gives
$$
 \mathbb E_{U_N}v_r=\mathbb E_hv_r(X_h)+o(1)\ \ge\ 1-o(1).
$$
This contradicts the upper bound for every $\delta<1$. No flag, no honest-verifier simulator and no bound on the
honest prover's aborts were used.

**Lower bound under condition H (part 1).** This is the argument of Section 6.2 with the short truncation.
- Condition H, flag correctness and the NO density bound the mean flag on uniform tables by $\delta+o(1)$.
- Estimates 2, 1 and 2 move this bound to the test tables: at most a $\delta+o(1)$ fraction of them have honest abort
  probability at least $2/3$.
- On the other test tables, the honest-verifier simulator and the replay test (without the coin) bound the mean real
  hit probability by $o(1)$.

So $\mathbb E_{U_N}v_r\ge1-\delta-o(1)$, which contradicts the upper bound for $\delta<1/4$. Only the
honest-verifier simulator was used.

**Part 2.** Use the honest-verifier simulator with its hint, the replay test, and estimate 2 with the hint union.
Completeness gives $\mathbb E_{U_N}v_r\ge2/3-o(1)$, against the upper bound $1/3+o(1)$. With zero leakage this
excludes honest-verifier computational zero-knowledge arguments, hence $\mathrm{CZKA}^A$, which contains
$\mathrm{SZKA}^A$ and $\mathrm{CZK}^A$.

**Quantifiers.** Intersect over the countably many machines, integers $a,c,d$ and rational $\beta$; $\widehat P$ is
determined by $V$ and $c$. As in Section 6.1, one probability-one event serves every $\epsilon<1/2$. The estimates
hold at all large lengths, hence along every infinite set of lengths, which gives the infinitely-often forms. Errors
$o(1)$ in place of negligible errors suffice throughout. $\square$

**What changes from Section 6.2.** There, the maximizing prover of estimate 3 uses all blocks below $m$, so it is not
an efficient prover; this is why Theorem 4 needs the quantifier over all provers. Here the truncation is at
$c\log_2N$, so the retained data have polynomial size, and the maximizer is a uniform polynomial-time machine with the
TQBF part. The price is the hint union, which costs $2^k$ for a $k$-bit hint. The short truncation pays it only for
$k=O(\log N)$, while Theorem 5 reaches $N^\alpha$ for proofs. By Remark 2 below, for arguments this is a
limit of the statement at $A$, not only of the method.

**Delta over relativized [HN24].** Suppose the proof of [HN24, Theorem 2.1, $4\Rightarrow1$] relativizes. Then
Theorem 1 with Corollary 2 gives part 2 at zero leakage in its almost-everywhere form, and part 1 under condition H in
its almost-everywhere form with negligible errors. The direct proof adds:
- independence from that relativization;
- the infinitely-often forms, and constant errors in part 2;
- logarithmic honest-verifier knowledge for arguments; [HN24, Theorems 2.3 and 5.12] concern interactive proofs
  (ECCC PDF pp. 5 and 25);
- part 1 under condition M without condition H. The proof sketch of [HN24, Theorem 5.15] would not give this even if
  relativized, since it applies the average-case requirement to $P$;
- soundness against uniform provers only.

**Labels, inhabitation and status.**
- *Label.* NEW RESULT (known technique). Reach: barrier (relativization); the logarithmic-knowledge clause of part 2
  is precision. Method provenance: standard. The methods are the hit-versus-simulation dichotomy as in Section 6.2,
  truncation as in Section 4.4, and the polynomial-space optimal prover [Fel86].
- *Inhabitation.* Relative to a TQBF oracle, take the language of tables that have a TQBF-oracle circuit of size at
  most $\lfloor\sqrt N\rfloor$. It is decidable in polynomial space, hence in polynomial time with the oracle. For
  every $\epsilon<1/2$ it contains every YES instance of $\mathrm{Gap}_\epsilon\mathrm{MCSP}$ and, at large lengths,
  no NO instance. So the verifier decides alone and never aborts, simulation is perfect, conditions M and H hold, and
  the problem lies in all the classes of Theorem 8. The oracles $A$ and TQBF therefore separate.
- *Status.* Two independent in-house checks of the derivation found no mathematical error. Both identified condition
  M with the text of [HN24, Definitions 4.2 and 5.14]; one proposed the uniform cheating prover. It was written into
  this paper after the paper-level check. The form stated here then had one further independent in-house check of
  the written form, which found no error; it confirmed the H branch under readings (i)–(ii) only.

**Remark 1 (honest-verifier versions; a convention note, not an error claim).** [HN24, footnote 6] (ECCC PDF p. 28)
reads: "The theorem in [BDRV18] and Theorem 2.1 actually hold for honest-verifier zero-knowledge." Here [BDRV18] is
Berman, Degwekar, Rothblum and Vasudevan, as cited in [HN24, Theorem 5.18]. Right after Definition 4.2 (ECCC PDF
p. 17), [HN24] define honest-verifier classes HV-$\mathcal C$, for the worst case only; we found no honest-verifier
average-case class in [HN24]. Consider the honest-verifier analogue of Definitions 5.13–5.14 for arguments: only the
honest-verifier simulator, with its exception; the average-case requirement for efficient provers only, as in our
reading of Definition 5.13; and no condition H. Relative to $A$, almost surely, every distributional problem
$(\Pi,\mathcal D)$ has a system of this kind with perfect honest-verifier simulation.
- *The protocol.* On inputs of length $n$, ignore $x$. The prover sends a key $h\in\{0,1\}^{3n}$ and a side bit $i$,
  and the verifier rejects unless $h$ is valid. The verifier sends a uniform $y\in\{0,1\}^{4n}$, and the prover sends
  $z$. The verifier outputs $\perp$ if $F_{h,i}(z)=y$, and $0$ otherwise; it never accepts.
- *The honest prover* is unbounded. It finds a valid key and its permutation side, and inverts $y$. So the verifier
  outputs $\perp$ with probability 1 on every input. The honest-verifier simulator that always outputs $\perp$ then
  meets the exception of Definition 5.14 on every input, and no view has to be simulated. Completeness (outcome in
  $\{1,\perp\}$) and soundness (outcome in $\{0,\perp\}$) hold with probability 1.
- *The average-case requirement.* Fix an efficient prover, an input, the prover's coins and its state before the
  challenge. The continuation is an oracle circuit of polynomial size, hence of size at most $2^{4n/32}$ for large
  $n$. On the permutation side it inverts with probability at most $2^{-3n+3}$, by Theorem 7 part 1 at index length
  $4n$. On the other side $y$ lies in the image with probability $2^{-3n}$. So eventually every efficient prover
  aborts with probability below $2/3$ on every input.

Consequences:
- *For the honest-verifier form of [HN24, Theorem 2.1].* With Corollary 2 and Theorem 1 item 3, this gives at $A$
  the honest-verifier analogue of item 4 for $\mathcal C\in\{\mathrm{SZKA},\mathrm{CZKA}\}$, while item 1 fails. So
  under this definition the honest-verifier form of item 4 ⇒ item 1 for argument classes has no relativizing proof.
- *What restores it at $A$.* With condition H in the definition (or an efficient designated prover, or the other reading
  of Definition 5.13), the H branch of Theorem 8, which uses only the honest-verifier simulator and needs the flag
  correct on all promised inputs as in readings (i)–(ii), excludes $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)$. For proof
  systems condition H is part of Definition 5.13, and Theorem 4 already uses only honest-verifier simulation.
- *What we do not know.* Whether footnote 6 is meant to cover item 4, and which reading of Definition 5.13 is
  intended. The footnote is attached to [HN24, Theorem 5.18], which serves Corollary 5.19; that corollary starts from
  worst-case systems (item 3), and a worst-case protocol never outputs $\perp$, so condition H holds on that route.
- *The classes as defined.* The protocol fails condition M. Take the all-zero table of length $N$, a YES instance of
  $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$. The verifier that follows $V$ on heads sees a valid key of block $N$ with
  probability at least $1/2$. By the argument of Proposition 3, a uniform simulator outputs a valid key of block $N$
  on this input with probability below $2^{-N}$ at all large $N$, almost surely, and a validity query detects the
  difference. So the protocol says nothing about the classes as defined. It does show that the relaxation in which
  every verifier is exempt from simulation on flagged inputs, without condition H, makes the average-case argument
  classes trivial at $A$.

*Status.* The protocol was re-derived in both in-house checks of Theorem 8, as a statement about that relaxation;
here the abort bound is taken from Theorem 7 part 1. The remark as written, including its framing as a note on
honest-verifier versions, had one further independent in-house check, which found no error.

**Remark 2 (part 2 is tight for arguments with unbounded designated provers).** Relative to $A$, almost surely, every
promise problem has an argument with perfect completeness, negligible soundness error and honest-verifier knowledge
complexity $k(N)$ on inputs of length $N$, for every polynomial-time computable $k$ with $k(N)/\log N\to\infty$ and
$k(N)\le N$, if the designated prover may be unbounded. Put $j=\lfloor(k-1)/3\rfloor$.
- *The protocol.* The prover sends $(h,b)$ with $h\in\{0,1\}^{3j}$. The verifier rejects unless $h$ is a valid key,
  and sends a uniform $y\in\{0,1\}^{4j}$. The prover sends $z$, and the verifier accepts iff $F_{h,b}(z)=y$.
- *Completeness* is perfect on every input. The honest prover takes the first valid key $h^*$ with its permutation
  side $b^*$, and inverts.
- *Soundness.* On the other side, $y$ lies in the image with probability $2^{-3j}$. On the permutation side, a
  prover of size $N^a$ has size at most $2^{4j/32}$ eventually, since $j/\log N\to\infty$. So by Theorem 7 part 1 at
  index length $4j$ it inverts with probability at most $2^{-3j+3}$. Both bounds are negligible in $N$.
- *Knowledge.* With the hint $(h^*,b^*)$, of $3j+1\le k$ bits, the simulator draws a uniform $z$ and outputs
  $y=F_{h^*,b^*}(z)$ with the transcript. As the row is a permutation, this is exactly the honest view.

So part 2 of Theorem 8 is tight at $A$ for arguments whose designated prover is unbounded. For proofs the threshold
at $A$ is $N^{\epsilon\pm o(1)}$ (Theorem 5 and the tightness paragraph of Section 6.3). For arguments with efficient
designated provers [HN24, Definition 4.4] it is open at $A$ (Section 9). The same mechanism works unrelativized: with
a one-way permutation secure against P/poly in place of the keys, it gives honest-verifier perfect zero-knowledge
arguments for every promise problem when the designated prover is unbounded. We expect this to be folklore. [OV07]
state the underlying point: argument systems "are rather unnatural with unbounded provers" (ECCC PDF p. 5), and
without an efficient honest prover "the protocol would not even be sound against prover strategies with the same
resources as the honest prover" (PDF p. 16). We have not found the protocol above stated. It covers every promise
problem, including problems outside NP. This is a feature of the unbounded designated prover allowed by [HN24,
Definition 4.1], not of GapMCSP. *Status:* one in-house derivation, then one further independent in-house check of
the written form, which found no error.

## 7. How the results fit relativized [HN24]

There is no contradiction with [HN24] relativized. At $A$ all four items of [HN24, Theorem 2.1] fail for each
$\mathcal C\in\{\mathrm{CZK},\mathrm{SZKA},\mathrm{CZKA}\}$, so for proofs and for arguments, and all three items of
[HN24, Theorem 2.3] fail. Item 4 for SZKA and CZKA is read with the classes as defined (condition M) or with condition
H under readings (i)–(ii). An honest-verifier analogue without condition H, which [HN24] do not define, behaves
differently (Section 6.6, Remark 1).

| statement relativized to $A$ | value at $A$ | source |
|---|---|---|
| item 1: one-way function secure against $\mathrm{P}^A/\mathrm{poly}$ | false | Theorem 1 item 3 |
| $\mathcal C^A\not\subseteq\mathrm{i.o.P}^A/\mathrm{poly}$, $\mathcal C\in\{\mathrm{SZK},\mathrm{SZKA},\mathrm{CZK},\mathrm{CZKA}\}$ | true | Corollary 2 |
| $\mathrm{NP}^A\not\subseteq\mathrm{i.o.P}^A/\mathrm{poly}$ | true | $L'\in\mathrm{NP}^A$ |
| items 2–3 for CZK ($\mathrm{NP}^A\subseteq\mathrm{CZK}^A$; $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A\in\mathrm{CZK}^A$) | false | Theorem 5 |
| items 2–3 for SZKA, CZKA ($\mathrm{NP}^A\subseteq\mathcal C^A$; $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A\in\mathcal C^A$) | false | Theorem 8 part 2, with $L_{1/4}\in\mathrm{NP}^A$ (Section 6.5) |
| item 4 for CZK | false | Theorem 4 (also Theorem 8 part 1) |
| item 4 for SZKA, CZKA, classes as defined (condition M) or with condition H (readings (i)–(ii)) | false | Theorem 8 part 1 |
| honest-verifier analogue of item 4 for SZKA, CZKA, our reading of Definition 5.13, no condition H (not a class of [HN24]) | true | Section 6.6, Remark 1 |
| [HN24, Theorem 2.3] items 2–3 ($O(\log n)$-knowledge proofs for NP, resp. for $\mathrm{Gap}_\epsilon\mathrm{MCSP}$) | false | Theorem 5, with $L_{1/4}\in\mathrm{NP}^A$ for NP (Section 6.5) |
| the argument analogue of those items | false | Theorem 8 part 2, with $L_{1/4}\in\mathrm{NP}^A$ for NP |
| arguments of knowledge $k=\omega(\log N)$ for every promise problem, unbounded designated prover | true | Section 6.6, Remark 2 |
| AIOWF against uniform inverters | true | Theorem 1 item 2 |
| AIOWF secure against $\mathrm{SIZE}^A[2^{\nu/32}]$, hence against $\mathrm{P}^A/\mathrm{poly}$ | true | Theorem 7 part 1 |
| [HN24, Theorem 2.4] relativized (hypothesis true, conclusion false for $L_{1/4}\in\mathrm{NP}^A$) | fails | Theorem 7 part 2 |
| [HN24, Theorem 2.5] relativized, "increasing" read as nondecreasing | fails | Theorem 7 part 3 |
| [HN24, Theorem 6.1] relativized, $k=\lceil\log_2^2(N+2)\rceil$, $s(m)=2^{\lceil m/\log_2(m+2)\rceil}$ | fails | Theorem 7 (Section 6.5) |
| uniform GapMCSP in i.o. errorless $\mathrm{AvgBPP}^A$ | false | Corollary 6 |
| uniform GapMCSP with a two-sided heuristic | true | constant NO answer |
| $L$ errorlessly easy on every $A$-samplable law | true | Proposition 3 |
| $\mathrm{DistNP}^A\not\subseteq\mathrm{AvgP}^A$ | true | Section 5 (from Corollary 6) |

## 8. Prior work and priority search

**Searched at source:**
- [Nan21];
- [HN24] (no oracle discussion found);
- [AR16];
- [AIKP15] (an oracle relative to which $\mathrm{SZK}[2]\not\subseteq\mathrm{SRE}$, a different separation);
- [AW08] Section 8;
- [Vad06] (full text searched; no oracle discussion; not prior art for $A$);
- [RS22] (STACS version and full version; see below);
- [CGY26] (Section 1.1, Lemma 3.19, Section 4);
- [OV07] (ECCC revision 1; remarks on unbounded provers, PDF pp. 5 and 16).

**Searched at abstract or search-result level:**
- Bitansky–Degwekar–Vaikuntanathan (CRYPTO 2017): hard SZK problems *from* cryptographic primitives, the opposite
  direction.
- [LMP24]: an exposition of the NP part of [HN24]'s results without meta-complexity. Whether its argument relativizes
  was not checked.
- Lovett–Zhang (TCC 2017) and Aiello–Håstad: search-result level only.
- Two 2026 preprints, unrefereed: Chatterjee–Li–Vasudevan (arXiv:2602.16156) and
  Chakraborty–Hulett–Khurana–Tomer (arXiv:2602.17651). Both assume zero knowledge for all of NP together with
  worst-case hardness of NP, and neither claims that SZK hardness gives a one-way function.

None states the combination of worst-case-hard SZK with no ordinary one-way function, or an AvgCZK lower bound for
uniform GapMCSP relative to an oracle, or the argument versions of Theorem 8.

**Ren and Santhanam [RS22].**
- *Their question and barrier.* Their Question 12 (STACS p. 54:4; Question 1.12 in the full version) asks whether some
  gap version of MCSP or MINKT admits a computational zero-knowledge proof. They note (full version, after Question
  1.12; the STACS version, p. 54:6, has the same sentence, with [OW93] as its reference [37]):

  > "It requires nonrelativizing techniques to show that GapMINKT ∈ CZK, or even that GapMINKT can be solved on
  > average by a CZK protocol, on infinitely many input lengths. This is because [OW93] showed that if auxiliary-input
  > one-way functions do not exist, then CZK = BPP."
- *Their oracles.* [RS22, full version, Theorem 5.1] gives, for each of three items, an oracle without AIOWFs at which
  the item holds:
  - *Pessiland I:* for a constant $\delta\in(0,1)$, no $\mathrm{SIZE}[2^{o(N^\delta)}]$-natural property is useful
    against $\mathrm{SIZE}[2^{\delta n}]$ with density $2^{-o(N^\delta)}$;
  - *Pessilands II and III:* MCSP, respectively MINKT, is hard with error below $0.01$ for circuits of size
    $2^{o(N)}$ under a polynomial-time samplable distribution.
- *Pessiland I as errorless hardness.* By the correspondence they recall after their Definition 2.7, Pessiland I is
  errorless hardness of uniform $\mathrm{MCSP}[2^{\delta n}]$. The proof of their Theorem 5.5 works at every large
  length. Their Definition 2.7 states no length quantifier; the reading "at every large length" is ours, from the
  proof.

Consequences for our labels:
1. The barrier content of Corollary 6 (errorless hardness of uniform GapMCSP with no one-way function, relativized) is
   in [RS22] for each fixed exponent, against circuits. Corollary 6 adds one oracle for all $\epsilon<1/2$ at which
   AIOWFs exist and SZK is hard, against uniform heuristics. Its reach is therefore precision.
2. Under reading (i) of Section 2.4, Theorem 4 for a fixed $\epsilon$ follows from Pessiland I with
   $\delta=\epsilon$, by the containment of AvgCZK in errorless AvgBPP noted there. After amplification and fixing
   of coins, an errorless heuristic for uniform $\mathrm{Gap}_\epsilon\mathrm{MCSP}$ is a natural property useful
   against $\mathrm{SIZE}[N^\epsilon]$ with constant density. Under the adopted reading (ii) that containment is not
   available, but a conditional derivation is (ours, not checked):
   - [HN24, Theorem 5.15] (ECCC PDF pp. 26–27): "Any promise problem $(\Pi,D)\in\mathrm{AvgCZKA}$ has the
     average-case BBR/OWF property." Its proof sketch uses three things: the flag, honest-verifier simulation on
     unflagged YES inputs, and condition H. Reading (ii) gives them for proof systems. The theorem rests on [HN24,
     Theorem 5.11], that is, [OV07] with [Ost91].
   - [HN24, Lemma 5.6] (PDF p. 23) concerns a samplable $\mathcal D$. If $(\Pi,\mathcal D)$ has that property and
     $(\Pi,\mathcal D)\notin\mathrm{i.o.Avg}_{1/\gamma}\mathrm{P/poly}$ for some polynomial $\gamma$, then a one-way
     function secure against P/poly exists.
   - Pessiland I has no AIOWF in the weakest sense [RS22, full version, Definition 2.9]. By their Claim 2.10, whose
     proof relativizes, one polynomial-time algorithm inverts every circuit. So no one-way function exists there,
     and the heuristic of Lemma 5.6 works at all large lengths.

   So if these steps relativize, $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^O,U)\notin\mathrm{AvgCZKA}^O$ at the oracle $O$ of
   Pessiland I with $\delta=\epsilon$, under reading (ii) with condition H; in particular it is not in
   $\mathrm{AvgCZK}^O$. This is the chain of Section 1.3 ("Relativized [HN24]"), applied at the oracle of [RS22]. The
   length quantifier in [RS22, Definition 2.7] does not matter here, because the heuristics work at all large lengths.
   Under condition M alone we did not check an average-case form of the [OW93] simulation-based prover. It plausibly
   works there, since that prover is efficient at an oracle without AIOWFs.
3. For worst-case CZK membership of GapMINKT, the barrier is stated in [RS22]. At Pessiland I with
   $\delta=\epsilon$:
   - the same [OW93] route gives $\mathrm{Gap}_\epsilon\mathrm{MCSP}^O\notin\mathrm{CZK}^O$;
   - [HN24, Theorem 5.11] gives $\notin\mathrm{CZKA}^O$. With no AIOWF, the one-way part of the BBR/OWF property
     [HN24, Definition 5.1] covers only finitely many instances. The reduction part, with the inverter of Claim
     2.10, puts the problem in $\mathrm{BPP}^O$, which Pessiland I with $\delta=\epsilon$ excludes.

   Both are conditional on relativization (our derivation, not checked). [HN24, Theorem 5.11] is stated for any
   promise problem in CZKA, while [OV07, Theorems 3.3–3.4] are stated for $\Pi\in\mathrm{NP}$ (ECCC PDF p. 16); for
   GapMCSP this makes no difference. What remains specific to this paper: Theorem 5 bounds knowledge up to
   $N^\alpha$, and Theorem 8 part 2 bounds logarithmic knowledge for arguments, at an oracle with AIOWFs. [HN24,
   Theorem 5.12] covers $O(\log n)$ knowledge for proofs only.
4. The oracles of [RS22] have no AIOWFs, so CZK = BPP there if [OW93] relativizes, and CZKA ⊆ BPP if [HN24, Theorem
   5.11] relativizes; then all four items of [HN24, Theorem 2.1] are false there. Those oracles therefore bear on the
   average-case target, but not on removing the GapMCSP conjunct. Corollary 2 does that, at an oracle with hard SZK and
   exponentially secure AIOWFs. Our proofs also assume no relativization of [OW93], [OV07], [Ost91] or [HN24], and give
   one oracle for all $\epsilon<1/2$.

Whether the MCSP of Pessiland II is a $\mathrm{Gap}_\epsilon$ version for small $\epsilon$ was not checked. These
comparisons are ours. Items 2–4 were revised in the additional check of 17 December 2026; the conditional derivations
in them have not themselves been checked.

**Hirahara and Nanashima [HN22].**
- *Their oracle.* For each $a>0$, [HN22, Theorem 4, p. 25:5] give an oracle $O$ with:
  - $\mathrm{DistNP}^O\subseteq\mathrm{HeurP}^O$: easiness for error-prone heuristics, so Heuristica in Impagliazzo's
    terms, where no one-way function exists; their title calls the oracle an errorless Pessiland in error-prone
    Heuristica;
  - $\mathrm{DistNP}^O\not\subseteq\mathrm{AvgSIZE}^O[2^{an/\log n}]$;
  - auxiliary-input one-way functions, pseudorandom generators and pseudorandom functions against
    $\mathrm{SIZE}^O[2^{an/\log n}]$ (for the pseudorandom function, [HN22, Corollary 23, p. 25:20]).

  So errorless hardness of DistNP and auxiliary-input one-way functions also coexist there, without one-way
  functions.
- *Uniform GapMCSP there (our derivation, not checked).* A natural-proofs argument with their auxiliary-input
  pseudorandom function, with its input restricted to $c\,n/\log n$ bits, plausibly gives errorless hardness of
  uniform $\mathrm{Gap}_\epsilon\mathrm{MCSP}^O$ against heuristics correct at all large lengths. Their security
  definitions hold, for each adversary, on some infinite set of indices [HN22, Definitions 10–12, p. 25:14]. So this
  route does not give the infinitely-often form of Corollary 6.
- *Their description of [RS22].* [HN22, p. 25:6] write that Ren and Santhanam "found the relativized world in which no
  AIOWF exists but GapMCSP and GapMINKT are hard (even in the error-prone average case)".
- *Consequence.* Against the oracle of [HN22], Corollary 6 adds the infinitely-often form, a proof for uniform
  $\mathrm{Gap}_\epsilon\mathrm{MCSP}$ at every $\epsilon<1/2$, and coexistence with hard SZK (Theorem 1). This is
  consistent with reach precision.

**Arguments (Theorem 8).**
- [AW08, Theorem 8.3] concerns zero-knowledge proofs, at an oracle with one-way functions. Section 1.3 lists oracles
  with $\mathrm{NP}\not\subseteq\mathrm{CZKA}$ in other settings: conditionally, every oracle without AIOWFs at
  which $\mathrm{NP}\not\subseteq\mathrm{BPP}$; and [CGY26] (CLAIMED), a random oracle with efficient-prover
  witness-hiding arguments. We found no average-case argument lower bound for uniform GapMCSP. We also found no
  oracle at which AIOWFs exist, no one-way function exists, and $\mathrm{NP}\not\subseteq\mathrm{CZKA}$.
- [HN24] state their knowledge-complexity results, Theorems 2.3 and 5.12, for interactive proofs only (ECCC PDF
  pp. 5 and 25).
- The mechanism of Section 6.6, Remark 2, in which an unbounded designated prover shows its power by inverting a
  challenge, is presumably folklore. [OV07] state the underlying point (PDF pp. 5 and 16); we have not found the
  protocol stated.

**Not yet searched:**
- the discussion section of [OW93];
- Vadhan's thesis;
- Ong–Vadhan (TCC 2008); of [OV07] only the pages listed in the references were read;
- Nguyen–Ong–Vadhan (FOCS 2006);
- Xiao's thesis and CCC 2009 paper;
- Hirahara–Nanashima, FOCS 2021;
- Wee, TCC 2006, on which [RS22]'s Pessilands build;
- papers citing [AIKP15], [AR16] and [RS22];
- the treatment of arguments in Goldreich's *Foundations of Cryptography*, Vol. 1 (for Remark 2 of Section 6.6);
  papers citing [BCG25] and [CGY26].

A matching result or an immediate corollary would change the labels.

## 9. What remains open

- **The unrelativized implication.** Whether $\mathrm{SZK}\not\subseteq\mathrm{BPP}$ (or
  $\mathcal C\not\subseteq\mathrm{i.o.P/poly}$) implies a one-way function is open [HN24, printed p. 1, ECCC PDF p. 3].
  By Corollary 2, no relativizing proof exists. By Proposition 3, at $A$ the step that fails is the passage from worst-case
  hardness of a zero-knowledge language to hardness of the same language on a samplable law. For specific problems
  (graph isomorphism, lattice problems, quadratic residuosity, GapMCSP) nothing here bars a route.
- **Honest-verifier conventions.** Theorem 8 settles the argument classes at $A$ as [HN24] define them. It also
  shows that SZKA systems for GapMCSP itself, which [HN24, printed p. 5] say they do not know how to construct, have
  no relativizing construction from hypotheses that hold at $A$. What stays open is a matter of convention, and we
  make no error claim:
  - whether [HN24, footnote 6] is meant to cover item 4 of [HN24, Theorem 2.1];
  - which reading of the prover restriction in [HN24, Definition 5.13] is intended for arguments (Section 2.4);
  - which honest-verifier average-case definition is intended.

  By Remark 1 of Section 6.6, the literal honest-verifier analogue for arguments, in our reading and without
  condition H, is trivial at $A$; with condition H, Theorem 8 excludes $(\mathrm{Gap}_\epsilon\mathrm{MCSP}^A,U)$.
- **Knowledge $O(\log n)$ versus $n^{\epsilon}$.** By Section 6.3, $A$ does not separate [HN24, Theorem 2.3]'s
  logarithmic target from the known $n^{\epsilon}$ bound. A world separating them would need three things:
  - GMW-type $n^{\epsilon}$ protocols, with oracle gates committable from an AIOWF secure against P/poly;
  - no ordinary one-way function;
  - no $O(\log n)$-knowledge proof for GapMCSP.

  Theorem 7 shows that the first requirement is not implied by the presence of an AIOWF, even an exponentially secure
  one: relative to $A$ the GMW step fails for $\mathrm{NP}^A$ relations. Such a world therefore needs an oracle at
  which commitments can cover the oracle gates.

  For arguments the picture at $A$ is different. Theorem 8 part 2 excludes $O(\log N)$ knowledge, and Remark 2 of
  Section 6.6 shows that this is tight when the designated prover is unbounded. For arguments with efficient
  designated provers [HN24, Definition 4.4], the knowledge complexity of $\mathrm{Gap}_\epsilon\mathrm{MCSP}^A$
  between $\omega(\log N)$ and $N^{\epsilon}$ is open.
- **Algebrization (observation).** $A$ is not known to algebrize. [AW08, Theorem 8.4, PDF p. 40] shows that GMW
  algebrizes given an explicit one-way function computable in P without the oracle and secure against
  $\mathrm{BPP}^{\tilde A}$; at $A$ that hypothesis fails, because the TQBF part inverts every function computable in
  polynomial time. We observed, in a separate in-house check not reproduced here, that the natural algebraic
  extensions of $A$ (random low-degree extensions in the Aaronson–Wigderson sense, and literal affine layouts) create
  ordinary one-way functions secure against circuits. So arithmetization-based routes to $(\mathrm{Gap}_\epsilon
  \mathrm{MCSP},U)\in\mathrm{AvgCZK}$, or to its argument versions, are **not** barred by this work. Whether some
  extension of $A$ keeps the hidden keys and has no one-way function (which would give an algebrization barrier) is
  open.
- **Non-black-box is a different axis.** [HN24]'s technique is "a certain type of non-black-box reduction" (PDF p. 9),
  and non-black-box reductions can relativize. Theorems 4 and 8 bar every relativizing proof, including non-black-box
  ones. Escaping $A$ needs an ingredient that fails relative to $A$, for example one that uses the explicit gates of
  the plain circuit basis.
- **SRE versus 1RE (unreviewed).** [AR16, ECCC p. 3] ask whether one-sided privacy can be upgraded to full privacy.
  We expect that $L\in\mathrm{1RE}^A\setminus\mathrm{SRE}^A$, but this has had no check.
  - *The 1RE side.* It uses the one-sided encodings of Section 1.3.
  - *The SRE side.* It needs [AR16, Section 6] to relativize, with the distributional inverter of Section 4.4.

## 10. Status of each result

| result | label | reach | provenance | status |
|---|---|---|---|---|
| [HN24, Theorem 2.1] | KNOWN RESULT | route | standard | refereed (STOC 2024) |
| Theorem 1 (membership, hardness against advice, AIOWF, no io-OWF) | NEW RESULT (known technique); AIOWF-without-OWF part KNOWN [Nan21, Thm 12] | barrier | standard | two independent in-house checks re-derived the proof; no error. The written-out relativization of [GSV98] (Section 4.1) and the index padding (Section 4.3) were written after the paper-level check, which asked for them; one further independent in-house check of the written form; no error |
| Corollary 2 (padding; consequence for [HN24, Theorem 2.1]) | NEW RESULT (known technique) | barrier | standard | elementary; the padding step was proposed in one of the checks; its written form has not had a separate check |
| Proposition 3 (samplable laws; consistency with [OW93, Theorem 2]) | NEW RESULT (known technique) | precision | standard | direct and unconditional; written after the paper-level check, which proposed it; one further independent in-house check of the written form; no error |
| Theorem 4 (AvgCZK, i.o. form) | NEW RESULT (known technique) | barrier; for a fixed $\epsilon$, conditionally derivable at the oracles of [RS22], so precision there | standard | two independent in-house checks; no error. Holds under readings (i)–(ii) of Section 2.4; under reading (i), for a fixed $\epsilon$, it also follows from [RS22]; under reading (ii), for a fixed $\epsilon$, it plausibly follows from [RS22] if [HN24, Theorem 5.15 and Lemma 5.6] relativize (Section 8; our derivation, not checked); under reading (iii) with condition M, its conclusion follows from Theorem 8 |
| Theorem 5 (knowledge $\ge N^\alpha$) | NEW RESULT (known technique) | precision | standard | two independent in-house checks; no error. Tightness paragraph not separately checked. For a fixed $\epsilon$, its CZK clause plausibly follows at the oracles of [RS22] if [OW93] relativizes (Section 8; our derivation, not checked); the $N^\alpha$ bound at an oracle with AIOWFs does not. |
| Corollary 6 (i.o. errorless AvgBPP) | NEW RESULT (known technique); errorless hardness of uniform MCSP without AIOWFs KNOWN for each fixed exponent [RS22, Thm 5.1] | precision | standard | two independent in-house checks; no error. The comparison with [RS22] was made after the checks. The a.e. form plausibly also holds at the oracle of [HN22], which has AIOWFs (Section 8, unchecked) |
| Theorem 7 part 1 (exponential security of the AIOWF) | KNOWN RESULT in substance: instance of [Imp11, Appendix, Theorem 14] | precision | standard | two independent in-house checks of the derivation; no error. Added after the paper-level check; one further independent in-house check of the written form; no error |
| Theorem 7 parts 2–3 (relativized [HN24, Theorems 2.4–2.5] fail) | NEW RESULT (known technique) | precision | standard | as part 1. Part 3 uses the reading "increasing" = nondecreasing; the Theorem 6.1 form (Section 6.5) needs no reading; it was derived in the additional check and written in afterwards, without a re-check of the written form |
| Theorem 8 (arguments: the average-case classes as defined, via condition M, or with condition H; worst case with $O(\log N)$ honest-verifier knowledge; soundness against uniform provers) | NEW RESULT (known technique) | barrier; the logarithmic-knowledge clause is precision; for a fixed $\epsilon$, part 1 under condition H and the CZKA clause of part 2 are conditionally derivable at the oracles of [RS22], so precision there | standard | two independent in-house checks of the derivation; no error. Both identified condition M with the text of [HN24, Definitions 4.2 and 5.14]; one proposed the uniform cheating prover. Written into the paper after the independent whole-text check; one further independent in-house check of the written form; no error (H branch under readings (i)–(ii)). For a fixed $\epsilon$, part 1 under condition H and the CZKA clause of part 2 plausibly follow at the oracles of [RS22] if [HN24, Theorems 5.11 and 5.15 and Lemma 5.6] relativize (Section 8; our derivation, not checked) |
| Section 6.6, Remark 1 (honest-verifier versions; [HN24, footnote 6]) | convention note; NEW RESULT (known technique), relative to $A$ | precision | standard | the protocol was re-derived in both checks of Theorem 8, as a statement about a relaxed convention; the abort bound is from Theorem 7 part 1; one further independent in-house check of the written form, including the framing; no error |
| Section 6.6, Remark 2 (tightness of the logarithmic bound for arguments) | NEW RESULT (known technique), relative to $A$; the mechanism is presumably folklore, an instance of the remark of [OV07, PDF p. 16] | precision | standard | one in-house derivation; one further independent in-house check of the written form; no error |
| Relativized Pessiland remark (Section 5) | corollary of Corollary 6 | precision | standard | elementary; no separate check |
| Definition readings and conditions M, H (Section 2.4) | convention note | precision | — | derived in-house, confirmed against the source text in both checks; [HN24, Definition 5.13] quoted in full, the main clause of Definition 4.2 and the exception of Definition 5.14 quoted |
| Section 9 algebrization observation | observation | — | — | separate in-house check, not reproduced; not a theorem of this paper |
| Section 9 SRE versus 1RE | expectation | — | — | **unreviewed** |

Every result here is an oracle world or a corollary of one, built with known techniques. They identify where a new,
non-relativizing ingredient is required; they do not supply it.

**Changes in the revision of version 3 (17 December 2026).** These follow one additional independent in-house check
of version 3, which found no mathematical error in Theorems 7 and 8, the written-out relativization of [GSV98],
Proposition 3 with the index padding, Remarks 1 and 2, and Section 2.4.
- *Comparison with [RS22] (Sections 1.3 and 8, abstract, Section 10).* For a fixed $\epsilon$, the barrier content of
  Theorem 4, of part 1 of Theorem 8 under condition H and of the worst-case zero-knowledge clauses of Theorems 5 and 8
  is plausibly derivable at the oracles of [RS22], conditional on relativizing [HN24, Theorems 5.11 and 5.15 and Lemma
  5.6] (and [OW93] for CZK). This conditional derivation is stated and has not been checked. The delta of this paper is
  restated; labels are unchanged, and the reach of Theorem 4 at the oracles of [RS22] is now precision. Corollary 2 is
  not affected.
- *Earlier oracles with $\mathrm{NP}\not\subseteq\mathrm{CZKA}$ (Sections 1.3 and 8).* The claim that we found none
  is replaced by a conditional route at oracles without AIOWFs and by [CGY26] (CLAIMED), a random-oracle setting.
- *Abstract.* The reading caveat for [HN24, Theorem 2.5] is restored; the attribution of [HN24, Theorem 2.3] is
  corrected to Theorems 1 and 5 (also in Section 1.2).
- *Theorem 8 and Section 2.4.* The H branch is stated for readings (i)–(ii); a note on what condition M gives is
  added.
- *Theorem 7.* A form via [HN24, Theorem 6.1] that needs no reading of "increasing" is added (Section 6.5, Section
  1.2, Section 7).
- *Smaller items.* The honest Merlin of random selection picks a uniform cell; [DGOW95], [BDRV18], [OV07], [CGY26]
  and [BCG25] added to the references; a source for Remark 2's underlying point; quotation label and page conventions
  for [RS22] and [HN24]; status cells updated.
- *Final consistency pass.* Status wording made consistent across the abstract, the status block, Sections 1.3, 2.4,
  6.6 and 8, and Section 10.

**Changes in version 3.** These were made after the independent whole-text check of version 1 and, before the revision
above, had not had a paper-level check.
- *Section 6.6, new.* Theorem 8 (zero-knowledge arguments) with its proof, and two remarks: honest-verifier versions
  of the average-case argument classes, and tightness of the logarithmic bound for arguments.
- *Section 2.4.*
  - [HN24, Definition 4.2] is quoted. Conditions M and H are defined.
  - Reading (ii) now states condition M explicitly. Version 2 phrased it as "ordinary views are simulated on unflagged
    YES inputs only", which also fits a relaxation that is not a reading of the text.
  - The trivialization under reading (iii) is restricted to the honest-verifier part of the definition.
  - A note on which clauses the prover restriction of [HN24, Definition 5.13] covers for arguments.
- *Section 2.1.* The designated prover of an argument need not be efficient.
- *Sections 1, 7, 8, 9 and 10.* Updated for Theorem 8. The open item on arguments in Section 9 is replaced by the
  honest-verifier conventions and the knowledge complexity of arguments with efficient designated provers. The table
  of Section 7 now covers SZKA, CZKA and [HN24, Theorem 2.3].
- *References.* [Fel86] added; [HN24] pages extended.

**Changes in version 2.** These follow the independent whole-text check of version 1, except Theorem 7 and the
comparison with [RS22].
- *Section 4.3.* Indices of every length $\nu\ge4$ are now well-formed. Before, only lengths divisible by 4 had hard
  indices, which gave only an infinitely-often auxiliary-input one-way function.
- *Sections 2.1 and 4.1.*
  - The relativization of [GSV98] is written out.
  - The Statistical Difference remark now has the right polarity: side 0 maps $L$ itself, not its complement, to
    Statistical Difference. The appeal to closure under complement is removed.
  - The definitions in Section 2.1 now include the verifier's auxiliary input.
- *Section 2.4.*
  - [HN24, Definition 5.13] is quoted in full; this confirms the prover quantifier used in Theorem 4.
  - The argument against reading (i) now assumes one-way functions secure against P/poly, and cites [HILL99] with
    [GGM86].
  - Theorem 4's distinguisher is noted to be uniform.
- *Section 5.*
  - Proposition 3 is proved directly, and no longer assumes that [OW93, Theorem 2] relativizes.
  - A remark on entropy queries and time-bounded Kolmogorov complexity is removed; it relied on a transfer not proved
    here.
  - The Pessiland remark now follows from Corollary 6; [HN22, Theorem 3], stated there to relativize, gives a second
    derivation.
- *Section 6.*
  - Estimate 2 holds with constant 1 for test tables.
  - The countable intersection over rational $\beta$ is made explicit.
  - $\mathrm{CircuitSAT}^A$ replaces $\mathrm{SAT}^A$ in Section 6.3.
  - The conditional Remark 7 is replaced by Theorem 7 (Section 6.5).
- *Sections 1.3 and 8.* [RS22] read at source, with consequences for Corollary 6 (reach now precision) and for
  reading (i) in Theorem 4. The comparison with the oracle of [HN22] is kept, with its page references checked at
  source.
- *Former Section 11 (unreviewed remarks).* Removed. One marked item on SRE versus 1RE moved to Section 9; the remark
  on instance checkers was dropped.
- *References.*
  - [HS22] corrected.
  - [HILL99], [IRS22], [Imp11], [DGW94] and [LMP24] added.
  - Two references no longer cited were removed.
  - [verify] tags cleared where the source was checked.

## References

- [AIKP15] S. Agrawal, Y. Ishai, D. Khurana, A. Paskin-Cherniavsky. Statistical randomized encodings: a complexity
  theoretic view. ICALP 2015, LNCS, pp. 1–13, DOI 10.1007/978-3-662-47672-7_1. Theorem 2 (author copy, PDF p. 10).
- [AR16] B. Applebaum, P. Raykov. On the relationship between statistical zero-knowledge and statistical randomized
  encodings. CRYPTO 2016, LNCS, pp. 449–477; Computational Complexity 28(4):573–616, 2019, DOI
  10.1007/s00037-018-0170-x. Read: ECCC TR15-186, whose numbering we use: Theorems 1.2–1.3 (PDF p. 4), the open
  question and the remark on [Ost91] (p. 3), §6 (PDF p. 16).
- [AW08] S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. STOC 2008, pp. 731–740, DOI
  10.1145/1374376.1374481; ACM Transactions on Computation Theory 1(1):1–54, 2009, DOI 10.1145/1490270.1490272.
  Read: ECCC TR08-005, §8: Theorem 8.3 and the preceding intuition paragraph (PDF p. 39), Theorem 8.4 (PDF p. 40).
- [BCG25] A. Barbara, A. Chiesa, Z. Guan. Relativized succinct arguments in the ROM do not exist. TCC 2025,
  pp. 400–416. Cited from the reference list of [CGY26]; not read by us. [verify]
- [BDRV18] I. Berman, A. Degwekar, R. D. Rothblum, P. N. Vasudevan. From laconic zero-knowledge to public-key
  cryptography. CRYPTO 2018. Cited through [HN24, Theorem 5.18 and footnote 6]; not read by us. [verify]
- [CGY26] A. Chiesa, Z. Guan, B. Yıldız. Can AI oversight be zero knowledge? arXiv:2610.01995v1, 1 October 2026.
  Unrefereed preprint: CLAIMED. Read: Section 1.1 with Theorem 1 (PDF p. 4), Lemma 3.19 (PDF p. 14), Section 4 with
  Theorem 4.1, Definition 4.2 and Lemma 4.4 (PDF p. 19).
- [DGOW95] I. Damgård, O. Goldreich, T. Okamoto, A. Wigderson. Honest verifier vs dishonest verifier in public coin
  zero-knowledge proofs. CRYPTO 1995, LNCS 963, pp. 325–338, DOI 10.1007/3-540-44750-4_26. Not read by us;
  bibliographic data from the publisher's record.
- [DGW94] I. Damgård, O. Goldreich, A. Wigderson. Hashing functions can simplify zero-knowledge protocol design (too).
  Technical Report RS-94-39, BRICS, November 1994; see Part 1 of [DGOW95]. Cited through [GSV98, Proposition 1 and
  its proof]; not read by us. [verify]
- [Fel86] P. Feldman. The optimum prover lives in PSPACE. Manuscript, 1986. Cited for the standard fact that an
  optimal prover against a fixed verifier is computable in polynomial space; not read by us. [verify]
- [GGM86] O. Goldreich, S. Goldwasser, S. Micali. How to construct random functions. Journal of the ACM
  33(4):792–807, 1986.
- [GMW91] O. Goldreich, S. Micali, A. Wigderson. Proofs that yield nothing but their validity or all languages in NP
  have zero-knowledge proof systems. Journal of the ACM 38(3):690–728, 1991.
- [GSV98] O. Goldreich, A. Sahai, S. Vadhan. Honest-verifier statistical zero-knowledge equals general statistical
  zero-knowledge. STOC 1998, pp. 399–408, DOI 10.1145/276698.276852. Read: the proceedings version (copy on
  O. Goldreich's web page), whose numbering we use: Theorem 3 (main result), Proposition 1 (the Random Selection
  protocol) and its proof in Section 5, Section 6 (the simulator) and Claim 6.1.
- [HILL99] J. Håstad, R. Impagliazzo, L. Levin, M. Luby. A pseudorandom generator from any one-way function. SIAM
  Journal on Computing 28(4):1364–1396, 1999.
- [HN22] S. Hirahara, M. Nanashima. Finding errorless Pessiland in error-prone Heuristica. CCC 2022, LIPIcs 234,
  25:1–25:28, DOI 10.4230/LIPIcs.CCC.2022.25. Read: abstract; Theorem 3 (p. 25:4); Theorem 4 (p. 25:5); the
  paragraph on [RS22] (p. 25:6); Definitions 10–12 (p. 25:14); Corollary 23 (p. 25:20).
- [HN24] S. Hirahara, M. Nanashima. One-way functions and zero knowledge. STOC 2024, DOI 10.1145/3618260.3649701.
  Read: ECCC TR24-063, whose numbering we use: printed p. 1 (PDF p. 3); Theorem 2.1 (PDF p. 4); printed p. 3
  (PDF p. 5); Definition 2.2, Theorems 2.3–2.5 and the remark after Theorem 2.4 (PDF pp. 5–6); printed p. 5 (PDF
  p. 7); Definitions 4.1–4.2 (PDF p. 17); simulator conventions and Definition 4.4 (PDF p. 18); Definition 4.6 (PDF
  p. 19); Definitions 5.1 and 5.5, Lemma 5.2, Lemma 5.6 (PDF p. 23), Theorem 5.11; Theorem 5.12 (PDF p. 25);
  Definitions 5.13–5.14, Theorem 5.15 (PDF p. 26); proof sketch of Theorem 5.15 and §5.5 (PDF p. 27); Theorem 5.18,
  footnote 6 and Corollary 5.19 (PDF p. 28); Theorems 6.1–6.3 (PDF pp. 39–40); Corollaries 6.4–6.5 (PDF
  pp. 41–42).
- [HS22] S. Hirahara, R. Santhanam. Errorless versus error-prone average-case complexity. ITCS 2022, LIPIcs 215,
  84:1–84:23, DOI 10.4230/LIPIcs.ITCS.2022.84. Cited by [HN24, PDF p. 5] for an instance checker.
- [Imp11] R. Impagliazzo. Relativized separations of worst-case and average-case complexities for NP. CCC 2011,
  pp. 104–114, DOI 10.1109/CCC.2011.34. Read: a copy with the proceedings page numbers; Appendix, Theorem 14 and
  Lemma 15 with their proofs (p. 114).
- [IRS22] R. Ilango, H. Ren, R. Santhanam. Robustness of average-case meta-complexity via pseudorandomness. STOC 2022,
  pp. 1575–1583, DOI 10.1145/3519935.3520051. Cited by [HN24, PDF p. 5].
- [LMP24] Y. Liu, N. Mazor, R. Pass. A note on zero-knowledge for NP and one-way functions. IACR ePrint 2024/800.
  Abstract read only.
- [Nan21] M. Nanashima. On basing auxiliary-input cryptography on NP-hardness via nonadaptive black-box reductions.
  ITCS 2021, LIPIcs 185, 29:1–29:15, DOI 10.4230/LIPIcs.ITCS.2021.29. Read: ECCC TR20-095 revision 1 and the ITCS
  version. Definition 6 and Theorem 12 have the same numbers in both; Definition 31 is in the ECCC version only.
- [Ost91] R. Ostrovsky. One-way functions, hard on average problems, and statistical zero-knowledge proofs. Structure
  in Complexity Theory Conference 1991, pp. 133–138.
- [OV07] S. J. Ong, S. Vadhan. Zero knowledge and soundness are symmetric. EUROCRYPT 2007, LNCS 4515. Read: ECCC
  TR06-139, revision 1 (23 March 2007), PDF pp. 1, 5, 10, 14 and 16. [verify] for the LNCS pages.
- [OW93] R. Ostrovsky, A. Wigderson. One-way functions are essential for non-trivial zero-knowledge. ISTCS 1993,
  pp. 3–17, DOI 10.1109/ISTCS.1993.253489. Read: extended version on A. Wigderson's web page: Theorem 1 (pp. 2–3),
  Theorem 2 and Remarks (p. 3), remark on honest-verifier zero knowledge (p. 4), definition of AVBPP (p. 6).
- [RR97] A. Razborov, S. Rudich. Natural proofs. Journal of Computer and System Sciences 55(1):24–35, 1997.
- [RS22] H. Ren, R. Santhanam. A relativization perspective on meta-complexity. STACS 2022, LIPIcs 219, 54:1–54:13.
  Full version: ECCC TR21-089. Read: both. STACS version: Question 12 (p. 54:4) and the remark on CZK (p. 54:6). Full
  version: Question 1.12, Definitions 2.7 and 2.9, Claim 2.10, Theorem 5.1, and Theorem 5.5 with its proof.
- [SV03] A. Sahai, S. Vadhan. A complete problem for statistical zero knowledge. Journal of the ACM 50(2):196–249,
  2003. Read: Section 3.1 (the definition of Statistical Difference, Theorem 3.1).
- [Vad06] S. Vadhan. An unconditional study of computational zero knowledge. SIAM Journal on Computing
  36(4):1160–1214, 2006; ECCC TR06-056.
