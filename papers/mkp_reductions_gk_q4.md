# Plain-K MKP reductions at constant error: SZK bounds, constructed machines, and Goldberg–Kabanets question 4


Draft of 16 December 2026, version 2 (with pointers to the companion paper `mkp_constant_error_szk.md` added; no
other change).

**Status.** Draft. No external peer review and no machine checking. Each main result (Theorem A with Corollary A.1,
Theorem B with Corollary C, Theorem D) had two independent in-house automated checks before this write-up: a *fresh
check*, by a reader given only a written account of the result, and an *adversarial check* that searched for errors.
The framing of Goldberg–Kabanets open question 4 (Corollary E) had a further separate check against the source. Version 1
of the paper as a whole then had two more in-house automated checks, a cross-model check and a fresh check by a reader
given only the paper; version 2 applies all the repairs they required (Section 9 lists the changes). None of these
checks is journal peer review.

Not every statement here has that status. The one-way-function clause of Corollary A.2 is asserted without proof in
the literature, in a non-uniform form only, and is not reproved here. Section 8 is *unreviewed*. The conjecture in
Section 7 is a conjecture here; its SZK/poly form is proved in the companion paper `mkp_constant_error_szk.md`.
Section 9 gives the status of each result.

An outside expert should read this before any result here is claimed. Priority is unconfirmed: the literature
searches were limited (Section 1.4). Citations marked [verify] were not confirmed at source.

**Scope.** These results concern how much failure probability a single-query randomized many-one reduction to the
exact problem MKP can tolerate before its hardness stops implying membership in SZK. They are not a route to one-way
functions or to P ≠ NP. Theorem D and Proposition F are barriers for a class of proofs; Theorems A and B sharpen
known theorems in a precision sense.

## Abstract

Fix a plain universal machine $U$ and let $\mathrm{MKP}_U=\{(x,1^s): C_U(x)\le s\}$, where $C_U$ is plain
(time-unbounded) Kolmogorov complexity. Goldberg and Kabanets (APPROX/RANDOM 2024) showed that if a decidable language
$L$ reduces to $\mathrm{MKP}_U$ by a randomized many-one reduction of running time $t_R$ with failure probability at
most $1/t_R^{16}$, then $L$ lies in NISZK, and for SAT with failure $1/p(t_R)$ they obtain $\mathrm{NP}\subseteq
\mathrm{coAM}$. Their open question 4 asks whether constant failure probability suffices. We show:

1. **Vanishing NO error (Theorem A).** If YES instances are mapped into $\mathrm{MKP}_U$ with probability at least a
   constant $\eta>0$ and NO instances with probability $o(1)$, then $L\in\mathrm{SZK}$. In fact a NO error below a
   positive constant $\varepsilon_0(L,R,U,\eta)$ suffices (Corollary A.1). For SAT this gives $\mathrm{NP}\subseteq
   \mathrm{SZK}$ and a collapse of the polynomial hierarchy (Corollary A.2).
2. **Constant two-sided error with a constant gap (Theorem B).** For every $U$, reduction $R$ and NO enumerator there
   is a constant $g$, independent of the input length, such that YES saving $g$ bits over the threshold with probability
   $2/3$, against NO error $1/3$ at the threshold, gives $L\in\mathrm{SZK}$. Consequently any saving growing to infinity
   works at every $U$, and one reduction that works with error $1/3$ for *every* optimal plain machine gives
   $L\in\mathrm{SZK}$ (Corollary C).
3. **Counterexamples (Theorem D).** For every computably enumerable set $D$ of lengths, every gap $g\ge0$ and every
   $\varepsilon>0$ there is an optimal plain machine $U$ and an honest, linear-time, one-query reduction from
   $\{w:|w|\in D\}$ to gap-$g$ $\mathrm{MKP}_U$ at threshold $|X|/2$, with perfect completeness and NO error at most
   $\varepsilon$. Taking $D$ decidable and hard gives a decidable $L\notin\mathrm{EXP}$. The construction is a
   one-random-query variant of Allender–Buhrman–Koucký (2006) Theorem 13; read with one random query, ABK's own
   machine already gives such a reduction (not honest) at error $1/8$ (Observation 5.2).
4. **Question 4, second sentence (Corollary E).** Read with $U$ fixed but arbitrary and $L$ ranging over decidable
   languages, the second sentence of Goldberg–Kabanets open question 4 has a negative answer for plain $K$: at the
   constructed $U$, constant-error hardness holds, while by Theorem A no reduction with vanishing error, in particular
   none with exponentially small error, exists. At error $1/8$ this already follows from ABK's machine; Theorem D adds
   every $\varepsilon>0$ and gap $g$, honest linear-time reductions at threshold $|X|/2$, and languages in which every
   input length carries information.
5. **Barrier (Proposition F, a short consequence of Theorem D).** No proof that uses only the decidability of $L$ and
   the additive optimality of $U$ can show that hardness of exact $\mathrm{MKP}_U$ at a fixed machine and a
   machine-independent constant error implies SZK membership, even for honest one-query reductions with perfect
   completeness.

The first sentence of question 4 (SAT) remains open, as do the readings for a particular standard machine and for
hardness at every machine simultaneously, prefix-free $K$, and growing gaps. (Prefix-free $K$ and the conjecture of
Section 7, item 8 are addressed in the companion paper `mkp_constant_error_szk.md`, in this directory: for prefix-free
$K$ it proves the coAM conclusion of the first sentence at constant error, at every optimal prefix-free machine, and
for plain $K$ it proves that conjecture in its SZK/poly form.)

## 1. Introduction

### 1.1 The question

For a fixed universal machine $U$, the *minimum Kolmogorov complexity problem* $\mathrm{MKP}$ asks, given $x$ and a
threshold $s$ in unary, whether some program of length at most $s$ makes $U$ print $x$ [GK24, §1; GK-E, Def. 2.7].
Goldberg and Kabanets [GK24] study what follows if MKP is hard under *randomized many-one reductions*, which make a
single query and output its answer. Their Theorem 5 [GK24, Thm. 5; GK-E, Thm. 1.4] reads:

> "There is a polynomial p such that, for any t_R : N → N, we have the following. If MKP is hard for SAT under a
> randomized polynomial time many-one reduction running in time t_R(n) and with failure probability at most
> 1/p(t_R(n)), then NP ⊆ coAM. If, in addition, no one-way functions exist, then NP ⊆ BPP."

Their Theorem 6 [GK24, Thm. 6] treats every decidable language: "For any polynomial t_R and decidable language L, if
MKP is hard for L under a randomized many-one reduction running in time t_R(n) and with failure probability at most
1/t_R(n)^16, then L ⊆ NISZK." (The ECCC version [GK-E, Thm. 7.1] states the same sentence ending in "coNISZK"; this
discrepancy between versions does not affect anything below, because every language we use is outside both classes.
GK's own abstract says that coNP is contained in NISZK under their hypothesis, which matches the ECCC form, so the ECCC
form appears to be the internally consistent one.)
Their Theorem 8 [GK24, Thm. 8; GK-E, Thm. 1.5, restated as Thm. 7.4] is a robustness equivalence: for decidable $L$,
membership in NISZK, hardness of MKP at failure $1/p(t_R)$, and hardness of an approximation problem under honest
one-sided reductions with failure $2^{-\mathrm{poly}(n)}$ are equivalent.

The question we address is [GK24, §6, item 4, p. 51:16], quoted verbatim:

> "4. Can we improve Theorem 5 to hold for randomized many-one reductions with constant failure probability? In
> particular, can we improve the "robustness" of many-one reductions to K, as in Theorem 8, to hold for constant
> failure probability and exponentially small failure probability?"

The ECCC version [GK-E, §9, item 4] has the same text with Theorems 1.4 and 1.5 in place of 5 and 8.

**The machine.** [GK-E, §2.1] says "Fix a universal Turing Machine U. The following three complexity measures are with
respect to this choice." [GK-E, Def. 2.1] defines $K(x)$ as the least $s$ such that some $d\in\{0,1\}^s$ makes $U(d)$
halt with output $x$, with no prefix-freeness condition, so $K$ as defined is plain complexity. [GK-E, footnote 9]
says the one $U$-sensitive inequality was chosen so that "it holds both for prefix-free and plain Kolmogorov
complexity, regardless of the choice of universal TM". We read GK's theorems as asserted for an arbitrary fixed
universal $U$, in both conventions. All our results are for **plain** complexity.

### 1.2 Our answers

- *First sentence (Theorem 5 at constant error), partial positive answers.* Theorem A moves the tolerated NO error
  from $1/p(t_R)$ to any $o(1)$ function and further to a positive constant $\varepsilon_0(L,R,U,\eta)$ that depends on
  $U$, with YES success any positive constant, for every decidable $L$; the conclusion is SZK rather than NISZK.
  Theorem B reaches constant two-sided error $1/3$ at the price of a constant additive gap $g(U,R)$. Corollary C
  reaches constant error with no gap under the hypothesis that one reduction works at every optimal machine. None of
  these settles the SAT case at constant error for a fixed machine.
- *Second sentence (robustness of Theorem 8 at constant error).* For plain $K$, with $U$ fixed but arbitrary and $L$
  any decidable language, the answer is negative (Corollary E): there are a machine $U$ and a decidable
  $L\notin\mathrm{EXP}$ such that $\mathrm{MKP}_U$ is hard for $L$ at every constant error (even with perfect
  completeness and with a constant gap, by an honest reduction at threshold $|X|/2$), while no reduction with YES
  success bounded below and NO error tending to 0 exists (Theorem A), so in particular none with failure
  $1/t_R^{16}$ and none with exponentially small failure. At error $1/8$ the same separation follows from ABK's machine
  (Observation 5.2).
- *Barrier.* By Proposition F, a positive answer for SAT at a fixed machine and a machine-independent constant error
  cannot come from a proof that is generic in both $L$ (uses only decidability) and $U$ (uses only additive
  optimality). As we read it, the proof of GK's
  Lemma 7.7 is generic in exactly this sense [GK-E, proof of Lemma 7.7: "Observe that, by the decidability of L, …"].

### 1.3 What stays open, and an honest caveat

- **SAT (sentence 1).** Open. Our counterexample languages are far outside NP; any proof for SAT must use a property
  of SAT beyond decidability (for example paddability or downward self-reducibility) or a property of $U$ beyond
  optimality, or must settle for a nonuniform conclusion (Section 7). The nonuniform conjecture of Section 7, item 8
  is proved in the companion paper `mkp_constant_error_szk.md` (its Theorem 2), giving
  $\mathrm{NP}\subseteq\mathrm{coNP/poly}$ for SAT at constant error.
- **A particular standard machine.** Open. If question 4 is read for one standard reference machine, our $U$ is not
  that machine. There is no agreed definition of such a machine; Allender, Friedman and Gasarch write that they "see
  little to be gained in trying to formulate a definition of a 'natural' universal Turing machine" [AFG13, §5].
- **Every machine simultaneously.** Open. Allender, Hirahara and Tirumala, on whose work GK §7 builds, state the
  convention that "if we say 'A is reducible to the K-random strings' we probably mean that A is reducible to the K_U
  random strings, no matter which universal machine U we are using" [AHT-E, p. 1]. Our counterexample language reduces
  at one constructed machine only. Corollary C gives SZK under this reading at error $1/3$, but not NISZK, so the
  second sentence is not settled under it.
- **An error constant allowed to depend on $U$.** Not refuted: Theorem D refutes only a constant uniform over machines
  ($\forall\varepsilon\,\exists U$), and Corollary A.1 gives SZK below a $U$-dependent constant.
- **Prefix-free $K$.** Open here. [GK-E, footnote 9] makes GK's theorems cover it; our results are plain only. The
  companion paper `mkp_constant_error_szk.md` addresses it: for prefix-free $K$ at every optimal prefix-free machine,
  one-query constant-gap hardness of SAT gives $\mathrm{NP}\subseteq\mathrm{SZK}\subseteq\mathrm{coAM}$ (the coAM
  conclusion of the first sentence), and no decidable language outside PSPACE has such a reduction.
- **Growing gap.** Open whether a fixed machine admits a constant-error reduction from some $L\notin\mathrm{NISZK}$
  with gap $g(n)\to\infty$. By Theorem B the conclusion SZK holds there for every machine.

**Caveat: the negative answer uses a constructed machine.** The machine $U$ of Theorem D has a dedicated branch that
writes the set $D$ into the complexities of the strings $0^{n+2g}p$. The effect is an additive-constant artefact: it
needs a simulation overhead $c\ge g+2+\log_2(1/\varepsilon)$, it fails for a growing gap at a fixed machine, and by
Theorem B every machine gives SZK once the gap exceeds a constant depending on the machine and the reduction. The
authors of [GK24] could fairly reply that their question concerns SAT or NP (sentence 2 opens "In particular", under
the SAT sentence, and their illustration of robustness is NP-hardness [GK24, §2.4]), or the every-machine reading. So
Corollary E removes one reading of the second sentence and constrains proofs of the rest; it does not close question 4.
In its favour, exactness at $O(1)$ precision is the stated contribution of [GK24] ("Theorem 5 is for the exact version
of K" [GK24, §4.4]), and Theorem 6 is presented there as removing the approximation term of their Theorem 7, so the
machine dependence at $O(1)$ precision is part of the question as posed rather than outside it.

### 1.4 What is new and what is not; related work

Each of Theorems A, B, D and Corollaries A.1, C, E is labelled **new statement, known technique**: we found no
published statement of it, and its methods are known. Theorem D and Corollary E are near-known: they follow a 2006
construction closely (Section 5.3). For Corollary E this is strong: its negative answer at the fixed error $1/8$ is
a direct one-random-query reading of [ABK06, Thm. 13] at ABK's unmodified machine (Observation 5.2), which we did not
find stated. What Theorem D adds, and what the label refers to, is every error $\varepsilon>0$ and every gap $g$,
honesty and linear running time, threshold exactly $|X|/2$, and density (every input length carries information,
instead of the exponentially sparse tally encoding). The searches were limited (a few web searches for work citing
[GK24] on constant failure probability or machine dependence, a screen of citing records in one bibliographic
database, and reading the papers listed below); priority is unconfirmed.

Methods and their sources:

- The computable search for bad inputs and the rank argument of [GK-E, §6]. Our step inside that toolkit: on a fixed
  plain machine, the length of a program names the threshold, and on disjoint threshold intervals the threshold names
  the bad input, so the description costs a constant instead of the $2\log(nm)$ bits of [GK-E, proof of Thm. 6.1].
- The staging by lengths in Allender–Hirahara–Tirumala's proof of their Theorem 36 [AHT-E, Thms. 35, 36]. Their
  Theorem 36 assumes a single reduction that works for every universal machine, with negligible one-sided error, and
  obtains the constant-fraction step (a $2^{-17}$ fraction of heavy mass compressible) by *constructing* the machine in
  stages; Theorems A and B obtain the analogous step at a *fixed* machine from the interval decoder. The intervals
  $(B_{j-1},B_j]$ of Section 3 are the same device as their lengths $\ell_i$ (a near link).
- Hashing into Statistical Difference and the completeness of Statistical Difference for SZK [SV03, Thm. 3.1 and
  Lemma 3.3].
- The custom optimal machine that encodes a c.e. set into random strings: Allender–Buhrman–Koucký [ABK06, Thms. 1, 4,
  12, 13] and Allender–Friedman–Gasarch [AFG13, Thm. 11].

Related results:

- **[GK24, Thms. 5, 6, 8].** Fixed $U$, exact MKP, no honesty, failure at most $1/p(t_R)$ (explicit exponents 7 in
  [GK-E, Thm. 6.1] and 16 in [GK-E, Thm. 7.1]); conclusions $\mathrm{NP}\subseteq\mathrm{coAM}$ and (co)NISZK. Neither
  covers $o(1)$ error. Theorems A and B allow much larger error but conclude only SZK. The hypotheses and conclusions
  are incomparable.
- **Saks–Santhanam [SS22, Thm. 3].** Computable languages with polynomially honest randomized non-adaptive reductions
  to the problem of approximating $K$ within an additive $\omega(\log n)$, with inverse-polynomial advantage, lie in
  $\mathrm{AM}\cap\mathrm{coAM}$. This **already tolerates constant error** (up to $1/2-1/\mathrm{poly}$), in the
  $\omega(\log n)$-gap honest setting; it is the existing constant-error result in the area. A reduction to exact MKP
  is not a reduction to the gap problem, so the results are incomparable.
- **Allender–Hirahara–Tirumala [AHT23, Thm. 15 and Remark 17].** NISZK is characterized, for decidable promise
  problems, by honest randomized many-one reductions with negligible error to their gapped random-string problem. The
  longer version [AHT-E, Thms. 14, 36] gives $\mathrm{AM}\cap\mathrm{coAM}$ without honesty for reductions that work
  at every universal machine with negligible one-sided error. Corollary C relaxes this to two-sided error $1/3$ and
  concludes SZK. For *languages* this strengthens the conclusion, since $\mathrm{SZK}\subseteq\mathrm{AM}\cap
  \mathrm{coAM}$. For *promise problems*, their "has a solution in AM ∩ coAM" (a language $B$ containing the YES set
  and disjoint from the NO set) is not the same as promise membership in SZK, and Corollary C does not literally imply
  it.
- **Allender–Friedman–Gasarch [AFG13, Thm. 11]:** "Let A be a computable set. Then there exists a universal (prefix)
  machine U such that A ≤^p_tt ov(C_U) (A ≤^p_tt ov(K_U), respectively)." The overgraph $\mathrm{ov}(C_U)$ is
  $\mathrm{MKP}_U$. Their proof encodes membership in the parity of $K_U(x)$ and uses linearly many deterministic
  queries. Theorem D is a single-query randomized analogue for length languages: a near link, not the same statement.
  With [GK24, Thm. 6] this gives a three-way picture at a chosen machine: with many queries every computable set
  reduces deterministically [AFG13]; with one query at constant error every decidable length language reduces
  (Theorem D); with one query at error $1/t_R^{16}$ no $L\notin\mathrm{NISZK}$ reduces [GK24, Thm. 6].
- **Allender–Buhrman–Koucký [ABK06].** Theorem 13 is the closest precedent for Theorem D (Section 5.3). Theorem 16 is
  the every-machine counterpart: "For every universal Turing machine U and every time-constructible function
  t(n) ≥ n, there is a recursive set A ∉ DSPACE(t) such that A ≤^P_dtt R_{C_U}", with many queries. Theorems 6 and 14
  give $\mathrm{P}=\mathrm{REC}\cap\bigcap_U\{A: A\le^P_{dtt}R_{C_U}\}$, the deterministic analogue of what a positive
  every-machine answer to question 4 would look like.
- **Cai–Downey–Epstein–Lempp–Miller [CDELM14, Thms. 2.6, 4.1]** study unrestricted truth-table access to prefix-free
  random strings across machines; noncomputable sets, a different regime.
- **Other access models.** Hirahara–Watanabe [HW16, Thm. 1.2] obtain $\mathrm{AM}\cap\mathrm{coAM}$ for
  oracle-independent randomized reductions making at most one query to MCSP with negligible error.
  Hirahara–Kawamura [HK14, verify: abstract only] study intersections across machines with restricted truth-table
  access.

## 2. Preliminaries

**Machines.** A *plain machine* is a partial computable function $M:\{0,1\}^*\to\{0,1\}^*$. Its complexity is
$C_M(x)=\min\{|p|: M(p)=x\}$ (and $\infty$ if none). A plain machine $U$ is *additively optimal* if for every plain
machine $M$ there is a constant $c_M$ with $C_U(x)\le C_M(x)+c_M$ for all $x$. All machines below are additively
optimal plain machines; "universal" means this. Write
$$\mathrm{MKP}_U=\{(x,1^s): C_U(x)\le s\},\qquad \text{gap-}g\ \mathrm{MKP}_U:\ \text{YES } C_U(x)\le s-g,\ \text{NO } C_U(x)>s.$$
The threshold is in unary, as in [GK-E, Def. 2.7]. Since there are $2^{s+1}-1$ programs of length at most $s$,
$|\{x: C_U(x)\le s\}|<2^{s+1}$.

**Self-delimiting integers.** $\mathrm{hdr}(d)$ denotes a fixed self-delimiting binary code of the positive integer
$d$, of length $O(\log d)$.

**Reductions.** A *randomized many-one reduction* $R$ to MKP is a worst-case polynomial-time algorithm that on input
$w$ of length $n$ and random tape $r\in\{0,1\}^{\rho(n)}$ outputs one pair $(X,1^S)$. Thresholds may be zero; output
lengths are arbitrary within the running time. No honesty is assumed unless stated. For fixed $w$ write
$p_s=\Pr[S=s]$ and, on fibres with $p_s>0$, $q_s(x)=\Pr[X=x\mid S=s]$. These are rationals computable from $w$ by
enumerating all $2^{\rho(n)}$ tapes. The *YES success* at $w\in L$ is $\Pr[C_U(X)\le S]$ and the *NO error* at
$w\notin L$ is $\Pr[C_U(X)\le S]$; $\varepsilon(n)$ denotes the supremum of the NO error over NO inputs of length $n$.
For promise problems, YES and NO refer to the two promise sets.

**Statistical Difference.** An instance is a pair of Boolean circuits $(C_1,C_2)$, each sampling a distribution from
uniform input bits. $\mathrm{SD}^{\alpha,\beta}$ has YES instances with total variation distance
$\Delta(C_1,C_2)\ge\alpha$ and NO instances with $\Delta(C_1,C_2)\le\beta$. Sahai and Vadhan [SV03, Thm. 3.1] proved
that $\mathrm{SD}^{2/3,1/3}$ is complete for SZK under deterministic polynomial-time many-one reductions; by their
polarization lemma [SV03, Lemma 3.3] and the remark after it ("extend it to thresholds α and β, where α² > β"),
$\mathrm{SD}^{\alpha,\beta}\in\mathrm{SZK}$ for all constants with $\alpha^2>\beta$. SZK is closed under complement
[SV03, Cor. 4.4]. We use the inclusions
$\mathrm{NISZK},\mathrm{coNISZK},\mathrm{SZK}\subseteq\mathrm{AM}\cap\mathrm{coAM}\subseteq\mathrm{PSPACE}
\subseteq\mathrm{EXP}$, as cited in [GK24] (SZK ⊆ AM ∩ coAM is due to Fortnow and Aiello–Håstad [For89, AH91,
verify]).

**Hashing.** Let $\mathrm{enc}$ be an injective encoding of the strings of length at most a polynomial bound into
$\{0,1\}^N$ for a fixed $N$ (for instance the length followed by the padded bits). For a uniformly random
$H\in\{0,1\}^{m\times N}$ over GF(2) and distinct $x\ne x'$, $\Pr_H[H\,\mathrm{enc}(x)=H\,\mathrm{enc}(x')]=2^{-m}$.
We write $H(x)$ for $H\,\mathrm{enc}(x)$ and $H_*v$ for the push-forward of a (sub)measure $v$.

**Lemma 2.1 (light mass hashes to near uniform).** Let $v$ be a submeasure on strings with total mass $u\le1$ and
$\max_x v(x)\le\lambda$. Then
$$\mathbb E_H\Big[\tfrac12\sum_{y\in\{0,1\}^m}\big|H_*v(y)-u2^{-m}\big|\Big]\le\tfrac12\sqrt{2^m\lambda u}\le\tfrac12\sqrt{2^m\lambda}.$$

*Proof.* Expand $\sum_y(H_*v(y)-u2^{-m})^2=\sum_y H_*v(y)^2-2u2^{-m}\sum_yH_*v(y)+2^m u^2 2^{-2m}$. The middle sum is
$u$, so the last two terms total $-u^22^{-m}$. The first is $\sum_{x,x'}v(x)v(x')[H(x)=H(x')]$, with expectation
$\sum_xv(x)^2+2^{-m}\big(u^2-\sum_xv(x)^2\big)$. Hence
$\mathbb E_H\sum_y(H_*v(y)-u2^{-m})^2=(1-2^{-m})\sum_xv(x)^2\le\lambda u$. By Cauchy–Schwarz over $2^m$ points,
$\sum_y|\cdot|\le\sqrt{2^m}\,(\sum_y|\cdot|^2)^{1/2}$, and by Jensen the expectation of the square root is at most the
square root of the expectation. ∎

**Lemma 2.2 (tagged circuit pairs).** Suppose $C_1,C_2$ both run $R(w)$, output the tag $S=s$, and then output samples
from distributions $P_s$, $Q_s$ that may include a common public random string $H$. Then
$\Delta(C_1,C_2)=\sum_sp_s\,\Delta(P_s,Q_s)$, and if $P_s=(H,P_{s,H})$, $Q_s=(H,Q_{s,H})$ with the same law of $H$,
then $\Delta(P_s,Q_s)=\mathbb E_H\Delta(P_{s,H},Q_{s,H})$.

*Proof.* Total variation distance of two joint laws with a common, identically distributed first coordinate is the
average of the conditional distances. ∎

## 3. Vanishing NO error: Theorem A

**Theorem A.** Let $U$ be an additively optimal plain machine and $L$ a decidable language. Let $R$ be a randomized
many-one reduction (Section 2) and $\eta\in(0,1]$ rational. Suppose that for all sufficiently large $n$ and all inputs
$w$ of length $n$:

- if $w\in L$ then $\Pr[C_U(X)\le S]\ge\eta$;
- if $w\notin L$ then $\Pr[C_U(X)\le S]\le\varepsilon(n)$, where $\varepsilon(n)\to0$.

Then $L\in\mathrm{SZK}$. No rate of convergence is required.

**Corollary A.1 (a constant NO error suffices).** Under the same hypotheses with the second replaced by
$\limsup_n\varepsilon(n)<\varepsilon_0$, the conclusion holds, where
$\varepsilon_0=\varepsilon_0(\text{decider for }L,R,U,\eta)=\min\big(\delta\alpha2^{-d},\,1/(6k)\big)>0$ with the
parameters fixed in the proof. The dependence of $\varepsilon_0$ on $U$ cannot be removed (Theorem D).

**Uniform but non-constructive.** The conclusion is ordinary uniform membership in SZK: one fixed deterministic
polynomial-time reduction to Statistical Difference. But it hardwires a cutoff $B$ defined by a $\Pi_1$ condition and a
finite table of MKP answers below $B$, which are not computable from $R$, $U$ and the decider. So the protocol is not
obtained effectively from these data.

**Calibration (the hypothesis is satisfiable and not trivial).** Every $L\in\mathrm{BPP}$ satisfies the hypotheses:
decide $w$ with error tending to 0 and output one of two fixed instances with known answers, for example a fixed string
with a threshold above its complexity, and a string not printed by the empty program with threshold 0. Every decidable
$L$ in the class of [GK24, Thm. 8] (NISZK in the RANDOM statement, coNISZK in the ECCC restatement) satisfies them by
item (1) ⇒ (2) of that theorem. A reduction that ignores its input and emits a fixed affirmative instance satisfies the
YES condition and fails the NO condition on every non-member. A decidable $L\notin\mathrm{PSPACE}$ has no reduction
satisfying the hypotheses, by Theorem A; Theorem D gives a decidable $L\notin\mathrm{EXP}$ with a reduction at constant
NO error (for a chosen $U$), so the vanishing-error condition is needed.

### 3.1 Parameters

Fix $\eta$. Choose the integer $a\ge3$ with $2^{1-a}\le\eta/2$, then an integer $k>24/\eta^2$, then positive rationals
$\alpha,\delta<1$ with $\delta+\tfrac12\sqrt{2^a\alpha}<1/(6k)$. Then build the decoder of Section 3.2 (it depends on
$\alpha$, $\delta$, $R$ and the decider for $L$), let $c$ be its compilation overhead into $U$, and fix $d$ with
$|\mathrm{hdr}(d)|+c\le d$. Finally obtain $B$ from Lemma 3.1. The order is
$\eta\to a\to k\to(\alpha,\delta)\to\text{decoder}\to c\to d\to B$; in particular $c$ is fixed before $d$, so there is no
circularity.

Call $x$ *heavy at $s$* (for a given input $w$) if $q_s(x)\ge\alpha2^{-s}$. At most $2^s/\alpha$ strings are heavy at
$s$. Write $h_s$ for the heavy mass $\sum_{x\text{ heavy at }s}q_s(x)$.

### 3.2 Heavy outputs on NO instances

**Lemma 3.1.** There is an integer $B$ such that for every $w\notin L$,
$$\Pr[S>B\ \text{and}\ X\ \text{heavy at}\ S]\le\delta. \tag{1}$$

Only the NO hypothesis is used. Because $L$ is decidable and the tapes of $R$ can be enumerated, the left side of (1)
is a rational number computable from $(w,B)$. Neither $C_U$ nor any estimate of $\varepsilon$ is used in the search.

*Proof.* Suppose that for every $B$ some NO input violates (1). Define $B_0=0$ and, for $j\ge1$, let $w_j$ be the
first NO input in length-lexicographic order that violates (1) at $B_{j-1}$, and let $B_j$ be the largest threshold in
the support of $S$ on input $w_j$. A violation gives $\Pr[S>B_{j-1}]>\delta>0$, so $B_j>B_{j-1}$. The $w_j$ are
distinct: an earlier $w_i$ has all thresholds at most $B_i\le B_{j-1}$, so it cannot violate (1) at $B_{j-1}$. Hence
$|w_j|\to\infty$. Each step of this search halts under the hypothesis.

*The decoder.* Consider the following partial computable plain machine $\mathrm{Dec}$. On input
$\mathrm{hdr}(d)\,y$ with $|y|=\ell$, set $s=\ell+d$. Run the search above until the first $j$ with $s\le B_j$, so
that $s\in(B_{j-1},B_j]$ (the threshold $s$ alone recovers $j$ and $w_j$). If $p_s=0$ on $w_j$, diverge. Otherwise
list the strings $x$ with $q_s(x)>0$ for input $w_j$ in order of decreasing $q_s(x)$, breaking ties
lexicographically, and print the one whose zero-based rank is the binary number $y$; diverge if there is none.
$\mathrm{Dec}$ reads $d$ from its input, so it does not depend on $d$; it depends on $\alpha$, $\delta$, $R$ and the
decider for $L$. By additive optimality there is $c$ with $C_U(x)\le C_{\mathrm{Dec}}(x)+c$, and $d$ was fixed with
$|\mathrm{hdr}(d)|+c\le d$.

*Counting.* Fix $j$ and $s\in(B_{j-1},B_j]$ with $s\ge d$. Each of the first $2^{s-d}$ strings in the order at $s$
(or all of them, if fewer) is printed by $\mathrm{Dec}$ from an input of length $|\mathrm{hdr}(d)|+s-d$, so it has
$C_U(x)\le|\mathrm{hdr}(d)|+s-d+c\le s$. The heavy strings form an initial segment of the order and number at most
$2^s/\alpha$. If they number at most $2^{s-d}$, all are covered. Otherwise the first $2^{s-d}$ strings are all heavy
and, the order being by decreasing mass, carry at least the fraction $2^{s-d}/(2^s/\alpha)=\alpha2^{-d}$ of the heavy
mass. Since $\alpha2^{-d}\le1$, in both cases (and when there are no heavy strings) the covered mass at $s$ is at
least $\alpha2^{-d}h_s$.

For all late $j$ we have $B_{j-1}\ge d$. Since every threshold of $w_j$ above $B_{j-1}$ lies in $(B_{j-1},B_j]$,
multiplying by $p_s$ and summing gives, on $w_j$,
$$\Pr[C_U(X)\le S]\ \ge\ \alpha2^{-d}\Pr[S>B_{j-1},\ X\text{ heavy at }S]\ >\ \delta\alpha2^{-d}.$$
This fixed positive lower bound on the NO error at inputs $w_j$ with $|w_j|\to\infty$ contradicts $\varepsilon(n)\to0$
(and also contradicts $\limsup\varepsilon(n)<\delta\alpha2^{-d}$, which is the Lemma's part in Corollary A.1). ∎

The set $\{x:C_U(x)\le s\text{ for some }s\le B\}$ is finite, so the answers of $\mathrm{MKP}_U$ at thresholds at most
$B$ can be hardwired into one finite table. Neither $B$ nor this table is needed by the decoder.

### 3.3 A Statistical Difference instance

Given $w$, construct two sampling circuits. Both run $R(w)$ on fresh coins, obtain $(X,s)$, and output the tag $s$.
All output fields are padded to a common polynomial length.

- If $s\le B$: $C_1$ outputs the hardwired bit $[C_U(X)\le s]$; $C_2$ outputs the bit 0.
- If $s>B$: let $m=s+a$ (polynomial, since $s$ is given in unary). Both sample a uniform $H\in\{0,1\}^{m\times N}$ and
  output $H$; then $C_1$ outputs $H(X)$ and $C_2$ outputs $m$ independent uniform bits.

The circuits specify two separate distributions with the same marginal law of $H$: each samples its own $H$, and they
share no randomness. There is no rejection sampling, so rare thresholds cost
nothing. (With binary thresholds one would first cap $s$ at $|x|+O(1)$, above which the answer is trivially YES.) By
Lemma 2.2, $\Delta=\sum_sp_s\Delta_s$ with $\Delta_s$ the conditional distance.

*YES inputs.* For $s\le B$, $\Delta_s=\Pr[C_U(X)\le s\mid S=s]$. For $s>B$ and each $H$, the strings with
$C_U(x)\le s$ hash to fewer than $2^{s+1}$ values; the event "the last field lies in this image" has probability at
least $\Pr[C_U(X)\le s\mid S=s]$ under $C_1$ and less than $2^{s+1}/2^m=2^{1-a}$ under $C_2$. Hence
$\Delta\ge\Pr[C_U(X)\le S]-2^{1-a}\ge\eta-2^{1-a}\ge\eta/2$.

*NO inputs.* The thresholds $s\le B$ contribute $\sum_{s\le B}p_s\Pr[C_U(X)\le s\mid S=s]\le\varepsilon(n)$. For $s>B$
split $q_s$ into its heavy part (mass $h_s$) and its light part $v$ (mass $u=1-h_s$, unnormalized, with
$\max v\le\alpha2^{-s}$). Compare with uniform split as $h_s\cdot\mathrm{Unif}+u\cdot\mathrm{Unif}$. The heavy part is
at half-$L_1$ distance at most $h_s$ from a uniform submeasure of the same mass, and by Lemma 2.1 the light part is at
expected distance at most $\tfrac12\sqrt{2^{s+a}\alpha2^{-s}}=\tfrac12\sqrt{2^a\alpha}$. By Lemma 2.2 (the field $H$ is
output) and (1),
$$\Delta\le\varepsilon(n)+\delta+\tfrac12\sqrt{2^a\alpha}.$$

*Amplification.* Let $(C_1^{\otimes k},C_2^{\otimes k})$ be $k$ independent copies. On NO inputs with
$\varepsilon(n)<1/(6k)$, telescoping gives distance at most $k\Delta<k\cdot(1/(6k)+1/(6k))=1/3$. On YES inputs, take an
event $E$ with $C_1(E)-C_2(E)\ge\eta/2$ (it need not be efficiently testable; it only witnesses distance) and
threshold the empirical frequency of $E$ among the $k$ samples at the midpoint. By Chebyshev each side errs with
probability at most $\frac{1/(4k)}{(\eta/4)^2}=4/(k\eta^2)<1/6$, so the product distance exceeds $2/3$. (The $k$-fold
product is optional: $\Delta_{\rm yes}\ge\eta/2$ against $\Delta_{\rm no}$ arbitrarily small satisfies
$\alpha^2>\beta$ for polarization.)

For the finitely many input lengths at which $\varepsilon(n)\ge1/(6k)$ or the hypotheses have not yet taken hold, map
inputs to a fixed YES or NO instance of SD according to membership in $L$ (decidable). This is a deterministic
polynomial-time reduction from $L$ to $\mathrm{SD}^{2/3,1/3}$, so $L\in\mathrm{SZK}$ by [SV03, Thm. 3.1]. This proves
Theorem A. For Corollary A.1, Lemma 3.1 holds when $\limsup\varepsilon<\delta\alpha2^{-d}$, and the amplification step
holds when $\varepsilon(n)<1/(6k)$ for all large $n$. ∎

Replacing the circuit pair by a test of distance from uniform with a constant gap would need a separate argument to
reach NISZK; we do not claim NISZK.

### 3.4 SAT

**Corollary A.2.** Suppose SAT satisfies the hypotheses of Theorem A (or of Corollary A.1) at some additively optimal
plain machine. Then:

1. $\mathrm{NP}\subseteq\mathrm{SZK}$, hence $\mathrm{NP}\subseteq\mathrm{coAM}$ and the polynomial hierarchy collapses
   [BHZ87, verify; as cited in GK24].
2. *(Non-uniform form asserted without proof in the literature; not reproved here.)* Hirahara and Nanashima write, in
   the ECCC version [HN24, §3.1]: "Combining the ideas behind these two results, it is possible to prove the
   following: If NP ⊆ SZK and NP ⊄ i.o.P/poly, then there exists a one-way function", relying on Ostrovsky's reduction
   from SZK problems to inverting functions [Ost91, verify] (their footnote 5 discusses its adaptivity); in the
   surrounding text of [HN24] the one-way functions are secure against P/poly adversaries. So, granting that
   assertion, under the hypothesis $\mathrm{NP}\not\subseteq\text{i.o.P/poly}$ implies such a one-way function.

   The uniform form that would match the second clause of [GK24, Thm. 5] — $\mathrm{NP}\subseteq\mathrm{SZK}$ and no
   (infinitely-often) one-way function give $\mathrm{NP}\subseteq\mathrm{BPP}$ — is **not** asserted by either source
   for this hypothesis, and we do not claim it: for this paper it is open. The remark in [GK-E, §7, after Thm. 7.2],
   which appears in the ECCC version only, "One can also obtain Item 2 of Theorem 6.1 from Theorem 7.1 by combining
   ideas from [Ost91; OW93] and [Nan21]. (See [HN24] for a further explanation.)", derives the uniform clause from the
   coNISZK conclusion of their Theorem 7.1 under their reduction hypothesis, not from $\mathrm{NP}\subseteq
   \mathrm{SZK}$.

*Proof of 1.* SZK is closed under deterministic many-one reductions, so SAT ∈ SZK gives NP ⊆ SZK; then use
$\mathrm{SZK}\subseteq\mathrm{AM}\cap\mathrm{coAM}$. ∎

**Quantifier.** [GK-E, Def. 2.18] defines strong invertibility "for all sufficiently large n" and states: "we will use
the statement that 'one-way functions do not exist' to mean that every poly-time computable function … is strongly
invertible". So "no one-way functions exist" in [GK24, Thm. 5] means that no *infinitely-often* one-way function
exists. That is the quantifier a uniform form of item 2 would need; as said there, no such form is claimed here.
Whether the absence of one-way functions alone gives $\mathrm{SZK}\subseteq\mathrm{BPP}$ for general SZK is not
claimed either; the known statement of that form assumes the absence of auxiliary-input one-way functions
[OW93, verify].

Corollary A.2 is a conditional barrier statement, like [GK24, Thm. 5]: its hypothesis has no known inhabitation
witness, and by item 1 inhabiting it collapses the polynomial hierarchy.

## 4. Constant two-sided error with a constant gap: Theorem B and Corollary C

**Theorem B.** Let $U$ be an additively optimal plain machine, $L$ a language or promise problem whose NO set is
computably enumerable with a fixed enumerator, and $R$ a randomized many-one reduction. There is an integer $g\ge1$,
independent of the input length, of the input and of $B_0$ below, depending on $U$, $R$, the enumerator, the fixed
search schedule of Section 4.1 and the slack $1/128$ in (2), with the following property. If there is $B_0\ge0$ such
that for all sufficiently long promised inputs
$$\text{YES: }\Pr\big[C_U(X)\le S-g\cdot\mathbf 1\{S>B_0\}\big]\ge2/3,\qquad
\text{NO: }\Pr\big[C_U(X)\le S\big]\le1/3,$$
then $L\in\mathrm{SZK}$ (promise SZK for promise problems).

The quantifier order is $\forall U\ \forall(L,R,\text{enumerator})\ \exists g\ \forall B_0$. The proof gives
$g=d+26$ with $d$ at least the compilation cost of the decoder of Section 4.1 into $U$ plus a header; it gives no
numerical $g$ uniform in $R$, and **no $g$ can be uniform in $U$** (Theorem D).

**Corollary B.1 (growing saving, every machine).** If instead the YES condition is
$\Pr[C_U(X)\le S-\gamma]\ge2/3$ with a saving $\gamma\to\infty$ — growing with the input length, or with $S$, or with
$|X|$ when $S\le|X|$ — and the NO condition is as in Theorem B, then $L\in\mathrm{SZK}$, for every additively optimal
plain $U$. *Proof.* Take $g$ from Theorem B. For saving in the input length, $\gamma\ge g$ on all long inputs and
$B_0=0$ works. For saving in $S$ (or in $|X|\ge S$), choose $B_0$ with $\gamma\ge g$ whenever $S>B_0$. ∎

**Corollary C (exact, one reduction for every machine).** Suppose one reduction $R$ has the property that for **every**
additively optimal plain machine $V$, on all sufficiently long promised inputs (the starting length may depend on $V$),
YES success at $\mathrm{MKP}_V$ is at least $2/3$ and NO error at most $1/3$. If the NO set is c.e., then
$L\in\mathrm{SZK}$.

*Proof.* Fix one machine $U$ and take $g$ from Theorem B for $U$, $R$ and the enumerator. Let $V$ accept only programs
of the form $0^gp$ and set $V(0^gp)=U(p)$. Then $V$ is additively optimal and $C_V=C_U+g$. The hypothesis at $V$ gives,
on long YES inputs, $\Pr[C_U(X)\le S-g]\ge2/3$, which implies the YES condition of Theorem B for any $B_0$; the
hypothesis at $U$ gives the NO condition. ∎

The step needs one reduction for all machines. If each machine had its own reduction, the step would fail: the
reduction of Example 5.1 below satisfies the fixed-machine hypothesis at one machine and not Corollary C's.

**Calibration.** Every $L\in\mathrm{BPP}$ satisfies Theorem B and Corollary C: decide $w$ with error at most $1/6$, then
emit $(0^N,1^{\lfloor N/2\rfloor})$ on acceptance and a uniform $N$-bit string with threshold $1^{\lfloor N/2\rfloor}$
on rejection ($N=n$). At every fixed machine $C(0^N)\le\log N+O(1)\le N/2-g$ for large $N$, and a uniform $N$-bit
string has complexity at most $N/2$ with probability below $2^{1-N/2}$. Every decidable $L$ in the class of
[GK24, Thm. 8] satisfies Corollary B.1 by item (3) of that theorem, whose gap is $\omega(\log n)$ and $n^{o(1)}$, so
grows, and works at every machine eventually. The same languages also inhabit Corollary C's exact every-machine
hypothesis, so it is not about BPP only: [GK-E, Def. 2.5] puts the gap $g(n)=\omega(\log n)$ of item (3) on the NO side
above the threshold $s$; replace the query threshold $s$ by $s+\lfloor g/2\rfloor$. Since $C_V=C_U\pm O(1)$ for any two
additively optimal plain machines, at every $V$ the YES side ($C_V\le s+O(1)$) and the NO side
($C_V>s+g-O(1)$) are on the correct sides of $s+\lfloor g/2\rfloor$ for large $n$.
Swapping the two branches of the calibration reduction violates both conditions; Example 5.1 satisfies the gap-0
fixed-machine condition for an $L\notin\mathrm{SZK}$, so a positive gap is needed in Theorem B.

### 4.1 Recovering every heavy output

Given $d\ge1$, call $x$ *$d$-heavy at $s$* (for input $w$) if $q_s(x)\ge2^{d-s}$; at most $2^{s-d}$ strings are
$d$-heavy at $s$. For an input $w$ and a cutoff $t$ consider
$$\Pr[S\le t,\ C_U(X)\le S]\ +\ \Pr[S>t,\ X\ d\text{-heavy at }S]\ \le\ 1/3+1/128. \tag{2}$$

**Claim 4.1.** For a suitable fixed $d$ and every $b^*$ there is $t\ge b^*$ such that all sufficiently long NO inputs
satisfy (2) at cutoff $t$.

*Computability of violations.* For fixed $(w,t,d)$ the second term of (2) is a rational computable by enumerating the
tapes of $R$. The first term is lower semicomputable: dovetail $U$ on all programs of length at most $t$ and count each
eligible pair once. Hence strict violation of (2) is computably enumerable, and NO inputs are enumerated by the fixed
enumerator. The exact table at cutoff $t$ is never needed.

*The decoder.* $\mathrm{Dec}$ takes input $\mathrm{hdr}(d)\,y$ with $|y|=\ell$, sets $s=\ell+d$ and $b=d+16$, and runs
stages. At each stage it dovetails, by a fixed computable schedule, over all $t\ge b$ and all enumerated NO inputs $w$
of length at least $t$, looking for a violation of (2) at cutoff $t$ such that the largest threshold $b'$ in the support
of $S$ on $w$ satisfies $b'>t$. For the first such witness it records the interval $(t,b']$ and the input $w$, and
continues with $b=b'$. When an interval containing $s$ is recorded, it orders the strings with $q_s(x)>0$ on the
corresponding $w$ by decreasing $q_s$, ties broken lexicographically, and prints the string of zero-based rank $y$. It
may diverge for skipped thresholds, missing ranks or searches that never succeed. Because $d$-heavy means
$q_s(x)\ge2^{d-s}$ and the order is by decreasing $q_s$, every $d$-heavy string precedes every light one, so the at
most $2^{s-d}$ heavy strings occupy ranks below $2^{s-d}$. The decoder contains no $B_0$. Searching over all $t\ge b$
avoids assuming that (2) is monotone in the cutoff.

The compilation cost $c$ of $\mathrm{Dec}$ into $U$ does not depend on $d$. Fix $d$ with
$|\mathrm{hdr}(d)|+c\le d$.

*Proof of Claim 4.1.* Suppose not: there is $b^*$ such that for every $t\ge b^*$ there are arbitrarily long NO inputs
violating (2) at $t$. On sufficiently long NO inputs the first term of (2) is at most the NO error, so at most $1/3$;
a violation then forces positive heavy mass above $t$, so $b'>t$. Hence every stage of $\mathrm{Dec}$'s search succeeds
(it eventually tries some $t\ge\max(b,b^*)$ with a long violator). The recorded intervals $(t_j,b'_j]$ are disjoint and
increasing ($t_{j+1}\ge b'_j>t_j$), and the inputs satisfy $|w_j|\ge t_j\to\infty$.

On $w_j$, every $d$-heavy string at a supported threshold $s\in(t_j,b'_j]$ has rank below $2^{s-d}$, so it is printed
by $\mathrm{Dec}$ from an input of length $|\mathrm{hdr}(d)|+s-d$, giving $C_U(x)\le s$ (note $s>t_j\ge d+16$). Every
supported threshold above $t_j$ lies in $(t_j,b'_j]$. So the two events in (2) at cutoff $t_j$ are disjoint sub-events
of $\{C_U(X)\le S\}$, and on $w_j$ the NO error exceeds $1/3+1/128$. Since $|w_j|\to\infty$ this contradicts the NO
condition. ∎

Unlike Lemma 3.1, nothing here is multiplied by $2^{-d}$: heavy mass is charged in full, because the definition of
heavy is raised to $2^{d-s}$. This is why a constant error $1/3$ survives, at the price of the gap.

Set $g=d+26$.

### 4.2 The hash test

By Claim 4.1 choose $b\ge\max(B_0,d+16)$ such that (2) holds at cutoff $b$ on all sufficiently long NO inputs. Build two
sampling circuits uniformly from $w$, both running $R(w)$, outputting the tag $s$, and padded to a common polynomial
length.

- For $s\le b$: $C_1$ outputs the hardwired bit $[C_U(X)\le s]$ (one finite table, since there are finitely many
  programs of length at most $b$); $C_2$ outputs 0.
- For $s>b$: let $m=s-d-16\ge1$. Both sample a uniform $H\in\{0,1\}^{m\times N}$ and output it; $C_1$ appends $H(X)$
  and $C_2$ appends $m$ uniform bits.

*YES.* Since $b\ge B_0$, the YES condition gives
$\Pr[S\le b,\ C_U(X)\le S]+\Pr[S>b,\ C_U(X)\le S-g]\ge2/3$. For $s>b$ the strings with $C_U(x)\le s-g$ hash to fewer
than $2^{s-g+1}$ points, a fraction below $2^{s-g+1-m}=2^{-9}$ of the range. As in Section 3.3,
$\Delta\ge2/3-2^{-9}>0.65$, including the small-threshold branch, where no saving is needed.

*NO.* For $s>b$ discard the $d$-heavy submeasure (it contributes at most its mass) and apply Lemma 2.1 to the light
submeasure $v$ with $\lambda=2^{d-s}$: its expected contribution is at most
$\tfrac12\sqrt{2^m2^{d-s}}=\tfrac12\cdot2^{-8}=1/512$. With (2),
$$\Delta\le1/3+1/128+1/512<0.35.$$

*Conclusion.* Since $0.65^2=0.4225>0.35$, polarization [SV03, Lemma 3.3 and the remark after it] applies. For
completeness, a direct amplification with explicit constants: by the XOR construction of [SV03, §3.2], sampling 64
copies, each from $C_1$ or $C_2$ according to a uniformly random choice vector of prescribed parity (even versus odd),
turns distance $\Delta$ into $\Delta^{64}$; then take $k=\lceil16/0.65^{128}\rceil$ independent repetitions. On NO the
distance is at most $k\cdot0.35^{64}<10^{-3}$ by telescoping. On YES an event attaining the single-copy distance after
the parity step has probabilities separated by at least $0.65^{64}$, and thresholding the empirical frequency at the
midpoint errs by at most $1/(k\cdot0.65^{128})\le1/16$ on each side by Chebyshev, so the distance is at least $7/8$.
Hardwire the finitely many short promised inputs. Then $L$ reduces to $\mathrm{SD}^{2/3,1/3}$ and
$L\in\mathrm{SZK}$ [SV03, Thm. 3.1]. As in Theorem A the membership is uniform and non-constructive. ∎

**Margins.** The constants 16 and 26 are not tight: optimizing the margins gives about $g=d+12$ (unreviewed). This does
not matter, since $d$, which is at least the compilation cost of the decoder, dominates.

## 5. Counterexamples, and the second sentence of question 4

### 5.1 A first example

**Example 5.1.** Let $L$ be a decidable tally language with $L\notin\mathrm{EXP}$ (Section 5.2 gives one). Let $W$ be
an additively optimal plain machine. Define $U(1111z)=W(z)$; for any other program $p$, $U(p)=p$ if $1^{|p|}\in L$ and
$U(p)$ diverges otherwise. Then $U$ is additively optimal ($C_U\le C_W+4$). The reduction maps $1^n$ to
$(x,1^n)$ with $x$ uniform in $\{0,1\}^n$, and other inputs to the fixed NO instance $(x_0,1^0)$, where $x_0$ is any
fixed string other than the output (if any) of the empty program; since the empty program is the only program of
length 0, $C_U(x_0)>0$.

- If $1^n\in L$, every $x$ not starting with 1111 is its own program: YES success at least $15/16$.
- If $1^n\notin L$, no program outside the 1111 branch prints an $n$-bit string with length at most $n$ (it would have
  length $n$, and those diverge), and there are fewer than $2^{n-3}$ programs $1111q$ of length at most $n$: NO error
  below $1/8$.

Since $\mathrm{SZK}\subseteq\mathrm{PSPACE}\subseteq\mathrm{EXP}$, $L\notin\mathrm{SZK}$. So "decidable $L$, constant
two-sided error at exact $\mathrm{MKP}_U$ ⇒ $L\in\mathrm{SZK}$" is false for some additively optimal plain machine.
Replacing the prefix $1111$ by $1^c$ (with $L$ and the reduction unchanged) gives YES success at least $1-2^{-c}$ and
NO error below $2^{n-c+1}/2^n=2^{1-c}$; this family (or Theorem D) shows that the dependence of $\varepsilon_0$ on $U$
in Corollary A.1 cannot be removed. Theorem A is unaffected. On NO inputs the output at $S=n$ is flat on $2^n$ points,
all heavy, so for every $B$ each NO input $1^n$ with $n>B$ has $\Pr[S>B,\ X\text{ heavy at }S]=1>\delta$: the
conclusion of Lemma 3.1 fails, as it must, because its hypothesis $\varepsilon(n)\to0$ fails, and the NO error (below
$2^{1-c}$) is above the bound $\delta\alpha2^{-d}$ that the Lemma's proof forces.

### 5.2 Theorem D

**Theorem D.** Let $D$ be a computably enumerable set of positive integers and $L_D=\{w:|w|\in D\}$. The quantifier
order is
$$\forall D\ (\text{c.e.})\ \ \forall g\ge0\ \ \forall\varepsilon\in(0,1)\ \ \exists U=U(D,g,\varepsilon)\ \
\exists R=R(g),$$
where $U$ is an additively optimal plain machine and $R$ is an honest, linear-time randomized many-one reduction
producing $(X,1^S)$ with
$$w\in L_D\ \Rightarrow\ \Pr[C_U(X)\le S-g]=1,\qquad w\notin L_D\ \Rightarrow\ \Pr[C_U(X)\le S]\le\varepsilon.$$
$R$ depends only on $g$ and $|w|$; it does not depend on $D$ or on $\varepsilon$. It makes one query, has perfect
completeness, uses $n-1$ random bits, and its threshold is exactly $S=|X|/2$. The machine $U$ is fixed at all input
lengths.

*Proof.* Choose an integer $c$ with
$$c\ \ge\ g+2+\log_2(1/\varepsilon).$$
(This is the exact condition used; for $\varepsilon<1$ it forces $c\ge g+3$.) Fix an additively optimal plain machine
$V$. Define $U$:

- on programs $1^cz$: $U(1^cz)=V(z)$, so $C_U\le C_V+c$ and $U$ is additively optimal;
- on a program $p$ that starts with 0, with $n=|p|$: wait until $n$ is enumerated into $D$, then print $0^{n+2g}p$;
- on every other program: diverge.

The two branches are disjoint since $c\ge1$. A program $q$ in the second branch prints a string of length $2|q|+2g$.

On an input $w$ of length $n\ge1$, the reduction samples $p$ uniformly among the $2^{n-1}$ strings of length $n$ that
start with 0 and outputs
$$S=n+g,\qquad X=0^{n+2g}p,\qquad |X|=2S.$$

*YES lengths.* $p$ is itself a program of length $n=S-g$ that prints $X$.

*NO lengths.* No program of the second branch prints $X$: such a $q$ would need $2|q|+2g=|X|=2n+2g$, so $|q|=n$, and
every program of length $n$ in that branch diverges because $n\notin D$. Programs $1^cz$ with $|1^cz|\le S$ have
$|z|\le S-c$; there are $2^{S-c+1}-1<2^{S-c+1}$ of them (none when $S<c$), each with at most one output. The strings
$X$ are distinct for distinct $p$. So
$$\Pr[C_U(X)\le S]<\frac{2^{S-c+1}}{2^{n-1}}=2^{g+2-c}\le\varepsilon.$$

*The empty input* (a NO instance, since $0\notin D$) is mapped to $(11,1^1)$. The programs of length at most 1 are the
empty string (diverges), 0 (second branch with $n=1$; it can only print $0^{1+2g}0\ne11$) and 1 (diverges, since
$c\ge2$). So $C_U(11)>1$. ∎

**A hard decidable $D$.** Enumerate pairs $(M,k)$ of deterministic machines and positive integers so that each pair
occurs at infinitely many positions. At position $n\ge1$, with indicated pair $(M,k)$, put $n\in D$ iff $M$ does not
accept $0^n$ within $2^{n^k}$ steps. $D$ is decidable by bounded simulation. If some $M$ decided $L_D$ in time
$2^{C n^{k_0}}$, take an occurrence $n$ of $(M,k)$ with $k>k_0$ and $n$ large enough that $2^{Cn^{k_0}}\le2^{n^k}$;
then $n\in D$ iff $M$ rejects $0^n$ iff $0^n\notin L_D$ iff $n\notin D$, a contradiction. So $L_D\notin\mathrm{EXP}$,
and hence $L_D\notin\mathrm{NISZK}\cup\mathrm{coNISZK}\cup\mathrm{SZK}$, all of which lie in
$\mathrm{AM}\cap\mathrm{coAM}\subseteq\mathrm{PSPACE}\subseteq\mathrm{EXP}$. (A unary space-hierarchy diagonal would
give $L_D\notin\mathrm{PSPACE}$ with $L_D\in\mathrm{EXPSPACE}$, which also suffices; unreviewed remark.)

**What Theorem D refutes**, with exact quantifiers:

1. "For every additively optimal plain $U$ and every decidable $L$: a constant-error randomized many-one reduction from
   $L$ to exact $\mathrm{MKP}_U$ implies $L\in\mathrm{SZK}$." False for some $U$ (already Example 5.1).
2. "There is a gap $g$ such that for every $U$, constant-error reductions to gap-$g$ $\mathrm{MKP}_U$ imply SZK."
   False for every fixed $g$, even with perfect completeness and NO error $\varepsilon$. So $g$ in Theorem B cannot be
   uniform in $U$.

**What survives.** Theorem B, in its order $\forall U\,\forall(L,R)\,\exists g(U,R,\text{enumerator})$: at the machine
of Theorem D the decoder of Section 4.1 must be compiled through the $1^c$ branch, so $d>c>g$ and Theorem B's gap
$d+26$ exceeds the gap of the counterexample. (Sanity check: with $d>g+1$ no string is $d$-heavy for Theorem D's
reduction, NO outputs hash to uniform, and the YES side of Theorem B fails for lack of saving.) Corollary B.1, since a
fixed machine cannot realise a growing $c$. Corollary C, since the counterexample works at one machine only. Theorem A
and [GK24, Thms. 6, 8]: in these families the NO error is a constant of order $2^{-c}$, consistent with the bound
$\varepsilon>\delta\alpha2^{-d}$ forced by Lemma 3.1.

**Not given (open).** One machine $U$ that works for every $\varepsilon$, or for a gap $g(n)\to\infty$: at a fixed
machine the condition $c\ge g+2+\log_2(1/\varepsilon)$ fails for large $g$ or small $\varepsilon$.

### 5.3 Credit: Allender–Buhrman–Koucký Theorem 13

The construction is a one-random-query variant of [ABK06, Thm. 13], which reads: "For any recursively enumerable set A,
there is a universal Turing machine U such that if C = {0^{2^x} : x ∈ A}, then C ≤^P_dtt R_{C_U}." Its proof has the
same skeleton: one branch simulates a standard machine; the other branch runs a standard machine on its input to get
$y$, checks whether $0^{2^{|y|}}\in C$ (a length in the c.e. set), and if so prints the padded string $y0^5$; the
disjunctive truth-table reduction queries $y0^5$ for *all* $y$ of length $n$. The device "reserve a prefix for the
standard machine and count the remaining short descriptions" also drives [ABK06, Thms. 4, 14]. Relative to Theorem 13,
Theorem D uses one *uniformly random* query instead of a dtt over all $y$, so the exponentially sparse encoding
$0^{2^n}$ disappears and every length carries information; it is honest (query length linear in the input length);
and it has tunable error $\varepsilon$ and gap $g$ at threshold exactly $|X|/2$. A one-random-query form of
Theorem 13 follows from ABK's counting; we did not find it stated.

**Observation 5.2 (one random query on ABK's unmodified machine).** In the proof of [ABK06, Thm. 13] (author copy,
p. 14), with a standard machine $U_{\rm opt}$, the machine is $U(0ds)=U_{\rm opt}(d)s$ for $s\in\{0,1\}^5$, and
$U(1d)=y0^5$ for $y=U_{\rm opt}(d)$ if $0^{2^{|y|}}\in C$. For $|y|=n$:

- if $0^{2^n}\in C$, then $C_U(y0^5)\le C_{U_{\rm opt}}(y)+1\le n+2$ for every $y$ (taking $C_{U_{\rm opt}}(y)\le n+1$,
  as for ABK's $U_{\rm opt}$ with $U_{\rm opt}(1d)=d$);
- if not, the only programs printing $y0^5$ are $0d0^5$, so $C_U(y0^5)=C_{U_{\rm opt}}(y)+6$, which is at most $n+2$
  only when $C_{U_{\rm opt}}(y)\le n-4$, for fewer than $2^{n-3}$ strings $y$.

So the map $0^{2^n}\mapsto(y0^5,1^{n+2})$ with $y$ uniform in $\{0,1\}^n$ (other inputs to a fixed NO instance) is a
one-query randomized many-one reduction from the tally set $C$ to $\mathrm{MKP}_U$ with perfect completeness and NO
error below $1/8$. It is not honest: the query length is $\log|w|+5$. Taking $A$ decidable but hard enough (a diagonal
as in Section 5.2, against time $2^{2^{kn}}$ for every $k$) gives a decidable $C\notin\mathrm{EXP}$. So the negative
answer of Corollary E at the fixed error $1/8$ follows directly from ABK's machine. This was checked against ABK's
proof once, in the fresh check of the paper; it is not part of the two-check gate of the main theorems. Relative to
it, Theorem D adds every $\varepsilon>0$ and every gap $g$, honesty and linear time, threshold exactly $|X|/2$, and
density (every input length carries information).

### 5.4 The second sentence of question 4

**Corollary E.** For plain $K$: for every constant $\varepsilon>0$ and $g\ge0$ there are an additively optimal plain
machine $U$ and a decidable $L\notin\mathrm{EXP}$ such that

- (a) $\mathrm{MKP}_U$, and gap-$g$ $\mathrm{MKP}_U$ at threshold $|X|/2$, is hard for $L$ under an honest one-query
  randomized many-one reduction with perfect completeness and NO error at most $\varepsilon$ (Theorem D);
- (b) $\mathrm{MKP}_U$ is not hard for $L$ under any randomized many-one reduction (Section 2) whose YES success is
  at least a positive constant and whose NO error tends to 0. In particular it is not hard for $L$ with failure at most
  $1/t_R^{16}$, for a polynomial running time $t_R(n)\ge n$, and not with exponentially small failure.

So, read with $U$ fixed but arbitrary and $L$ any decidable language, the second sentence of [GK24, §6, question 4]
has a negative answer for plain $K$ at constant gap: Theorem 8's robustness does not extend to constant failure
probability, and at this machine constant failure and exponentially small failure are separated for $L$.

*Proof.* Take $D$ decidable with $L_D\notin\mathrm{EXP}$ (Section 5.2) and $(U,R)$ from Theorem D. Item (a) is
Theorem D. For (b), such a reduction satisfies the hypotheses of Theorem A at $U$; Theorem A holds for every additively
optimal plain machine, this one included, and needs its hypotheses only for large $n$. So $L\in\mathrm{SZK}\subseteq
\mathrm{EXP}$, a contradiction. Failure at most $1/t_R^{16}$ with $t_R(n)\ge n$ gives YES success at least $1/2$ and NO
error at most $n^{-16}\to0$ for $n\ge2$, and exponentially small failure is a special case. ∎

*Parallel route through [GK24].* Since $L\notin\mathrm{NISZK}\cup\mathrm{coNISZK}$, the failure-$1/t_R^{16}$ part of
(b) also follows from [GK24, Thm. 6] (equivalently [GK-E, Thm. 7.1]), if that theorem is read as holding at every fixed
universal machine, this one included. A reduction with failure at most $1/t_R^{16}$ on all inputs meets its hypothesis
directly. A reduction whose failure is only eventually $o(1/t_R^{16})$ (for instance $2^{-\mathrm{poly}(n)}$) can be
patched: map the inputs shorter than some length $n_0$ to a fixed YES or NO instance of $\mathrm{MKP}_U$ according to
membership in $L$ (decidable). This adds a constant $c'$ to the running time, and $o(1/t_R^{16})\le1/(t_R+c')^{16}$ for
large $n$, so for $n_0$ large the patched reduction meets the hypothesis. The proof above does not depend on this route.

**Scope of Corollary E.** "Constant failure probability" could mean a universal constant or a constant allowed to
depend on $U$; Corollary E refutes the universal-constant form only ($\forall\varepsilon\,\exists U$). Both parts of
Corollary E are proved here from Theorems A and D, without applying a theorem of [GK24] at the constructed machine.
At the fixed error $1/8$ the separation also follows from ABK's machine (Observation 5.2). Sentence 2 concerns
time-unbounded $K$ ("many-one reductions to K, as in Theorem 8"); time-bounded variants belong to other items of their
question list. We do **not** claim that Corollary E "answers open question 4", "refutes a constant-error version of
Theorem 6" without qualification, or that "the second sentence is false". The correct short form is: no
constant-error version of GK's Theorem 6 or Theorem 8 holds for every additively optimal plain machine and every
decidable language. The readings in Section 1.3 remain open, and the caveat there applies.

## 6. The barrier

**Proposition F (machine-choice barrier).** Let $\Phi$ be any statement of the form "for every additively optimal plain
machine $U$ and every decidable $L$ (or every $L$ with c.e. NO set): if $\mathrm{MKP}_U$ is hard for $L$ under a
randomized many-one reduction with YES success at least $1-\varepsilon_1$ and NO error at most $\varepsilon_2$, for
fixed constants $0\le\varepsilon_1<1$ and $\varepsilon_2>0$ that do not depend on $U$ (or with any fixed gap $g$ added
on the YES side), then $L\in\mathcal C$", where $\mathcal C\subseteq\mathrm{EXP}$. Then $\Phi$ is false, even when the
reduction is further required to be honest, linear-time and one-query, to have perfect completeness, and to use
threshold exactly $|X|/2$. Consequently, a proof that SAT reductions to exact $\mathrm{MKP}_U$, at a fixed machine $U$
and a machine-independent constant NO error (for example $1/3$), imply SZK (or NISZK, or coAM) membership must use a
property of SAT beyond decidability, or a property of $U$ beyond additive optimality, or must conclude something weaker
than membership in a uniform class inside EXP. This does not conflict with Corollary A.1, which obtains SZK from
decidability and additive optimality alone when the NO error is below a $U$-dependent constant, nor with Corollary C,
where one reduction must work at every machine.

*Proof.* Apply Theorem D with $\varepsilon=\min(\varepsilon_2,1/2)\in(0,1)$, the given gap, and a decidable $D$ with
$L_D\notin\mathrm{EXP}$. The resulting pair $(U,L_D)$ satisfies the hypothesis (YES success is $1\ge1-\varepsilon_1$,
NO error is at most $\varepsilon\le\varepsilon_2$) and fails the conclusion; its reduction $R$ has all the listed
extra properties and does not depend on $D$ or $\varepsilon$. A proof that uses only decidability of $L$ and additive
optimality of $U$ proves the statement for every such pair. ∎

This is a barrier for a proof family, not for question 4 itself: there is no oracle world involved, only a choice of
machine. It covers Theorems A and B, which is why they need either vanishing error or a machine-dependent constant,
and, as we read it, the generic-$L$ argument of [GK-E, Lemma 7.7] at constant error.

**Where the generic argument loses.** In Lemma 3.1 the uncontrolled strings are those with $q_s(x)\,2^s$ in the window
$[\alpha,2^d)$. Above $2^{d-s}$ they are among the first $2^{s-d}$ ranks and are compressible along the sequence $w_j$;
below $\alpha2^{-s}$ they hash to uniform. YES gives mass at least $\eta-2\alpha$ at the lower end of the window, NO
gives mass at most the error at the upper end. These two promises overlap, which is the wrong direction for a
heavy-samples protocol of the kind in [AHT-E, Thm. 36, Lemma 38]. A flat distribution on $2^s$ points gives exactly
$2^{-d}$ of its mass to the selected segment. Theorem B removes the window by charging heavy mass in full, at the cost
of the gap; Corollary C removes the decoder loss by quantifying over machines. Repeating $R$ and taking a majority needs
several MKP answers; a way to encode such a majority into one plain MKP instance with smaller error would close this
gap for a fixed machine, and Theorem D shows that no such encoding can work using only decidability of $L$ and
additive optimality of $U$.

## 7. Open problems

1. **SAT at constant error, fixed machine (question 4, sentence 1).** Open (needs a proof). By Proposition F a proof
   must use SAT structure. Candidates: downward self-reducibility or search-to-decision, running $R$ on correlated
   instances and comparing window masses; paddability, where $R(\mathrm{pad}(\varphi))$ over many paddings gives many
   independent samples of the window mass for the same answer. A useful test: is there a machine tuned to all paddings
   at once? If yes, it would give a stronger, SAT-shaped counterexample; if no, the reason is a candidate proof.
2. **Every machine simultaneously, sentence 2.** Open. Corollary C gives SZK; NISZK is open. A route to a negative
   answer would be a one-random-query sampling of the dtt reduction behind [ABK06, Thm. 16].
3. **A particular standard machine.** Open, and needs a definition of the machine first.
4. **Prefix-free $K$.** Open. The direct encoding of Theorem D seems blocked by the Kraft inequality: each YES length
   needs about $2^{S-c+1}/\varepsilon$ direct programs of length at most $S$, using Kraft mass about
   $2^{1-c}/\varepsilon$ per YES length, which diverges over infinitely many YES lengths (unreviewed sketch). If made
   rigorous for all constructions, this would separate the plain and prefix-free forms of question 4. (This
   separation is proved in the companion paper `mkp_constant_error_szk.md`, Theorem 1 and Corollary 5.2.)
5. **Growing gap.** Whether some fixed machine admits a constant-error reduction from some $L\notin\mathrm{NISZK}$ with
   gap $g(n)\to\infty$ is open. Corollary B.1 gives SZK there. Related: is the class of decidable $L$ with constant-error
   reductions at every machine with gap $\omega(1)$, which lies between the class of [GK24, Thm. 8] and SZK, closed
   under complement, and does it equal either end?
6. **One machine for all $\varepsilon$** in Theorem D. Open.
7. **NISZK in Theorem A.** Below a $U$-dependent constant error the conclusion SZK holds (Corollary A.1). Whether
   NISZK (or coNISZK) follows is open.
8. **Conjecture (nonuniform target).** *For every additively optimal plain $U$, if a decidable $L$ has a randomized
   many-one reduction to exact $\mathrm{MKP}_U$ with two-sided error $1/3$, then $L\in\mathrm{SZK/poly}$ (or
   $L\in(\mathrm{AM}\cap\mathrm{coAM})/\mathrm{poly}$).* Status: conjecture. Theorem D does not refute it: length
   languages are in P/1. For SAT it would give $\mathrm{NP}\subseteq\mathrm{coNP/poly}$ and a collapse of the
   polynomial hierarchy [Yap83, verify]. An unreviewed sketch: $A_s=\{x:C_U(x)\le s\}$ has fewer than $2^{s+1}$
   elements. If YES mass is concentrated on $d$-heavy strings, the hash test of Section 4.2 separates. If YES has
   constant light mass inside $A_s$, that mass is flat up to a factor $2^{d+k}$ on a set of size at most $2^{s+1}$, so
   the YES instances at $(n,s)$ fall into $2^{O(d)}$ overlap classes; advice would be one reference YES instance per
   class, and the test a statistical overlap with the reference. Gaps in the sketch: the constants when NO has up to
   $1/3$ of its mass inside $A_s$, mixing over $s$, and rare $s$. A falsification test is to extend Theorem D to a
   decidable $L\notin\mathrm{P/poly}$; the obvious attempt fails because $X$ must carry $w$, so simple NO inputs give
   compressible $X$, unless $R$ is an instance-hiding encoding with dense, flat NO outputs. For SAT, the advice consists
   of reference instances, and SAT can generate YES and NO instances of every length; hitting the right overlap class
   uniformly is the open step. (The SZK/poly form of this conjecture is proved in the companion paper
   `mkp_constant_error_szk.md`, Theorem 2, for promise problems with a c.e. NO set and any two-sided error below
   $1/2$.)
9. **Restricting the machine.** Find a property of machines, true of standard constructions and false for the machines
   of Example 5.1 and Theorem D, under which the gap in Theorem B can be driven to 0. Needs a candidate definition.
10. **A fixed-machine version of [AHT-E, Thm. 36].** For thresholds $|x|/2$ the program length names the query length
    up to one bit, so the interval decoder might replace AHT's construction of the machine and give the conclusion at
    one fixed plain machine with $o(1)$ error. Unreviewed idea.

## 8. Further observations (unreviewed)

Each item here was seen by at most one check, or by none, and has not been independently re-checked.

1. **One machine for every c.e. length language.** For fixed $g,\varepsilon$, use the single c.e. set
   $D^*=\{2^e(2n+1): n\ge1,\ n\in D_e\}$ over a fixed enumeration $(D_e)$ of c.e. sets; for fixed $e$ the reduction maps
   length $n$ to $2^e(2n+1)$ before the construction of Theorem D (the empty input handled separately). The order becomes
   $\forall g\,\forall\varepsilon\,\exists U\,\forall D\,\exists R(D,g)$.
2. **Sharp form of the gap threshold.** For the family $U_c$ with baseline simulation cost $c$, the least gap $g^*(U_c)$
   for which Theorem B's conclusion holds for every $(L,R)$ satisfies $c-4<g^*(U_c)\le c+|\mathrm{Dec}|+O(\log c)+26$.
   For generic $L$ the gap threshold is the baseline simulation cost of the machine, up to the decoder size.
3. **Theorem A for c.e. NO sets.** The same proof should work for promise problems with a c.e. NO set, dovetailing the
   search as in Section 4.1 and hardwiring the finitely many exceptional lengths on the promise.
4. **An explicit constant in Corollary A.1.** Giving the decoder self-delimiting codes for $R$ and the NO enumerator
   (combined length $r$) should give that a limsup NO error below $c(U,\eta)\,2^{-r}/\mathrm{poly}(r)$ suffices (the
   cleaner $c(U,\eta)2^{-r}$ only if $r$ includes the self-delimiting header). Example 5.1 is the tightness witness:
   the constant cannot be made independent of $U$.
5. **Time-bounded YES.** For the promise problem with YES $K^t(x)\le s$ and NO $K(x)>s$ [GK24, Def. 11, Lemma 12], on
   the same plain machine $K^t\le s$ implies $C_U\le s$, so Theorem A should apply and give $\mathrm{NP}\subseteq
   \mathrm{SZK}$ for SAT reductions with constant YES success and vanishing NO error. Versions with NO defined by $K^t$
   alone, or partial strings, do not follow.
6. **Prefix-free analogue of Theorem A.** For a prefix-free machine the decoder pays about
   $\log s+2\log\log s$ bits for the threshold, so NO error $o(1/(t_R\log^2t_R))$ should suffice, against
   $1/t_R^{7}$ and $1/t_R^{16}$ in [GK-E].
7. **A test bench for proof attempts.** For any c.e. set $T$, the machine $V$ with $V(00p)=U(p)$ and $V(1p)=U(p)$ if
   $U(p)\in T$ (diverging otherwise) is additively optimal and has $C_V=C_U+2-[x\in T]$ (a variant of [AFG13,
   Thm. 11]). So a fixed-machine exact theorem must hold for every "threshold layer" oracle
   $(C_U\le s-2)\vee(x\in T\wedge C_U=s-1)$. Any proof attempt for open problem 1 should state why it does not
   break on this family and on Theorem D.
8. **A support-size bound.** Any reduction whose support at length $n$ has size about $2^{S-g}$ and is computable from
   $|X|$ gives $C_V(X)\le S-g+O(1)$ at a standard machine $V$, so a construction like Theorem D needs $g<c-O(1)$.

## 9. Status of each result

| result | status |
|---|---|
| Lemmas 2.1, 2.2 | standard; proofs included; checked with the theorems that use them |
| Theorem A, Lemma 3.1, Corollary A.1 | proof complete; fresh check passed; adversarial check found no error in the mathematics; repairs (scope, constant form, calibration) applied |
| Corollary A.2(1) | follows from Theorem A and cited inclusions; checked with Theorem A |
| Corollary A.2(2) | non-uniform form asserted without proof in [HN24, §3.1] (ECCC version), not reproved here; relies on [Ost91], not read at source; the uniform form for this hypothesis is open here (neither [HN24] nor the [GK-E, §7] remark states it) |
| Theorem B, Claim 4.1, Corollaries B.1 and C | proof complete; fresh check passed (numbers verified in exact rational arithmetic); adversarial check found no error; repairs applied |
| Example 5.1 | verified in two adversarial checks; the $1^c$ family and the corrected Lemma 3.1 remark checked in the paper-level fresh check |
| Theorem D and the hard decidable $D$ | proof complete; fresh check passed (with 9,728 arithmetic checks of the length and counting inequalities for small parameters); adversarial check found no error; repairs (prior art, quantifiers) applied |
| Corollary E | (a) is Theorem D; (b) follows from Theorem A at the constructed machine (version 2; in version 1 it was taken from [GK24, Thm. 6]). The reading was stated by the fresh check, confirmed by the adversarial check of Theorem D, and checked against the source text of [GK24] and [GK-E] in a separate framing check |
| Observation 5.2 | checked against ABK's proof in the paper-level fresh check (one check) |
| Proposition F | short consequence of Theorem D; formulated in the adversarial checks of Theorems B and D; boundary case and quantifiers repaired after the paper-level checks |
| Margins remark in Section 4.2; space-hierarchy remark in Section 5.2 | unreviewed |
| Section 7 | open problems; item 8 is a conjecture with an unreviewed sketch (its SZK/poly form is proved in the companion paper `mkp_constant_error_szk.md`) |
| Section 8 | unreviewed |

**Changes in version 2.** Proposition F: $0\le\varepsilon_1<1$, proof with $\varepsilon=\min(\varepsilon_2,1/2)$,
constants made machine-independent, reduction restrictions noted. Corollary E(b): proved from Theorem A instead of
[GK24, Thm. 6]; the patching step of the parallel route corrected. Observation 5.2 (formerly Section 8, item 1) moved
into Section 5.3 after checking, and the novelty statement narrowed accordingly. Corollary A.2(2): relabelled, and the
uniform one-way-function clause withdrawn as open. Example 5.1: false remark on Lemma 3.1 corrected, NO instance
specified, $1^c$ family added. Smaller fixes in Lemma 2.1, Section 3.3, the calibration of Corollary C, and the
references.

## References

Theorem and section numbers were checked at source unless marked [verify].

- **[ABK06]** E. Allender, H. Buhrman, M. Koucký. What can be efficiently reduced to the K-random strings? Annals of
  Pure and Applied Logic 138 (2006). Theorems 1, 4, 6, 12, 13 (p. 14), 14, 16 (p. 17) read in the author copy
  (people.cs.rutgers.edu/~allender/papers/efficient.k.pdf); the journal text was not compared.
- **[AFG13]** E. Allender, L. Friedman, W. Gasarch. Limits on the computational power of random strings. ICALP 2011;
  Information and Computation 222 (2013). Theorems 8 and 11 (p. 17) and §5 (p. 18) read in the author copy
  (people.cs.rutgers.edu/~allender/papers/limitsk.pdf).
- **[AH91]** W. Aiello, J. Håstad. Statistical zero-knowledge languages can be recognized in two rounds. JCSS 42
  (1991). [verify: contents not read; as cited in GK24]
- **[AHT23]** E. Allender, S. Hirahara, H. Tirumala. Kolmogorov complexity characterizes statistical zero knowledge.
  ITCS 2023, LIPIcs 251, paper 3. Theorem 15 and Remark 17 checked.
- **[AHT-E]** The longer version of [AHT23]: author manuscript (people.cs.rutgers.edu/~allender/papers/aht.pdf), §2.2,
  §2.3, Theorems 14, 35, 36 with proof, Claim 37, Lemma 38, Remark 39 checked; and ECCC TR22-127, original version,
  p. 1 (quoted convention) checked; later ECCC revisions not read.
- **[BHZ87]** R. Boppana, J. Håstad, S. Zachos. Does co-NP have short interactive proofs? Information Processing
  Letters 25(2) (1987), 127–132. [verify: bibliographic data from the GK-E bibliography; contents not read]
- **[CDELM14]** M. Cai, R. Downey, R. Epstein, S. Lempp, J. Miller. Random strings and truth-table degrees of Turing
  complete c.e. sets. Logical Methods in Computer Science 10(3:15) (2014); arXiv:1408.5636. Theorems 2.6 and 4.1
  checked.
- **[For89]** L. Fortnow. The complexity of perfect zero-knowledge. In Advances in Computing Research 5 (1989),
  327–343. [verify: bibliographic data from the GK-E bibliography; contents not read]
- **[GK24]** H. Goldberg, V. Kabanets. Consequences of randomized reductions from SAT to time-bounded Kolmogorov
  complexity. APPROX/RANDOM 2024, LIPIcs vol. 317, paper 51. §1, §2.4, §4.4, Definition 11, Lemma 12, Theorems 5, 6,
  7, 8, §6 open question 4 (p. 51:16) checked.
- **[GK-E]** The full version of [GK24]: ECCC TR24-120 (15 July 2024). §2.1, Definitions 2.1, 2.7, 2.18, Lemma 2.20,
  Theorem 1.4 (= GK24 Thm. 5; restated as Thm. 6.1, with proof), Theorem 1.5 (= GK24 Thm. 8; restated as Thm. 7.4),
  Theorem 7.1 (= GK24 Thm. 6, stated with coNISZK) and Lemma 7.7 with proof, Definition 2.5, the remark after
  Theorem 7.2 (absent from the LIPIcs text), footnote 9 (p. 32), §9 open question 4 checked.
- **[HK14]** S. Hirahara, A. Kawamura. On characterizations of randomized computation using plain Kolmogorov
  complexity. MFCS 2014. [verify: abstract only]
- **[HN24]** S. Hirahara, M. Nanashima. One-way functions and zero knowledge. STOC 2024; ECCC TR24-063. §3.1 with
  footnote 5, Theorem 2.1, Definition 5.1, Theorem 5.11 with proof checked in the ECCC version; the STOC text was not
  compared.
- **[HW16]** S. Hirahara, O. Watanabe. Limits of minimum circuit size problem as oracle. CCC 2016, LIPIcs 50, paper
  18. Theorem 1.2 checked.
- **[Nan21]** M. Nanashima. On basing auxiliary-input cryptography on NP-hardness via nonadaptive black-box
  reductions. ITCS 2021, LIPIcs 185, 29:1–29:15. [verify: bibliographic data from the GK-E bibliography; contents not
  read; cited only through GK-E §7]
- **[Ost91]** R. Ostrovsky. One-way functions, hard on average problems, and statistical zero-knowledge proofs.
  Structure in Complexity Theory 1991, 133–138. [verify: title confirmed via the GK-E bibliography; contents not read;
  used only through HN24 and GK-E]
- **[OW93]** R. Ostrovsky, A. Wigderson. One-way functions are essential for non-trivial zero-knowledge. ISTCS 1993,
  3–17. [verify: title confirmed via the GK-E bibliography; contents not read]
- **[SS22]** M. Saks, R. Santhanam. On randomized reductions to the random strings. CCC 2022, LIPIcs 234, paper 29.
  Theorem 3 checked.
- **[SV03]** A. Sahai, S. Vadhan. A complete problem for statistical zero knowledge. Journal of the ACM 50 (2003).
  Theorem 3.1 (p. 208), Lemma 3.3 and the remark after it, §3.2, Corollary 4.4 checked.
- **[Yap83]** C. Yap. Some consequences of non-uniform conditions on uniform classes. Theoretical Computer Science 26
  (1983). [verify]
