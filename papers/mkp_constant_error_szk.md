# One randomized query to exact Kolmogorov complexity at constant error: SZK for prefix-free K, SZK/poly for plain K

Draft of 16 December 2026, version 2.

**Status.** Unrefereed preprint; proofs checked internally. No external peer review and no machine checking. Each of
the two main theorems had two independent in-house automated checks (a *fresh check* by a reader given only a written
account of the result, and an *adversarial check* that searched for errors); both found no mathematical error and
required wording and presentation repairs, which are applied. The revised proof text of each theorem was then checked
once more. The framing of Goldberg–Kabanets open question 4 (Section 1.3) had a separate check against the source.
Version 1 of the paper as a whole then had two more in-house automated checks, a cross-model check and a fresh check by
a reader given only the paper; both found no mathematical error, and version 2 applies the repairs they required
(Section 10 lists the changes). Corollary 2.3, added in version 2, has had one check only. None of these checks is
journal peer review. Statements marked *unreviewed* had no such check. Section 10 gives the status of each result.

An outside expert should read this before any result here is claimed. Priority: we found no earlier statement of
Theorems 1 or 2 in the searches described in Section 7.4; those searches were not exhaustive. Citations marked
[verify] were not confirmed at source.

**Scope.** These are precision and barrier results about how much failure probability a single-query randomized
many-one reduction to the exact problem MKP can tolerate. They are not, by themselves, a route to one-way functions or
to P ≠ NP. Section 9 records one conditional link to one-way functions, with its status.

**Companion paper.** This paper builds on [MKP-A] (*Plain-K MKP reductions at constant error: SZK bounds,
constructed machines, and Goldberg–Kabanets question 4*, in this directory, file `mkp_reductions_gk_q4.md`), whose
Theorem D supplies the plain-K counterexample used in Section 5. That paper lists prefix-free $K$ as open (its
Section 7, item 4) and states a nonuniform conjecture for plain $K$ (its Section 7, item 8). Theorem 1 below addresses
the first, and Theorem 2 proves the second (Section 7.1).

## Abstract

For an optimal (universal) machine $U$ let $\mathrm{MKP}_U=\{(x,1^s):C_U(x)\le s\}$ for plain complexity $C_U$, and
$\mathrm{MKP}^{\rm pf}_U=\{(x,1^s):K_U(x)\le s\}$ for prefix-free complexity $K_U$: the exact, time-unbounded minimum
Kolmogorov complexity problem in the two conventions. Goldberg and Kabanets (APPROX/RANDOM 2024) proved that if SAT
reduces to MKP by a randomized many-one reduction with failure probability $1/p(t_R)$ then
$\mathrm{NP}\subseteq\mathrm{coAM}$, and asked (open question 4) whether constant failure probability suffices. Their
$K$ is plain complexity; they note that their key estimate holds for both plain and prefix-free complexity. We show
that at constant error the two conventions behave differently for general decidable problems (for SAT this is open).

1. **Prefix-free $K$ (Theorem 1).** For every optimal prefix-free machine $U$, every promise problem with a computably
   enumerable NO set, and every pair of rational thresholds $0\le\beta<\alpha\le1$: if a polynomial-time randomized map
   makes one query $(X,1^S)$ with $\Pr[K_U(X)\le S]\ge\alpha$ on YES inputs and $\le\beta$ on NO inputs, then the
   problem is in SZK. No honesty, no additive gap and no bound $S\le|X|$ is assumed. For SAT this gives
   $\mathrm{NP}\subseteq\mathrm{SZK}\subseteq\mathrm{coAM}$, so the polynomial hierarchy collapses. This answers
   affirmatively the prefix-free version of the first sentence of Goldberg–Kabanets open question 4, for the coAM
   conclusion of their Theorem 5, at every optimal prefix-free machine. Unconditionally, no decidable language
   outside PSPACE has such a reduction to $\mathrm{MKP}^{\rm pf}_U$ at any optimal prefix-free $U$.
2. **Plain $K$ (Theorem 2, Corollary 2.3).** For every optimal plain machine $U$ (Goldberg–Kabanets' setting) the same
   hypothesis with $C_U$ in place of $K_U$ gives membership in SZK/poly. Theorem 2 proves this for symmetric
   thresholds $\alpha=1/2+\eta$, $\beta=1/2-\eta$ with any constant $0<\eta<1/2$; Corollary 2.3 reduces any
   $\alpha>\beta$ to that case by mixing in a fixed instance (proof checked once).
   For SAT this gives $\mathrm{NP}\subseteq\mathrm{SZK/poly}\subseteq\mathrm{coNP/poly}$, so the polynomial hierarchy
   collapses to its third level. This partially answers the first sentence of their open question 4: a collapse of the
   polynomial hierarchy survives at constant failure probability, in a nonuniform and weaker form than their
   Theorem 5.
3. **Separation.** For plain $K$ the advice cannot be removed in general: by [MKP-A, Theorem D], for every constant
   error $\varepsilon\in(0,1)$ there is an optimal plain machine $U_\varepsilon$ (depending on $\varepsilon$) at
   which a decidable language outside EXP has a one-query reduction to $\mathrm{MKP}_{U_\varepsilon}$ with perfect
   completeness and NO error at most $\varepsilon$. For prefix-free $K$ this is impossible at every optimal machine
   (Theorem 1). We show directly why the plain construction fails for prefix-free machines: Kraft's inequality forces
   its acceptance probabilities to tend to 0.

Whether $\mathrm{NP}\subseteq\mathrm{coAM}$ follows for plain $K$ at constant failure probability, and whether the
prefix-free class equals coNISZK on decidable problems, remain open.

## 1. Introduction

### 1.1 The question

For a fixed universal machine $U$, the *minimum Kolmogorov complexity problem* asks, given $x$ and a threshold $s$ in
unary, whether some program of length at most $s$ makes $U$ print $x$ [GK-E, §1.1, Def. 2.7]. Goldberg and Kabanets
[GK24] study what follows if MKP is hard under *randomized many-one reductions*. Their Theorem 5 [GK24, p. 51:5; GK-E,
Thm. 1.4] reads:

> "▶ Theorem 5 (Collapsing the Polynomial Hierarchy). There is a polynomial p such that, for any t_R : N → N, we have
> the following. If MKP is hard for SAT under a randomized polynomial time many-one reduction running in time t_R(n)
> and with failure probability at most 1/p(t_R(n)), then NP ⊆ coAM. If, in addition, no one-way functions exist, then
> NP ⊆ BPP."

Their open question 4 [GK24, §6, item 4, p. 51:16; GK-E, §9, item 4, with Theorems 1.4 and 1.5 in place of 5 and 8]:

> "4. Can we improve Theorem 5 to hold for randomized many-one reductions with constant failure probability? In
> particular, can we improve the "robustness" of many-one reductions to K, as in Theorem 8, to hold for constant
> failure probability and exponentially small failure probability?"

**The reduction class.** GK give no formal definition of "randomized many-one reduction with failure probability
$\gamma$"; their proofs fix the meaning. One query $(x,1^s)$ is sampled; on $\varphi\in L$ the failure is
$\Pr[K(x)>s]\le\gamma$ [GK-E, p. 33, proof of Lemma 7.7], on $\varphi\notin L$ it is $\Pr[K(x)\le s]\le\gamma$
[GK-E, p. 29]. The threshold may depend on the coins [GK-E, footnote 8], and no honesty is required. This is
hypothesis (1) of Theorem 1 (and of Corollary 2.3 for plain machines) with $\alpha=1-\gamma$ and $\beta=\gamma$, and,
for $\gamma<1/2$, hypothesis (7) of Theorem 2 with $\eta=1/2-\gamma$.

**The measure.** [GK-E, §2.1]: "Fix a universal Turing Machine U." [GK-E, Def. 2.1] has no prefix-freeness condition,
so GK's $K$ is plain complexity. [GK-E, footnote 9]: "We have chosen the statement of Eq. (8) to ensure that it holds
both for prefix-free and plain Kolmogorov complexity, regardless of the choice of universal TM." Allender, Hirahara and
Tirumala, on whose work GK §7 builds, write $K$ but define plain complexity, noting [AHT23, footnote 4] that the letter
$K$ is traditionally used for prefix-free complexity and that the two measures "differ by at most a logarithmic term,
and our theorems hold for either measure". Both sources treat the two
conventions as interchangeable, because their theorems tolerate logarithmic error. At constant error and an exact
threshold they are not interchangeable; that is the subject of this paper.

### 1.2 The contrast

Write $\mathcal C_{\rm pl}(U)$ and $\mathcal C_{\rm pf}(U)$ for the decidable promise problems (Section 2) that have a
one-query constant-error reduction in the sense of (1) to exact $\mathrm{MKP}_U$, for plain and prefix-free $U$
respectively.

| | plain $K$, fixed optimal $U$ | prefix-free $K$, fixed optimal $U$ |
|---|---|---|
| SAT at constant failure $\Rightarrow$ | $\mathrm{NP}\subseteq\mathrm{SZK/poly}\subseteq\mathrm{coNP/poly}$ (Theorem 2); uniform $\mathrm{NP}\subseteq\mathrm{coAM}$ **open** | $\mathrm{NP}\subseteq\mathrm{SZK}$ (Theorem 1) |
| a decidable problem with such a reduction lies in | SZK/poly at every $U$ (Theorem 2 for thresholds $1/2\pm\eta$; Corollary 2.3, checked once, for any $\alpha>\beta$); not SZK in general: at some $U$ a decidable $L\notin\mathrm{EXP}$ ([MKP-A, Thm. D]) | SZK at every $U$ (Theorem 1); never outside PSPACE |
| lower bracket | decidable NISZK, at GK's machine [GK24, Thm. 8] (coNISZK in [GK-E]; Section 5.3) | decidable coNISZK (Section 5.3) |
| equality with (co)NISZK | false at some $U$ ([MKP-A, Cor. E]); standard-machine and every-machine readings open | **open** |

The difference comes from one step. Both proofs bound the mass of compressible outputs on NO inputs by coding the
heavy outputs of a first violating input. In the prefix-free case the strings of complexity at most $s$ satisfy
$\sum_s2^{-s}|\{x:K_U(x)\le s\}|\le2$. This Kraft-weighted count is small above a constant cutoff, so above the cutoff
the compressible set is small at a common padded scale, while below it a fixed table handles membership (Sections
3.2–3.3). In the plain case $2^{-s}|\{x:C_U(x)\le s\}|$ is bounded below by a positive constant at every $s$, and the
proof must pay for it with advice (Section 4). Remark 5.4 records that the heavy-pair step itself holds for plain
machines (it is (8) of Section 4.1), so the summable tail is the only step of Theorem 1's proof that fails for plain
machines.

### 1.3 What the results answer

**Theorem 1 and the first sentence.** For prefix-free Kolmogorov complexity and every optimal prefix-free machine
$U$: if SAT has a polynomial-time one-query randomized many-one reduction to $\mathrm{MKP}^{\rm pf}_U$ with any
constant failure
probability below $1/2$ (more generally any constant gap between YES and NO acceptance), then
$\mathrm{NP}\subseteq\mathrm{SZK}$, hence $\mathrm{NP}\subseteq\mathrm{coAM}$ and the polynomial hierarchy collapses.
This answers affirmatively the prefix-free version of the first sentence of open question 4 of Goldberg–Kabanets, for
the coAM conclusion of their Theorem 5. Goldberg and Kabanets define $K$ by a fixed universal machine without a
prefix-freeness condition, so the question as they pose it (plain $K$) stays open; they note [GK-E, footnote 9] that
their key estimate holds for both conventions. Since GK state no prefix-free form of their Theorem 5, Corollary 1.1 is
the prefix-free analogue of the coAM clause of Theorem 5 at constant failure, not an improvement of Theorem 5 itself.
Whether the authors would count the prefix-free version as their question is for them to say.

Theorem 1 holds at every optimal prefix-free $U$, so it covers the three readings of "the" universal machine: one
fixed but arbitrary machine, a particular standard machine, and every machine at once (the last two only strengthen
the hypothesis). It is broader than GK's setting in two ways: a c.e. NO set instead of a decidable language, and any
$\alpha>\beta$ instead of failure $\gamma<1/2$ on both sides. Like [GK-E, Def. 2.7] it has no bound $s\le n$; only the
informal introduction of [GK24] has one.

**Theorem 2 and the first sentence.** For plain Kolmogorov complexity (the setting of Goldberg–Kabanets) and every
optimal plain machine $U$: if SAT has a polynomial-time one-query randomized many-one reduction to $\mathrm{MKP}_U$ with
any constant failure probability below $1/2$ (more generally any constant gap between YES and NO acceptance, by
Corollary 2.3), then $\mathrm{NP}\subseteq\mathrm{SZK/poly}\subseteq\mathrm{coNP/poly}$
and the polynomial hierarchy collapses to its third level. This partially answers the first sentence of their open
question 4: a collapse of the polynomial hierarchy survives at constant failure probability, in a nonuniform and
weaker form than Theorem 5. Whether $\mathrm{NP}\subseteq\mathrm{coAM}$, and $\mathrm{NP}\subseteq\mathrm{BPP}$ if
one-way functions do not exist, follow at constant failure probability remains open.

**The second sentence.** For the robustness part of the question we obtain only the SZK upper bound: in the prefix-free
setting no decidable language outside SZK (in particular none outside PSPACE) has such a reduction, in contrast with
plain $K$ at a suitable machine [MKP-A, Thm. D]. Whether the prefix-free class equals decidable coNISZK, which would be
the prefix-free form of GK's Theorem 8 at constant error, is open (Section 8).

### 1.4 What is new and what is not

Theorems 1 and 2, Corollaries 1.1, 1.2, 2.1, 2.3 and 5.2 are labelled **new statement, known technique**: we found
no published statement of them (Section 7.4), and their methods come from the literature. The one possible exception
is the compiler of Theorem 2, discussed below.

- The search for a first input that violates the claimed bound, and the coding of its heavy outputs into a short
  program: [GK-E, §6 and proof of Lemma 7.7], [SS22, Thm. 39 and its proof], [ABK06, Thm. 8 and its proof], and the
  interval decoder of [MKP-A, §§3–4].
- Kraft–Chaitin coding into a prefix-free machine, as used in this area by Allender–Friedman–Gasarch [AFG13, Prop. 5,
  verify].
- Universal hashing into Goldreich–Vadhan's Entropy Difference problem [GV99] and its use for a single query in
  [SS22, Thm. 39].
- For Theorem 2, finite minimax over labelled samples with Hoeffding sparsification (von Neumann; small-support
  strategies as in Lipton–Young and Althöfer [LY94, Alt94, verify]), the standard tool for nonuniform conclusions.

Inside this toolkit, the step specific to Theorem 1 is a first violation searched *over all NO inputs under a
constant header*, with *one joint Kraft code* for (threshold, string) pairs, combined with the *summable prefix-free
tail* for the YES-side prediction. The step specific to Theorem 2 is an *analytic compiler* (Sections 4.4–4.6): capped
weights $B(1-e^{-p/B})$ with excess mass charged to acceptance, Poissonization through probability generating
functions, Frullani integrals, a reciprocal product with partial fractions, and mixed second differences of entropies
of hashed mixtures. It turns a nonlinear test learned at constant error into one Entropy Difference instance with
polynomial coefficients. Each component is standard; we did not find their composition in the literature, so the
composition may be a new method, but we do not claim it as one. The specific prior-art risk is that the mixed second
differences of entropies of hashed mixtures in Section 4.4 are Jensen–Shannon-type quantities, and
Berman–Degwekar–Rothblum–Vasudevan [BDRV19] (polarization for triangular discrimination and Jensen–Shannon divergence,
the latter being the entropy of a mixture minus the average entropy) was checked only at the abstract. Until that
paper is read at source, the label for Theorem 2 stays *known technique*; the risk concerns the method, not the
statements.

Goldberg–Kabanets say their proof is "crucially relying on the fact that … R … ha[s] the error probability
inverse-polynomially small" [GK24, §4.4], and Allender–Hirahara–Tirumala explain why inverse-polynomial error already
breaks their entropy argument [AHT23, Remark 17], which concerns the NISZK argument (an entropy threshold with no
conditioning). In Theorem 1 the global first violation and the summable tail remove this dependence for an SZK
conclusion; there is no compiler there. In Theorem 2 the learned test, implemented by the compiler, removes it for an
SZK/poly conclusion. Neither removes it for the (co)NISZK conclusions of [GK24, Thm. 8] and [AHT23, Thm. 15].

**Links to the companion paper.** Theorem 2 proves the conjecture stated in [MKP-A, §7, item 8] ("For every additively
optimal plain $U$, if a decidable $L$ has a randomized many-one reduction to exact $\mathrm{MKP}_U$ with two-sided
error $1/3$, then $L\in\mathrm{SZK/poly}$ (or …)"; take $\eta=1/6$), in a stronger form: a c.e. NO set, any symmetric
margin, and by Corollary 2.3 any constant gap. Theorem 1 with Corollary 5.2 settles the plain/prefix-free separation
that [MKP-A, §7, item 4] (prefix-free $K$) asks about, in the direction its Kraft sketch predicted. Theorem 1 also
supersedes the unreviewed prefix-free analogue of Theorem A in [MKP-A, §8, item 6] (NO error $o(1/(t_R\log^2t_R))$):
YES success at least a constant and NO error $o(1)$ satisfy (1) for large $n$.

## 2. Preliminaries

**Machines.** A *plain machine* is a partial computable function $M:\{0,1\}^*\to\{0,1\}^*$, with complexity
$C_M(x)=\min\{|p|:M(p)=x\}$. A *prefix-free machine* is a plain machine whose domain is prefix-free (across all program
lengths, with no auxiliary input); we write $K_M$ for its complexity. A plain (prefix-free) machine $U$ is *optimal* if
for every plain (prefix-free) machine $M$ there is a constant $c_M$ with $C_U\le C_M+c_M$ ($K_U\le K_M+c_M$). Machines
that are universal in the simulation sense are optimal, so statements for every optimal $U$ cover them; we say
"optimal" throughout. Write
$$\mathrm{MKP}_U=\{(x,1^s):C_U(x)\le s\},\qquad \mathrm{MKP}^{\rm pf}_U=\{(x,1^s):K_U(x)\le s\},$$
with $s\ge0$ and no restriction $s\le|x|$. This is [GK-E, Def. 2.7]; the form of the RANDOM introduction with $s\le n$
is a special case. For plain $U$, counting programs gives $|\{x:C_U(x)\le s\}|<2^{s+1}$.

**Reductions.** A *randomized map* $R$ is a uniform worst-case polynomial-time algorithm that on input $w$ outputs one
pair $(X,1^S)$. Both $X$ and $S$ may depend on the coins; output lengths are arbitrary within the running time; no
honesty is assumed. Since $R$ runs in worst-case polynomial time, each law $P_w(s,x)=\Pr[R(w)=(x,1^s)]$ is a finite
dyadic distribution computable by exhaustion of the coins. Notation: $S$ is the random threshold, $s$ a value of it.

**Promise problems.** $L=(Y,N)$ with disjoint $Y,N$. "Decidable promise problem" is meant in AHT's sense [AHT23, §2]:
"We say that a promise problem A = (Y,N) is decidable if Y and N are decidable sets." In particular $N$ is computably
enumerable.

**Entropy Difference.** $\mathrm H$ is Shannon entropy in bits. An instance of ED is a pair of sampling circuits
$(C_1,C_2)$. [GV99, Def. 1.1]: "ED_yes = {(X,Y) : H(X) > H(Y) + 1}, ED_no = {(X,Y) : H(Y) > H(X) + 1}". The
inequalities are strict. [GV99, Thm. 1.3]: "ED has a public-coin Honest-Verifier Statistical Zero-Knowledge proof
system", and ED is complete for SZK under Karp reductions [GV99]. [GSV98, Thm. 2]: "Every language having an
Honest-Verifier Statistical Zero-Knowledge proof system, also has a general (public-coin) Statistical Zero-Knowledge
proof", and [GSV98, §1]: "All our results extend also to promise problems." ED is closed under complement by swapping
the two circuits. We use $\mathrm{SZK}\subseteq\mathrm{AM}\cap\mathrm{coAM}\subseteq\mathrm{PSPACE}$ [For89, AH91,
verify; also stated in GV99, p. 3].

**SZK/poly.** A promise problem $L=(Y,N)$ is in SZK/poly if there are a deterministic polynomial-time map $F$ and
advice strings $a_n$ of polynomial length, depending only on $n$, such that for every $w$ of length $n$,
$w\in Y\Rightarrow F(w,a_n)\in\mathrm{ED}_{\rm yes}$ and $w\in N\Rightarrow F(w,a_n)\in\mathrm{ED}_{\rm no}$.
Correctness is required only for the correct advice.

**Hashing.** A uniform GF(2)-linear map from a fixed-width encoding to $k$ bits (no offset) sends two distinct points
to the same value with probability exactly $2^{-k}$, including when one of them is the zero encoding. The family is
*universal*; it is not pairwise independent (0 maps to 0), and only universality is used.

**Orientation of GK's NISZK theorems.** [GK24, Thms. 6, 8] say NISZK; [GK-E, Thms. 7.1, 7.4] say coNISZK. Nothing
below infers either orientation from the SZK conclusions, which are closed under complement.

## 3. Prefix-free $K$: Theorem 1

**Theorem 1.** Fix any optimal prefix-free machine $U$, any promise problem $L=(Y,N)$ with a computably enumerable NO
set, any uniform worst-case polynomial-time randomized map $R(w)=(X,1^S)$, and any rationals $0\le\beta<\alpha\le1$.
Suppose that for all promised $w$ of length at least $n_0$,
$$w\in Y\implies\Pr[K_U(X)\le S]\ge\alpha,\qquad w\in N\implies\Pr[K_U(X)\le S]\le\beta.\tag{1}$$
Then $L\in\mathrm{SZK}$, by one polynomial-time Karp reduction to Entropy Difference with no advice.

This is one positive many-one query. Both $X$ and $S$ may vary with the coins, without honesty or additive slack. The
hypothesis covers RP-type reductions with small constant success, such as YES $\ge1/10$ and NO $=0$; one query cannot
be amplified, so such reductions are natural.

**Order of choices.** $U$, $L$ with a NO enumerator, $R$, $\alpha,\beta$ and $n_0$; then the decoder Dec of Section
3.1 and its compiler constant $c$; then $j$, $t$, the cutoff $B$ and a single finite table; then all input lengths and
all instances. The reduction to ED may depend on all fixed data. The table is hardwired once. Its existence has no
effectiveness claim as a function of $U$. No sequence of advice strings is used.

**General thresholds.** The proof below is written for general $\alpha>\beta$, with $\delta=\alpha-\beta$.
Alternatively one can reduce to the symmetric case by mixing the query with a fixed instance: with a dyadic
probability $p$ output a fixed YES instance (a fixed string at a large fixed threshold), or a fixed NO instance
$(x,1^0)$. The latter is NO at every optimal prefix-free $U$: if the empty program is in the domain, prefix-freeness
forces the domain to be $\{\varepsilon\}$, which is not optimal. The $p$ with $p+(1-p)\beta<1/2<p+(1-p)\alpha$ (or the
mirror condition $(1-p)\beta<1/2<(1-p)\alpha$ for the NO instance) form an open interval, so a dyadic $p$ puts the
bounds strictly on both sides of $1/2$, still with one query. The interval for the YES instance meets $[0,1)$ exactly
when $\beta<1/2$, the one for the NO instance exactly when $\alpha>1/2$; one of the two always holds since
$\alpha>\beta$.

### 3.1 Joint heavy pairs

Write $\delta=\alpha-\beta$, and let $P_w(s,x)$ denote the exact probability of the pair $(x,1^s)$ under $R$.

**Claim 3.1.** For every integer $j\ge c+1$ ($c$ fixed below), on every NO input of length at least $n_0$,
$$\Pr\big[K_U(X)\le S\ \text{or}\ P_w(S,X)\ge2^{2j-S}\big]\le\beta.\tag{2}$$

(2) keeps the constant $\beta$ of (1). Since $\beta$ is rational, the strict test "lower approximation $>\beta$" is
semi-decidable.

*Proof.* Define a single prefix-free machine Dec. The header $1^j0$ selects $j$. Dec dovetails over the enumeration of
NO inputs of length at least $n_0$, exhausts the finitely many random tapes of $R$ on each, and simulates $U$ on
candidate programs, keeping a lower approximation to the union probability in (2). It selects the first witness to a
strict violation of (2) under a fixed schedule that does not depend on the payload. This search is computable and
partial. The test counts a pair only once even if both events hold.

For this one witness the finite list of pairs with $P_w(s,x)\ge2^{2j-s}$ is computable. Every such pair has $s\ge2j$
and
$$\sum_{\text{heavy }(s,x)}2^{-(s-2j)}\le\sum_{\text{heavy }(s,x)}P_w(s,x)\le1.$$
Use codeword lengths $s-2j$ within this header. In order of increasing length, breaking ties lexicographically,
allocate the first free aligned dyadic interval of the requested size in $[0,1)$. Previous intervals occupy a whole
number of such slots and the sum bound guarantees a free one. Dec on a codeword prints its $x$ and diverges on other
payloads and when the search fails. If some heavy pair has $s=2j$, it is the only heavy pair, its codeword is empty,
and Dec on the bare header prints its $x$; otherwise Dec diverges on the bare header. Distinct headers are prefix-free
and the payloads within each header are prefix-free. A string occurring in several heavy pairs gets several codewords,
which is harmless.

Optimality of $U$ supplies one additive compiler constant $c$ for Dec, independent of $j$. For $j\ge c+1$, on a found
witness all heavy pairs would satisfy $K_U(x)\le j+1+(s-2j)+c\le s$. Then the union at that witness equals the event
$K_U(X)\le S$, whose probability is at most $\beta$ by (1), contradicting the search. This proves (2) for every
$j\ge c+1$; fix $j=c+1$. The construction needs only the first witness per header. It never codes all heavy pairs from
all NO inputs under a single header. ∎

### 3.2 A summable tail and a common scale

Let $A_s=\{x:K_U(x)\le s\}$. Taking one shortest program per $x$ and summing nonnegative terms gives
$$\sum_{s\ge0}2^{-s}|A_s|=2\sum_x2^{-K_U(x)}\le2.\tag{3}$$
This is where the hypothesis on the domain of $U$ matters.

Choose an integer $t$ with $\delta t\ge16$. Fix a cutoff $B$ large enough that
$$\sum_{s>B}2^{-s}|A_s|\le(\delta/4)\,2^{-2j-t}.\tag{4}$$
Neither $B$ nor a convergence modulus has to be computed on input $w$. Fix a polynomial $M=M(n)\ge2j+t+1$ bounding all
$S$ at length $n$, and put $m=M-2j-t$. Append $M-S$ independent uniform bits to the output pair. Use an injective
fixed-width encoding of the resulting triple $z=(s,x,u)$, including length fields and zero padding. Its probability is
$p(z)=P_w(s,x)2^{s-M}$. For $s>B$ the triples with $x\in A_s$ form a set $T$ of size
$\sum_{B<s\le M}|A_s|2^{M-s}\le(\delta/4)2^m$ by (4). Every triple from a nonheavy pair in (2) has
$p(z)<2^{-(m+t)}$.

### 3.3 One conditional entropy comparison

Construct a sampler of $(V,W)$ with $W$ always $t$ bits, all fields padded to polynomial size.

- If $s\le B$, test membership in $A_s$ by a fixed finite table (there are only finitely many programs of length at
  most $B$). Let $\tau$ be the truth bit and $V=(0,\tau)$. For $\tau=1$ let $W$ be all zeros; for $\tau=0$ let $W$ be
  uniform and independent.
- If $s>B$, sample a uniform GF(2)-linear map $\Gamma$ from the encoding to $m+t$ bits (no offset). Split
  $\Gamma z=(Fz,Gz)$ after the first $m$ bits. Let $V=(1,\Gamma,Fz)$ and $W=Gz$. $V$ contains no separate threshold or
  length tag.

Write $h_w=\mathrm H(W\mid V)$. The bounds refer to the actual sampler; extra conditioning is used only in the
analysis.

**YES.** Let $E$ indicate $K_U(X)\le S$. Then $h_w\le1+\mathrm H(W\mid V,E)$. The event $E=0$ has probability at most
$1-\alpha$ and costs at most $t$ bits, and $E=1$ on the small branch costs zero. On $E=1$ in the large branch, given
$\Gamma$ and $Fz$ one can predict $Gz$ whenever $z$ is the unique element of $T$ with that first hash. This predictor
may be computationally unbounded. For every fixed $z\in T$, a union bound over the other elements gives collision
probability at most $|T|2^{-m}\le\delta/4$, since $\Gamma$ is independent of $z$. Conditioning on prediction error
costs at most one bit plus $(\delta/4)t$ for the possible wrong answers. Thus
$$h_w\le2+(1-\alpha)t+(\delta/4)t.\tag{5}$$

**NO.** By (2) the combined mass of the small branch with $\tau=0$ and the large branch with a nonheavy pair is at
least $1-\beta$. Let $u$ be the mass of the latter event. Condition on these categories and their complement for a
lower bound on $h_w$ (a negative per-category bound is still a valid lower bound). The small false category gives $t$
bits. If $u>0$, the normalized large nonheavy law $q$ on triples has $\max_zq(z)\le2^{-(m+t)}/u$. The map $\Gamma$
stays independent. Writing $q_\Gamma$ for the image of $q$,
$$\mathbb E_\Gamma\sum_yq_\Gamma(y)^2=2^{-(m+t)}+(1-2^{-(m+t)})\sum_zq(z)^2\le2^{-(m+t)}(1+1/u).$$
The equality follows by separating equal pairs from distinct pairs. Shannon entropy dominates negative log collision
probability by Jensen, and a second Jensen inequality averages over $\Gamma$. Hence
$\mathrm H(Fz,Gz\mid\Gamma)\ge m+t-\log_2(1+1/u)$ in this category. Subtracting at most $m$ bits for $Fz$ gives at
least $t-\log_2(1+1/u)$ for $W$ given $V$. The weighted penalty is $u\log_2(1+1/u)\le1$ by concavity of $\log$ applied
with weights $u$ and $1-u$ to $1+1/u$ and $1$. At $u=0$ the penalty is zero. Consequently
$$h_w\ge(1-\beta)t-1.\tag{6}$$

**Comparison length.** Put $r=\lceil(1-\beta)t\rceil-3$, an integer with $r\ge13$ (since $(1-\beta)t\ge\delta t\ge16$).
Then (6) gives $h_w>r+1$ on NO, because $\lceil x\rceil<x+1$. On YES, (5) with $\delta t\ge16$ gives
$h_w\le(1-\beta)t-\tfrac34\delta t+2<r-1$ (already $\delta t>8$ suffices).

Compare the sampler $(V,\mathrm{Unif}_r)$, where the $r$ extra bits are uniform and independent, to $(V,W)$, with the
same marginal law of $V$ in both. (The two circuits have different output lengths, $r$ against $t$ extra bits; ED
allows this, and zero-padding both to a common length leaves every Shannon entropy unchanged.) The first entropy minus
the second is $r-h_w$. So the pair is on the correct side of
Entropy Difference with gap strictly greater than one: in $\mathrm{ED}_{\rm yes}$ on YES inputs and in
$\mathrm{ED}_{\rm no}$ on NO inputs. The circuits are constructed uniformly in polynomial time from the fixed data. They
never use $K_U$ beyond the table for $A_B$, never use the NO enumerator, and never compute $P_w$, heaviness, category
membership or the predictor for $T$. For the finitely many promised inputs shorter than $n_0$ use a hardwired table of
answers and trivial pairs with entropy difference $+2$ or $-2$. With [GV99, Thm. 1.3] and [GSV98, Thm. 2], $L\in
\mathrm{SZK}$. ∎

The test is a conditional-entropy comparison. It gives SZK rather than NISZK because there is no known baseline for
the $m$ bits of $Fz$, and the heavy part of a NO input may have arbitrarily low entropy, so an unconditional
threshold on entropy fails. Whether a different test gives NISZK is open (Section 8).

### 3.4 Corollaries

**Corollary 1.1 (SAT, prefix-free).** If SAT satisfies (1) at some optimal prefix-free $U$, for some rationals
$\alpha>\beta$, then $\mathrm{NP}\subseteq\mathrm{SZK}$, hence $\mathrm{NP}\subseteq\mathrm{coAM}$ and
$\mathrm{PH}=\Sigma_2^p$.

*Proof.* SAT has a decidable complement, so its NO set is c.e.; Theorem 1 gives $\mathrm{SAT}\in\mathrm{SZK}$, and SZK
is closed under Karp reductions (ED is Karp-complete [GV99]), so $\mathrm{NP}\subseteq\mathrm{SZK}$.
$\mathrm{SZK}\subseteq\mathrm{AM}\cap\mathrm{coAM}$ [For89, AH91, verify]. $\mathrm{NP}\subseteq\mathrm{coAM}$ gives
$\mathrm{PH}=\Sigma_2^p$ [BHZ87, verify; as cited by GK]. ∎

**Corollary 1.2 (no decidable language outside PSPACE).** For every optimal prefix-free $U$ and every decidable
$L\notin\mathrm{PSPACE}$ (for example an EXPSPACE-complete language), no polynomial-time randomized one-query map
satisfies (1) for any rationals $\alpha>\beta$ and any $n_0$. Real thresholds $\alpha>\beta$ reduce to this by taking
rationals between them.

*Proof.* A decidable language has a c.e. complement, so Theorem 1 gives $L\in\mathrm{SZK}\subseteq\mathrm{AM}\cap
\mathrm{coAM}\subseteq\mathrm{PSPACE}$. ∎

The single query matters at some machines: at the prefix-free machine of [AFG13, Thm. 11] every computable set
reduces with polynomially many queries (Section 6). Whether one query is essential at every $U$ is not settled here.

## 4. Plain $K$: Theorem 2

**Theorem 2.** Fix any optimal plain machine $U$, writing $C_U$ for plain complexity (GK's $K$). Take any promise
problem $L=(Y,N)$ with computably enumerable NO set $N$, any uniform worst-case polynomial-time randomized map
$R(w)=(X,1^S)$ making one positive query, and any rational constant $0<\eta<1/2$. Suppose, for all sufficiently long
promised inputs,
$$w\in Y:\ \Pr[C_U(X)\le S]\ge1/2+\eta,\qquad w\in N:\ \Pr[C_U(X)\le S]\le1/2-\eta.\tag{7}$$
Then $L\in\mathrm{SZK/poly}$, via a deterministic polynomial-time many-one reduction with polynomial advice to ED.
Here $S\ge0$ and both $S$ and the output length may depend on the coins. There is no honesty condition. Corollary 2.3
(Section 4.7) extends this to any rational thresholds $\alpha>\beta$ in place of $1/2\pm\eta$.

**Scope of the hypothesis.** Fix $U$, $L$ with its enumerator, $R$ and the error margin before choosing any proof
constants. Every fixed nonnegative additive gap $g$ is covered, including zero: requiring $C_U(X)\le S-g$ on YES
success and $C_U(X)>S$ on NO success implies (7). The same applies to a gap above $S$ on the NO side. Convention: the
gap hypotheses are stated as probabilities of these events, which is the worst-case-oracle reading (any answer allowed
outside the promise); under it either gap form implies (7). For each $n$ there exists one advice string working for
**all** promised $w$ of length $n$. No advice goes into $R$. Proof constants and polynomial bounds may depend on the
fixed data and the finite starting length $n_0$. We hardwire $n_0$ and answer shorter inputs by a finite table. The
parameter order is collected in Section 4.6.

The idea is to learn a test from examples without ever sampling conditionally on the event $C_U(X)\le S$. Section 4.1
discards excess probability on very frequent outputs by charging it to acceptance. Section 4.2 learns the remaining
test. Sections 4.3–4.5 implement its score by a single ED instance. All existence arguments for advice precede the
choice of the test input. Notation in this section is local to it: $\beta$, $m$, $A$, $B$, $M$ do not have their
Section 3 meanings.

### 4.1 One search and a common probability scale

Put $\epsilon=\eta/32$ and $\beta=1/2-\eta$. Write $P_w(s,x)=\Pr[R(w)=(x,1^s)]$. There is a constant $d$ such that on
every NO input of length at least $n_0$
$$\Pr\big[C_U(X)\le S\ \text{or}\ P_w(S,X)\ge2^{d-S}\big]\le\beta.\tag{8}$$
We use only the weaker bound $\beta+\epsilon$ below; the $\epsilon$ slack is not needed in (8) itself. The union
matters: bounding the two events separately loses too much.

*Proof of (8).* Given $d$, search by deterministic dovetailing for the first NO input of length at least $n_0$
violating (8). Enumerate $N$ (inputs of length below $n_0$ are skipped), compute each finite law by exhaustion, and
enumerate halting $U$-programs to accumulate a lower bound on the union mass, counting overlaps once. A strict
violation is semidecidable. A single plain decoder (depending on $U$, $R$, the enumerator of $N$ and $n_0$, all fixed
before $d$) takes a self-delimiting $d$ and an arbitrary remaining string of length $l$. It sets $s=l+d$, runs the
same search independently of $l$, and outputs the string of the indicated zero-based rank among the lexicographically
ordered $x$ with $P_w(s,x)\ge2^{d-s}$ for that first witness. There are at most $2^{s-d}$ such strings, and none for
$s<d$. (At $s=d$ the remaining string is empty, its zero-based rank is $0$, and there is at most one such $x$, since
$P_w(d,x)\ge1$.) The decoder is partial computable even when the search never succeeds. Since $d$ is an input, the decoder's
compiler cost into $U$ is a constant fixed before $d$. Choose $d$ large enough that its $O(\log(d+2))$ header and this
**fixed** compiler cost together fit in $d$ bits. If the search succeeds, every heavy pair of its one witness has
$C_U(x)\le s$. The union there then equals the mass of $C_U(X)\le S$, at most $\beta$ by (7), a contradiction. ∎

This is the search-and-rank idea of [GK-E, §6] and [MKP-A, §4.1], with a search for a violation of the whole union.
Uncomputability of $C_U$ never reaches the reduction: the set $\mathcal T$ below is used only as a comparator in
existence arguments.

Fix $n$ and a polynomial bound $M=M(n)\ge1$ on $S$. Append $M-S$ fresh uniform padding bits $\omega$ to the pair. With
canonical fixed-width, injective encoding (length fields and zero padding), the resulting sampler has law
$p_w(z)=P_w(s,x)2^{s-M}$ at $z=(s,x,\omega)$. Let $\mathcal T$ be the valid encoded triples with $C_U(x)\le s$.
Counting plain programs gives
$$|\mathcal T|\le\sum_{s=0}^M2^{s+1}2^{M-s}=2(M+1)2^M.$$
On NO, $\mathcal T\cup\{z:p_w(z)\ge2^d2^{-M}\}$ has mass at most $\beta\le\beta+\epsilon$ (the padding multiplies both
masses by $2^{s-M}$).

Choose a fixed power of two $A\ge2^d/\epsilon$, put $B=A2^{-M}$, and define
$$h_w(z)=B\big(1-e^{-p_w(z)/B}\big),\qquad r_w=1-\sum_zh_w(z).$$
For a test $f:z\mapsto[0,1]$ use the acceptance score $s_f(w)=r_w+\sum_zh_w(z)f(z)$. The loss is $1-s_f$ on YES and
$s_f$ on NO. Since $0\le h_w\le\min(B,p_w)$, the score lies in $[0,1]$. The comparator $1_{\mathcal T}$ has loss at
most $\beta+2\epsilon$ on **each** input. On YES its score is at least $p_w(\mathcal T)$ (since
$1-h_w(\mathcal T^c)\ge p_w(\mathcal T)$). On NO charge the union above in full. Elsewhere
$p_w<2^d2^{-M}\le\epsilon B$, so $p_w-h_w\le p_w^2/(2B)\le\epsilon p_w$. These are analytic weights; the reduction
will only sample the original padded laws.

### 4.2 Learning a test by minimax

For any distribution $\mu$ on the promised inputs at this length put
$$a(z)=\mathbb E_\mu[1_Y(w)h_w(z)],\qquad b(z)=\mathbb E_\mu[1_N(w)h_w(z)],\qquad m=a+b.$$
The expected loss is **affine in $f$**: the part depending on $f$ at $z$ is $a(1-f)+bf=a+(b-a)f$, plus the fixed term
$\mathbb E_\mu[1_Nr_w]$ summed once. Hence averaging tests (or lists, below) is the same as averaging scores; Section
4.3 relies on this. Let $\pi$ be $0$ up to $1/2-\epsilon$, $1$ from $1/2+\epsilon$ onwards and linear between. Its
Lipschitz constant is $\Lambda=1/(2\epsilon)$. Set
$$\lambda=\epsilon\,2^{-M}/\big(2\Lambda(M+1)\big),\qquad f(z)=\pi\big(a/(m+\lambda)\big).$$
Without $\lambda$, the rule $f_0=\pi(a/m)$ loses at most $2\epsilon m$ beyond $\min(a,b)$ at each $z$, since only the
transition region incurs regret. With $\lambda>0$, $f$ is defined everywhere and can only decrease. Outside
$\mathcal T$ the comparator is zero, so the excess over it is $(b-a)f\le2\epsilon m$ ($f>0$ forces
$a/(m+\lambda)>1/2-\epsilon$, hence $b-a<2\epsilon m$), including when $b<a$. Inside $\mathcal T$ the comparator loss
is $b$; the regret of $f_0$ is at most $2\epsilon m$, and the change from $f_0$ to $f$ costs
$$(a-b)(f_0-f)\le m\cdot\Lambda\Big(\frac am-\frac a{m+\lambda}\Big)=m\Lambda\frac{a\lambda}{m(m+\lambda)}\le\Lambda\lambda$$
per point. Thus the total excess over the comparator is at most $2\epsilon+\Lambda\lambda|\mathcal T|\le3\epsilon$.
This asymmetry avoids paying for the cardinality of the full output space.

Replace $a,b$ by empirical averages $\hat a,\hat b$ over $J$ independent labelled draws from $\mu$. Since
$h_w(z)\in[0,B]$, each expected absolute error is at most $B/(2\sqrt J)\le B/\sqrt J$ by the variance bound. The map
$(a,b)\mapsto a/(a+b+\lambda)$ has partial derivatives $(b+\lambda)/(m+\lambda)^2$ and $-a/(m+\lambda)^2$, both at
most $1/(m+\lambda)\le1/\lambda$ in magnitude, so it is $1/\lambda$-Lipschitz in the sum norm on the nonnegative
quadrant. Hence the expected additional loss at $z$ is at most
$|b-a|\,\Lambda\,\lambda^{-1}(|\hat a-a|+|\hat b-b|)$, weighted by at most $m$; summed using $\sum_zm\le1$ it is at
most $2\Lambda B/(\lambda\sqrt J)$. Choose $J=\lceil(2\Lambda B/(\lambda\epsilon))^2\rceil$, polynomial since
$B/\lambda=2\Lambda A(M+1)/\epsilon=O(M+1)$. For every $\mu$ some labelled list has expected loss at most
$\beta+6\epsilon$.

Apply finite minimax with rows the promised inputs of length $n$ and columns all such lists. Both sets are finite
(lists are $J$-tuples of labelled inputs of length $n$), and the loss is linear in the mixed strategy. A distribution
on lists has loss at most this bound on each input. By Hoeffding's inequality and a union bound over at most $2^n$
rows, an average of $O((n+1)/\epsilon^2)$ lists achieves loss at most $\beta+7\epsilon$ simultaneously. Store these
lists as advice. Empty promise lengths may use a dummy answer. It suffices to realize the average score to additive
error $<\eta/4$.

### 4.3 From a list to exponential functions of ordinary sampler masses

The reduction represents scores by **signed linear combinations of Shannon entropies**, with a constant offset. The
circuits sampling the distributions can depend on the input. All scalar coefficients, including the constants used
for approximation, can be fixed per length. We give the approximation costs because an exponential loss in precision
here would invalidate the advice bound.

Fix a list $w_i$ with labels, and at $z$ write $y=p_w(z)/B$, $x_i=p_{w_i}(z)/B$, $\rho=\lambda/B$. Define the
numerator and denominator
$$e_{\rm no}=\rho+J^{-1}\sum_{i:\mathrm{NO}}(1-e^{-x_i}),\qquad e_{\rm all}=e_{\rm no}+J^{-1}\sum_{i:\mathrm{YES}}(1-e^{-x_i}).$$
Then $0<\rho\le e_{\rm no}\le e_{\rm all}\le1+\rho$, with $1/\rho$ polynomial. For $\psi(v)=1-\pi(1-v)$ the rejection
score equals
$$\mathbb E_{z\sim p_w}\Big[\int_0^1e^{-\theta y}\,d\theta\ \psi(e_{\rm no}/e_{\rm all})\Big].\tag{9}$$
Indeed $p_w\int_0^1e^{-\theta y}d\theta=h_w$, and $1-e_{\rm no}/e_{\rm all}=\hat a/(\hat m+\lambda)$ is precisely the
empirical regularized ratio, so $1-f=\psi(e_{\rm no}/e_{\rm all})$.

For any fixed accuracy $\xi>0$, (9) is approximable within $\xi$ simultaneously for all $w$ by a polynomial number of
signed terms
$$\mathbb E_{z\sim p_w}e^{-Q(z)/B},\qquad Q=\theta p_w+\sum_i\nu_ip_{w_i},\tag{10}$$
with total absolute coefficient $\Sigma_{10}=O_\xi(\log(n+2))$ (fixed reduction parameters implicit), grid point
$\theta$ bounded below by a positive constant and $\sum_i\nu_i$ polynomial, $\nu_i$ nonnegative integers. Details
(the variable $u$ and the counts $\nu_i$ here are local to this section):

1. A right-endpoint grid $\theta\in\{1/G_\theta,\dots,1\}$ of constant size $G_\theta=\lceil8/\xi\rceil$ for the
   $\theta$ integral has uniform error at most its mesh by monotonicity, even for huge $y$. Approximate $\psi(v)$
   uniformly on $[0,1]$ within $\xi/8$ by a constant plus a fixed linear combination $\sum_r\alpha_r\ln(1+c_rv)$ for
   positive rationals $c_r\le c_{\max}$. Indeed approximate by a polynomial, then use forward differences at $c=0$ of
   order $j$. The $j$-th derivative in $c$ at $c=0$ is $(-1)^{j-1}(j-1)!\,v^j$, with uniform convergence of differences
   by the bounded next derivative. All sizes here, including $A_\psi=\sum_r|\alpha_r|$, depend only on $\xi$ and
   $\epsilon$ (hence on $\eta$).
2. For each logarithm use Frullani's integral
   $$\ln(1+c\,e_{\rm no}/e_{\rm all})=\int_0^\infty\big(e^{-ue_{\rm all}}-e^{-u(e_{\rm all}+ce_{\rm no})}\big)\,du/u.$$
   This follows by integrating $e^{-uv}$ first in $v$ from $e_{\rm all}$ to $e_{\rm all}+ce_{\rm no}$, then in $u$.
   Truncate to $[a_0,u_{\max}]$ where $a_0>0$ is a small constant and $u_{\max}=c_{\rm tail}/\rho$ for a large
   constant $c_{\rm tail}$ (so $u_{\max}>a_0$). The two errors are at most $c(1+\rho)a_0$ and
   $e^{-c_{\rm tail}}/c_{\rm tail}$. Write $\varphi(u)$ for the integrand. Since $\rho\le1$,
   $e_{\rm all},e_{\rm no}\le2$, and on $[a_0,u_{\max}]$
   $$|\varphi'(u)|\le\frac{2e_{\rm all}+ce_{\rm no}}{a_0}+\frac1{a_0^2}\le D_0:=\frac{4+2c}{a_0}+\frac1{a_0^2}.$$
   Take $\xi_q\le1$, put $\Delta=\min\big(a_0,\ \xi_q/(D_0u_{\max})\big)$, $N_q=\lceil(u_{\max}-a_0)/\Delta\rceil$,
   and use the exact uniform mesh $\Delta'=(u_{\max}-a_0)/N_q\le\Delta$ with right endpoints $u_j=a_0+j\Delta'$,
   $1\le j\le N_q$. The right-endpoint rule has error at most
   $\Delta'\int_{a_0}^{u_{\max}}|\varphi'|\le\Delta'D_0(u_{\max}-a_0)\le\xi_q$. The number of steps is
   $N_q\le u_{\max}/\Delta+1\le u_{\max}^2D_0/\xi_q+1$, polynomial; in the branch $\Delta=a_0$ this uses
   $D_0\ge1/a_0^2$, $\xi_q\le1$ and $u_{\max}\ge a_0$. Since the grid points are right endpoints and $1/u$ decreases,
   the sum of weights $\sum_j\Delta'/u_j$ is at most $\int_{a_0}^{u_{\max}}du/u=\ln(u_{\max}/a_0)=O(\log(n+2))$.
   Choose $a_0$, $c_{\rm tail}$ and $\xi_q$ so that $A_\psi\big(2c_{\max}a_0+e^{-c_{\rm tail}}/c_{\rm tail}+\xi_q\big)
   \le\xi/4$.
3. For $c$ as above or zero, and $u$ a grid point, take independent Poisson variables $\nu_i$ with means $u/J$ for
   YES-labelled and $u(1+c)/J$ for NO-labelled list entries. Their probability generating functions give exactly
   $$e^{-\theta y-u(e_{\rm all}+ce_{\rm no})}=e^{-u(1+c)\rho}\,\mathbb E_\nu e^{-\theta y-\sum_i\nu_ix_i}.$$
   For the constant term of the approximation take all $\nu_i=0$. The total mean is polynomial. Replace vectors with
   excessive sum by zero vectors, with error at most $\tau$ by taking the cutoff at least the total mean divided by
   $\tau$ (Markov). For each grid term take a polynomial number $V$ of independent truncated vectors as advice. For
   fixed $w$ the quantity being averaged over vectors is the **expectation over $z$** in (10), a number in $[0,1]$.
   Hoeffding's inequality and a union bound over all inputs and polynomially many terms and lists give simultaneous
   error at most $\tau$ using $V=O((n+1+\log(\#\mathrm{terms}))/\tau^2)$ vectors per term. This needs no circuit for
   sampling a Poisson law.

With the $\theta$-grid error and the $\psi$ error each below $\xi/8$, the combined logarithm truncation and quadrature
error below $\xi/4$, and $2\tau\Sigma_{10}$ below $\xi/2$, the total error of (10) is below $\xi$. Here
$\Sigma_{10}\le|\mathrm{const}|+2A_\psi\ln(u_{\max}/a_0)=O(\log(n+2))$, so $1/\tau=O_\xi(\log(n+2))$ suffices.
Averaging over lists preserves the absolute coefficient bound.

### 4.4 From exponentials to entropy differences

**Reciprocals.** For $k\ge2$ let $v_j=(k+2j-1)/(2k^2)$, $1\le j\le k$. These are positive with sum $1$, maximum at
most $2/k$ and spacing $1/k^2$. Uniformly for $x\ge0$,
$$\Big|e^{-x}-\prod_{j=1}^k(1+v_jx)^{-1}\Big|\le\max\big(16e^{-2}/k,\ e^{-k/4}\big).$$
For $x\le k/2$ the sum of the logarithms lies in $[x-x^2/k,\,x]$ by the quadratic lower bound on $\ln(1+t)$. The
resulting absolute error is at most $e^{-x/2}x^2/k\le16e^{-2}/k$ (the maximum of $x^2e^{-x/2}$ is at $x=4$). Beyond
$k/2$ both functions are at most $e^{-k/4}$, by monotonicity of the product and its bound at the endpoint. (Numerically
the supremum is about $0.29/k$ for $k=2,\dots,64$.) Partial fractions give
$$\prod_j(1+v_jx)^{-1}=\sum_j\frac{d_j}{1+v_jx},\qquad d_j=\frac{v_j^{k-1}}{\prod_{\ell\ne j}(v_j-v_\ell)}.$$
The sum of absolute coefficients is bounded by $(2k)^{k-1}2^{k-1}/(k-1)!=\exp(O(k))$. Choose
$k=\lceil c_1\log(n+2)\rceil$ with $c_1$ large enough that $\Sigma_{10}\max(16e^{-2}/k,e^{-k/4})\le\xi$ (possible since
$\Sigma_{10}=O(\log(n+2))$). The resulting total absolute coefficient $\Sigma_{11}\le\Sigma_{10}\sum_j|d_j|=n^{O(c_1)}$
is polynomial, but the exponent depends on $\eta$ through $c_1$, and $A_\psi$ may be as large as
$\exp(\mathrm{poly}(1/\eta))$. The SZK/poly bound is qualitative in $\eta$. Thus we need only inverse-polynomial
additive accuracy for
$$G=\sum_zp(z)\frac B{B+q(z)},\qquad p=p_w,\quad q=v_jQ,\quad W=\sum_zq(z).\tag{11}$$
Crucially $q\ge\alpha_qp$ pointwise with $\alpha_q=v_j\theta\ge1/\mathrm{poly}(n)$. $W$ is a known positive rational of
polynomial magnitude, independent of $w$. The normalized $q$ is a mixture of the available samplers.

**Hashing.** Fix any inverse-polynomial tolerance $\gamma\in(0,1)$. Choose $m'=M+\lceil\log_2(1+W/\gamma)\rceil$ and
$\kappa=2^{m'}$. Then $\kappa B$ is polynomially bounded, and $W/(\kappa B)\le\gamma/A\le\gamma$. Let $\Phi$ be a
uniform GF(2)-linear map from the fixed-width output space to $m'$ bits, with seed length $\ell_\Phi$; it sends two
distinct points to the same bucket with probability exactly $2^{-m'}$. Let $p_h,q_h$ be the masses in bucket $h$ for
a fixed $\Phi$. Then
$$0\le G-\mathbb E_\Phi\sum_hp_h\frac B{B+q_h}\le\frac W{\kappa B}\le\gamma.$$
Indeed the expected extra $q$ mass colliding with any fixed $z$ is at most $W/\kappa$, and the reciprocal as a
function of $q$ mass has derivative bounded in magnitude by $1/B$. The seed will be included in the sampler output.

**Two finite differences.** For nonnegative $\sigma_1,\sigma_2$ write
$$\zeta_h=q_h+(1+\sigma_1)B+\sigma_2\,p_h,\qquad Z=W+(1+\sigma_1)\kappa B+\sigma_2,\qquad F(\sigma_1,\sigma_2)=\mathbb E_\Phi\sum_h\zeta_h\log_2\zeta_h.$$
Let $V_{\sigma_1,\sigma_2}$ output $\Phi$ followed by a bucket with conditional law $\zeta_h/Z$: the mixture of the
hashed normalized $q$ sampler, a uniform bucket, and the hashed $p$ sampler, with respective masses $W$,
$(1+\sigma_1)\kappa B$, $\sigma_2$ divided by $Z$. Thus
$$F=Z\log_2Z-Z\big(\mathrm H(V_{\sigma_1,\sigma_2})-\ell_\Phi\big),\qquad(\ln2)\,\partial_{\sigma_1}\partial_{\sigma_2}F=\mathbb E_\Phi\sum_hp_hB/\zeta_h.$$
Use the alternating four corners of the rectangle $[0,\gamma]\times[0,\gamma\alpha_q]$ in $(\sigma_1,\sigma_2)$,
divided by its area and multiplied by $\ln2$. This averages the displayed mixed derivative with its factor $\ln2$.
Throughout the rectangle $\sigma_1B+\sigma_2p_h\le\gamma(B+q_h)$ since $q_h\ge\alpha_qp_h$. So the relative bound
$B/\zeta_h\in\big[B/((1+\gamma)(B+q_h)),\,B/(B+q_h)\big]$ holds, and since $\sum_hp_h\le1$ the estimate is within
$\gamma$ (absolute) of the bucket expression at the origin, hence within $2\gamma$ of $G$. The reciprocal area is
polynomial. The positive $\theta$ grid in Section 4.3 is essential for this bound when $p$ has large atoms.

### 4.5 Compiling the comparison

Take $\xi=\eta/32$. Choose $\gamma$ a sufficiently small inverse polynomial that the combined error of the hashing and
finite differences, multiplied by $\Sigma_{11}$, is below $\xi$. All coefficients and offsets now have polynomial total
magnitude; in particular $Z\log_2Z$ is polynomially bounded. Mixing probabilities can be rounded to dyadics with
polynomially many bits. Changing the law of a $b$-bit output by total variation $\delta_{\rm tv}$ changes its entropy
by at most $H_2(\delta_{\rm tv})+\delta_{\rm tv}b$, by coupling and conditioning on disagreement ($H_2$ is binary
entropy). Each entropy enters the signed combination with a coefficient of polynomial magnitude, at most of order
$\Sigma_{11}Z/(\gamma^2\alpha_q)$ (the reciprocal area of Section 4.4 times $Z$), and all of these are fixed before
the rounding. Thus one can make the total rounding loss below $\xi$ with $\delta_{\rm tv}$ an inverse polynomial,
that is, with polynomially many bits. The sampler circuits use independent fair bits and
polynomial size.

Form the signed combination for the average **acceptance minus $1/2$**. Round the coefficients and offset to multiples
of a common inverse polynomial $1/P_*$ with total further error below $\xi$. Each coefficient moves by at most
$1/P_*$ and each entropy is at most the polynomial output length $b_{\max}$; the offset moves by at most $1/P_*$; so
the error is at most $(\#\mathrm{terms}\cdot b_{\max}+1)/P_*$, with polynomially many terms. All rounded constants,
vectors and circuit
templates can be included in the advice. The combined error is below $5\xi<\eta/4$. By Section 4.2 the sign is
correct with absolute margin at least $\eta-7\epsilon-5\xi=20\eta/32>\eta/2$. Increase $P_*$ if needed so that
$P_*\eta/2>1$. Multiplying by $P_*$ now gives integer coefficients of polynomial total absolute value. Take
independent products of the indicated multiplicities on the positive and negative sides, realizing constant integers
by uniform bits on the appropriate side. Entropy adds, giving **one** ED instance with gap strictly above one in the
required direction. With [GV99, Thm. 1.3] this places $L$ in SZK/poly. ∎

### 4.6 Parameter dependency table

Each parameter is chosen after the ones above it. Fixed data: $U$, $L$ with NO enumerator, $R$, $\eta$, $n_0$.

| parameter | depends on | size | error / role it controls |
|---|---|---|---|
| $\epsilon=\eta/32$, $\beta=1/2-\eta$, $\xi=\eta/32$ | $\eta$ | constant | margins |
| $d$ | fixed data | constant | heavy threshold in (8) |
| $M=M(n)$ | $R$ | poly$(n)$ | bound on $S$ |
| $A$ (power of 2, $\ge2^d/\epsilon$), $B=A2^{-M}$ | $d,\epsilon,M$ | $A$ constant | clipping, light-point loss $\epsilon p$ |
| $\Lambda=1/(2\epsilon)$, $\lambda=\epsilon2^{-M}/(2\Lambda(M+1))$ | $\epsilon,M$ | $B/\lambda=O(M)$ | regularizer, $\Lambda\lambda\lvert\mathcal T\rvert\le\epsilon$ |
| $J=\lceil(2\Lambda B/(\lambda\epsilon))^2\rceil$ | $\epsilon$, $B/\lambda$ | $O(M^2)$ | empirical step, $+\epsilon$ |
| number of lists | $n,\epsilon$ | $O((n+1)/\epsilon^2)$ | minimax sparsification, $+\epsilon$ |
| $\rho=\lambda/B$ | $\epsilon,A,M$ | $1/\mathrm{poly}$ | lower bound on $e_{\rm no}$ |
| $G_\theta=\lceil8/\xi\rceil$ | $\xi$ | constant | $\theta$ integral, $\xi/8$ |
| $\psi$-approximation (degree, steps, $c_r\le c_{\max}$, $\alpha_r$, $A_\psi$) | $\xi,\epsilon$ | constant (possibly $\exp(\mathrm{poly}(1/\eta))$) | $\psi$, $\xi/8$ |
| $a_0$, $c_{\rm tail}$, $\xi_q$ | $\xi$, $A_\psi$, $c_{\max}$ | constant | Frullani truncation and quadrature, $\xi/4$ total |
| $u_{\max}=c_{\rm tail}/\rho$ | $c_{\rm tail},\rho$ | poly | upper truncation |
| $D_0=(4+2c_{\max})/a_0+1/a_0^2$, $\Delta=\min(a_0,\xi_q/(D_0u_{\max}))$, $N_q=\lceil(u_{\max}-a_0)/\Delta\rceil$, $\Delta'=(u_{\max}-a_0)/N_q$ | $a_0,c_{\max},\xi_q,u_{\max}$ | $\Delta'=1/\mathrm{poly}$; $N_q\le u_{\max}^2D_0/\xi_q+1$ | quadrature mesh and number of steps |
| $\Sigma_{10}\le\lvert\mathrm{const}\rvert+2A_\psi\ln(u_{\max}/a_0)$ | above | $O(\log n)$ | coefficient after Section 4.3 |
| $\tau$, Poisson cutoff (total mean)$/\tau$, $V$ | $\xi,\Sigma_{10},n$ | $1/\tau=O(\log n)$; $V$ poly | Poisson truncation and sampling, $2\tau\Sigma_{10}\le\xi/2$ |
| $k=\lceil c_1\log(n+2)\rceil$ | $\xi$, $\Sigma_{10}$ (via $A_\psi$, the $\psi$ offset and $\ln(u_{\max}/a_0)$) | $O(\log n)$ | reciprocal product, $\Sigma_{10}\max(16e^{-2}/k,e^{-k/4})\le\xi$ |
| $\Sigma_{11}\le\Sigma_{10}\sum_j\lvert d_j\rvert$ | $k$ | $n^{O(c_1)}$ | coefficient after Section 4.4 |
| $\gamma$ | $\xi,\Sigma_{11}$ | $1/\mathrm{poly}$ | hashing and finite differences, $2\gamma\Sigma_{11}\le\xi$ |
| $m'=M+\lceil\log_2(1+W/\gamma)\rceil$, $\kappa=2^{m'}$ | $M,W,\gamma$ | poly bits | hash range |
| dyadic rounding bits | $\xi$, $\Sigma_{11}$, entropy coefficients ($\gamma$, $\alpha_q$, $Z$), output length | poly | rounding, $\xi$ |
| $P_*$ | number of terms, output length, $\xi$, $\eta$ | poly | coefficient and offset rounding $\xi$; $P_*\eta/2>1$ |

Number of entropy terms: (number of lists) $\times\,G_\theta\times(1+2\cdot\#\{r\}\cdot N_q)\times V
\times k\times4$ corners, each a product of polynomially many polynomial quantities, so polynomial. Finally
$P_*>2/\eta$ and $P_*\ge(\#\mathrm{terms}\cdot b_{\max}+1)/\xi$, with $b_{\max}$ the largest sampler output length. The
chain is acyclic: $c_1$ depends only on quantities fixed before $k$, namely $\xi$, $A_\psi$, the $\psi$ offset, and,
through $\ln(u_{\max}/a_0)$, the constants $a_0$, $c_{\rm tail}$, $A$, $\epsilon$ and the degree of the polynomial $M$;
$\gamma$ is chosen after $k$.

### 4.7 Corollaries

**Corollary 2.1 (SAT, plain).** If SAT satisfies (7) at some optimal plain $U$ for some rational $0<\eta<1/2$, then
$\mathrm{NP}\subseteq\mathrm{SZK/poly}\subseteq\mathrm{coNP/poly}$, hence $\Sigma_3^p=\Pi_3^p$, i.e.
$\mathrm{PH}\subseteq\Sigma_3^p$. In GK's terms: failure probability $\gamma<1/2$ on both sides, $\eta=1/2-\gamma$.

*Proof.*
- First inclusion: collect the advice for all SAT lengths reached after a polynomial-time reduction from any NP
  language.
- Second inclusion: ED has an honest-verifier SZK proof [GV99, Thm. 1.3], HVSZK $\subseteq\mathrm{AM}\cap\mathrm{coAM}$
  [For89, AH91, verify], and ED is closed under complement by swapping the two circuits. So the NO side of ED has a
  constant-round public-coin protocol; reduce it to two rounds [GS86, BM88, verify]. Amplify to completeness and
  soundness errors each below $2^{-n-1}$ on length $n$, then fix Arthur's coins by a union bound over the at most $2^n$
  promised inputs of both kinds, appending the fixed coins to the advice ($\mathrm{AM/poly}\subseteq\mathrm{NP/poly}$).
  Merlin's accepting response is the NP witness for the complement.
- Collapse: $\mathrm{NP}\subseteq\mathrm{coNP/poly}$ implies $\Sigma_3^p=\Pi_3^p$ by Yap [Yap83; theorem number
  verify]. The abstract of [Yap83] states: "If the 'non-uniform polynomial-time hierarchy' collapses at level i > 0,
  ie, Σ i poly = Π i poly, then the Meyer-Stockmeyer hierarchy collapses at level i+2" (subscripts lost in the
  extraction we read), that is $\Sigma_i/\mathrm{poly}=\Pi_i/\mathrm{poly}\Rightarrow\Sigma_{i+2}^p=\Pi_{i+2}^p$.
  Apply it at $i=1$: $\mathrm{NP}\subseteq\mathrm{coNP/poly}$ gives $\mathrm{NP/poly}=\mathrm{coNP/poly}$ by composing
  advice and taking complements. ∎

A stronger collapse, $\mathrm{PH}=\mathrm S_2^{\mathrm{NP}}$, is attributed to Cai, Chakaravarthy, Hemaspaandra and
Ogihara [CCHO05, Cor. 5.7 at $k=1$, verify]; we keep it as a pointer only and use the level $\Sigma_3^p$.

**Proposition 2.2 (deterministic reductions).** Under the hypotheses of Theorem 2 (in particular, a c.e. NO set), if
moreover $R$ is deterministic, then $L$ is in promise-P.

*Proof.* Past $n_0$, the probability in (8) is $0$ or $1$; with $\beta<1/2$, (8) forces $C_U(X)>S$ and $S<d$ on every
NO input. On YES inputs either $S\ge d$, or $S<d$ and $C_U(X)\le S<d$, which leaves at most $2^d$ possible strings
$X$. So answer YES if $S\ge d$, and if $S<d$ answer YES iff $(X,S)$ lies in the finite table of pairs with
$C_U(x)\le s<d$; use a finite table below $n_0$. The table has fewer than $2^{d+1}$ pairs and is fixed by $U$ and $d$,
so it does not depend on $n$. It exists but need not be computable from the fixed data, so this is an existence
statement. ∎

This is in the style of [ABK06, Thm. 8(2)]. So SZK/poly is not tight for deterministic reductions; the argument does
not cover randomized reductions with small error.

**Corollary 2.3 (general thresholds, plain; proof checked once).** Fix any optimal plain machine $U$, any promise
problem $L=(Y,N)$ with a c.e. NO set, any uniform worst-case polynomial-time randomized map $R(w)=(X,1^S)$, and any
rationals $0\le\beta<\alpha\le1$. If for all sufficiently long promised $w$,
$w\in Y\Rightarrow\Pr[C_U(X)\le S]\ge\alpha$ and $w\in N\Rightarrow\Pr[C_U(X)\le S]\le\beta$ (hypothesis (1) with
$C_U$ in place of $K_U$), then $L\in\mathrm{SZK/poly}$. In particular Corollary 2.1 holds for SAT under this
hypothesis.

*Proof.* We build a map $R'$ satisfying (7) for some rational $0<\eta'<1/2$, with one query, and apply Theorem 2.
- *Fixed instances.* Since $U$ is optimal, $C_U(y)<\infty$ for every $y$. A fixed YES instance is $(0,1^{s_0})$ with
  $s_0=C_U(0)$: it lies in $\mathrm{MKP}_U$. A fixed NO instance is $(x_0,1^0)$ with $x_0\in\{0,1\}$ and
  $x_0\ne U(\varepsilon)$ (either string if $U$ diverges on the empty program): $C_U(x_0)\le0$ would mean
  $U(\varepsilon)=x_0$, so $C_U(x_0)>0$. At most one of $0,1$ equals $U(\varepsilon)$, so such an $x_0$ exists. Both
  instances are constants; which $x_0$ is the right one need not be computable from $U$, since only the existence of
  the map $R'$ is used.
- *Mixing with the YES instance (case $\beta<1/2$).* With probability $p$ output the fixed YES instance, otherwise
  run $R$. Then YES acceptance is at least $g(p)=p+(1-p)\alpha$ and NO acceptance at most $f(p)=p+(1-p)\beta$. Both
  are nondecreasing in $p$. $f(p)<1/2$ iff $p<p_+:=(1/2-\beta)/(1-\beta)$, and $p_+>0$ since $\beta<1/2$. If
  $\alpha=1$ then $g\equiv1$; otherwise $g(p)>1/2$ iff $p>p_-:=(1/2-\alpha)/(1-\alpha)$. The map
  $v\mapsto(1/2-v)/(1-v)$ is strictly decreasing on $[0,1)$, so $p_-<p_+$. Hence the set of $p\in[0,1)$ with
  $f(p)<1/2<g(p)$ is a nonempty interval of positive length (it contains $[0,p_+)$ when $p_-<0$), and it contains a
  dyadic rational $p$.
- *Mixing with the NO instance (case $\beta\ge1/2$, so $\alpha>1/2$).* With probability $p$ output the fixed NO
  instance, otherwise run $R$. YES acceptance is at least $(1-p)\alpha$ and NO acceptance at most $(1-p)\beta$. The
  condition $(1-p)\beta<1/2<(1-p)\alpha$ means $1-p\in(1/(2\alpha),1/(2\beta))$, an interval of positive length that
  meets $(1/(2\alpha),1]$ because $\alpha>1/2$. Choose a dyadic $p$ with $1-p$ in the intersection.
- *Conclusion.* In either case put $\eta'$ rational with
  $0<\eta'\le\min\big(\text{YES lower bound}-1/2,\ 1/2-\text{NO upper bound}\big)$ and $\eta'<1/2$. A dyadic $p=a/2^k$
  costs $k$ fixed extra coins, so $R'$ is a uniform worst-case polynomial-time randomized map that outputs one pair
  $(X',1^{S'})$; the NO set of $L$ is unchanged; and $R'$ satisfies (7) with $\eta'$ for all sufficiently long
  promised inputs. Theorem 2 gives $L\in\mathrm{SZK/poly}$. For SAT, apply this and then the proof of Corollary 2.1. ∎

This is the mixing argument of Section 3 ("General thresholds"); the only point specific to plain machines is the
choice of the NO instance, since for plain $U$ the empty program may be in the domain.

## 5. The separation, and inhabitation

### 5.1 Why the plain counterexample has no prefix-free analogue

[MKP-A, Thm. D] constructs, for every c.e. set $D$ of lengths, every gap $g\ge0$ and every $\varepsilon\in(0,1)$, an
optimal plain machine $U$ and a linear-time honest one-query reduction $R$ (depending only on $g$ and the input length)
from $L_D=\{w:|w|\in D\}$ to gap-$g$ $\mathrm{MKP}_U$ with perfect completeness and NO error at most $\varepsilon$.
At input length $n$ its output law is flat: $X=0^{n+2g}p$ for $p$ uniform among the $2^{n-1}$ strings of length $n$
starting with $0$, at threshold $S=n+g$, so each output has probability $2^{1-n}=2^{g+1-S}$. For **every** prefix-free
machine $U'$, optimal or not, with $A_S=\{x:K_{U'}(x)\le S\}$,
$$\Pr[K_{U'}(X)\le S]\le|A_S|\,2^{g+1-S}=2^{g+1}\cdot2^{-S}|A_S|\to0,$$
because the terms of the convergent series (3) tend to $0$ ((3) uses only that the domain is prefix-free). The
acceptance probabilities are even summable over the lengths $n$: their sum is at most $2^{g+2}$. So the YES success of
this map tends to $0$ at every prefix-free machine. This argument concerns that map $R$; that no other map works for
$L_D$ is Corollary 5.2. In the plain setting copying gives $2^{-s}|\{x:C_U(x)\le s\}|\ge2^{-c}$ for a constant $c$, so
the same flat law can be pushed to YES by building $U$.

More generally, under a prefix-free $U$ the compressible mass above the cutoff must sit on heavy pairs, and (2) caps
heavy-or-compressible mass on NO inputs. A constant-gap prefix-free reduction must change its own output law between
YES and NO inputs, and the conditional-entropy test of Section 3.3 detects that change.

### 5.2 Exact plain / prefix-free separation

**Corollary 5.2.** Let $D$ be decidable with $L_D\notin\mathrm{EXP}$. (Such $D$ exist by bounded simulation: fix an
enumeration of machines in which each machine has infinitely many indices $i(n)$, and put $n\in D$ iff the machine
with index $i(n)$ does not accept $0^n$ within $2^{n^{\log n}}$ steps. Then $D$ is decidable, and a machine deciding
$L_D$ in time $2^{n^k}$ would disagree with $L_D$ at every large $n$ where its index occurs. See also [MKP-A, §5.2].)
Then:
1. for every $\varepsilon\in(0,1)$ there is an optimal **plain** machine $U$ such that $L_D$ has a one-query randomized
   many-one reduction to $\mathrm{MKP}_U$ with perfect completeness and NO error at most $\varepsilon$ [MKP-A,
   Thm. D];
2. for **no** optimal prefix-free machine $U$ and no rationals $\alpha>\beta$ does $L_D$ have a reduction satisfying
   (1) to $\mathrm{MKP}^{\rm pf}_U$ (Theorem 1, since $L_D\notin\mathrm{EXP}\supseteq\mathrm{SZK}$).

This is a change of measure, not a restriction of plain machines: a prefix-free machine is not plain-optimal, and for
plain machines the summable tail fails for the full set $\{x:C_U(x)\le s\}$. In the plain case Theorem 2 still applies
at the machine of item 1: $L_D$ is a length language, so it lies in P/1 and hence in SZK/poly, consistently. (For
$\varepsilon<1/2$, at a NO length of at least $n_0$ the outputs of that construction are light in the sense of (8):
the output law there is flat, so if one output were heavy all would be, and the union in (8) would have mass
$1>\beta$.) So the advice in Theorem 2 cannot be removed at this generality; whether it can be removed for
SAT is open (Section 8).

### 5.3 Inhabitation and brackets

**Trivial witnesses and separating pairs.**
- *Prefix-free.* For any fixed $U$ choose $\ell$ so large that $y_0=0^\ell$ satisfies $s_0:=K_U(y_0)+1<\ell$, using a
  self-delimiting description of $\ell$. Counting supplies a length-$\ell$ string $y_1$ with $K_U(y_1)>s_0$. On inputs
  starting with 1 return $(y_0,1^{s_0})$, otherwise $(y_1,1^{s_0})$. This is a zero-error instance of (1) for the
  language of strings starting with 1. Reversing the two outputs violates both bounds at every positive length with the
  same machine, language and query sizes.
- *Plain.* For every fixed $U$ and $g$ take a long enough $a=0^m$ that $C_U(a)+g<m$ (describe $m$ in $O(\log m)$ bits)
  and fix $s=C_U(a)+g$. By counting choose a length-$m$ string $b$ with $C_U(b)>s$. Map strings beginning with 1 to
  $(a,1^s)$ and all others to $(b,1^s)$. This witnesses (7) with zero error, for a language in P. Swapping the two
  outputs violates (7) at every positive length, with the same machine and query sizes.
- *SAT, plain and prefix-free.* The SAT hypothesis holds in every world with $\mathrm{SAT}\in\mathrm{BPP}$: run the BPP
  decider and emit the fixed YES pair on acceptance and the fixed NO pair on rejection; constant two-sided error is
  allowed. This is a witness for the reduction predicate, not a claim that SAT has such a reduction. We make no
  assumption about whether $\mathrm{SAT}\in\mathrm{BPP}$.

**Nontrivial bracket, prefix-free.** [AHT23, Thm. 15]: a decidable promise problem $A$ is
in NISZK iff $A\le^{RP}_{hm}\tilde R_K$, where $\tilde R_K$ has YES instances $K(y)\ge|y|/2$ and NO instances
$K(y)\le|y|/2-e(|y|)$ with $e=\omega(\log n)$; the reductions are honest with error $1/n^{\omega(1)}$ [AHT23,
Remark 17]. AHT state that their theorems hold for every $e$ between $\omega(\log n)$ and $n^{o(1)}$; we fix the
computable $e(m)=\lceil(\log_2(m+2))^2\rceil$. Their $K$ is plain complexity (Section 1.1). For the complement of $A$
use the same map with the threshold $S=\lfloor|y|/2\rfloor-\lceil e(|y|)/2\rceil$, computable in polynomial time.
Plain and prefix-free complexity differ by $O(\log|y|)$, which $e(|y|)/2-3/2$ eventually exceeds, and honesty makes
$|y|$ grow, so this satisfies (1) at every optimal prefix-free $U$ for all large $n$, for instance with
$\alpha=3/4$ and $\beta=1/4$. (Their RP-type reductions [AHT23, Def. 4] err only on YES instances of $A$, so the derived map even has
perfect completeness; (1) does not need this.) Hence, writing $\mathcal C_{\rm pf}(U)$ for the decidable promise problems
satisfying (1) at $U$,
$$\text{decidable coNISZK}\subseteq\mathcal C_{\rm pf}(U)\subseteq\mathrm{SZK}\qquad\text{for every optimal prefix-free }U.$$
The right inclusion is Theorem 1 (decidable in AHT's sense makes $N$ c.e.; for a promise problem that only has a
decidable solution the right inclusion is not claimed). The left inclusion is a short derivation; it was checked in
both paper-level checks of version 1, which required the integer threshold and the computable $e$ used here. The
prefix-free form of the second sentence of GK's question becomes: is the left inclusion an
equality? The orientation agrees with [GK-E, Thm. 7.1] (coNISZK); [GK-E, Thm. 7.3, verify] is the same converse in
GK's orientation.

**Nontrivial bracket, plain.** [GK24, Thm. 8]: for decidable $L$, $L\in\mathrm{NISZK}$ iff MKP is hard for $L$ under a
randomized many-one reduction with small failure probability, at GK's fixed machine (coNISZK in the orientation of
[GK-E, Thm. 7.4]; Section 2). So every such decidable problem satisfies (7) at that machine, and with Theorem 2,
$$\text{decidable NISZK (GK24 orientation)}\subseteq\{\text{decidable }L\text{ satisfying (7) at GK's }U\}\subseteq\mathrm{SZK/poly}.$$
At the machine of [MKP-A, Thm. D] the middle class contains a decidable language outside EXP (Corollary 5.2), so it is
not contained in SZK there.

**Remark 5.4 (where the plain proof differs).** Claim 3.1 holds for an optimal plain $U$: up to the header (unary
$1^j0$ against a self-delimiting $d$) this is (8) of Section 4.1, which is part of the proof of Theorem 2. A plain
decoder reads $1^j0y$, recovers $s=|y|+2j$ from the length, and uses $y$ as an index among the at most $2^{s-2j}$
heavy pairs at threshold $s$; the program length is $j+1+(s-2j)+c\le s$. So for plain $U$ the only step of Theorem 1
that fails is the size bound on $T$ in Section 3.2, which rests on (3). (This last sentence was checked only in the
paper-level checks of version 1.)

## 6. Limits: the number of queries

- **Many queries break it at constructed machines.** [AFG13, Thm. 11]: "Let A be a computable set. Then there exists a
  universal (prefix) machine U such that A ≤p_tt ov(C_U) (A ≤p_tt ov(K_U), respectively)", where the overgraph
  $\mathrm{ov}(K_U)$ is $\mathrm{MKP}^{\rm pf}_U$ and $\mathrm{ov}(C_U)$ is $\mathrm{MKP}_U$. The proof sets
  $K_U(x)\le K(x)+2$ with a parity encoding and decodes with linearly many truth-table queries. At AFG's prefix-free
  machine a decidable $A\notin\mathrm{PSPACE}$ therefore reduces with polynomially many queries, while Corollary 1.2
  rules out one constant-gap query at the same machine. (Informal reading, unreviewed: one threshold query can read
  the parity only if $s$ is known to within $O(1)$ of $K(x)$, which no computable procedure gives on an infinite
  computable family. The rigorous statement is Corollary 1.2.)
- **Prefix-free parity encodings.** [ABK06, p. 18]: "Many of the theorems that we have stated in this paper in terms of
  C-complexity hold also in the setting of K-complexity. (This is true for Theorems 7, 8, 9, and 12, as well as for
  Corollaries 10 and 11.)" and "no analogue of Theorem 16 is known to hold for K-complexity". (Informal reading,
  unreviewed: ABK assert the transfer of Theorem 12 to K but do not give the construction; the following describes
  how we read it.) The K-version of their Theorem 12 encodes membership in the parity of the number of random strings
  of length $i$; each flip costs Kraft mass
  about $2^{-i}$, which is summable, and changes the acceptance probability of one uniform length-$i$ query by at most
  $2^{-i}$. So it is a parity truth-table reduction over all $2^i$ strings and gives no constant-gap single query.
  Their Theorems 13, 14 and 16 are not on the transfer list.
- **Some prefix-free machine admits no truth-table reduction from the halting problem** to
  $\{(x,n):K_U(x)<n\}$: Muchnik–Positselsky [MP02, Thm. 2.7, as cited in ABK06, p. 18; verify].
- **Polynomially many nonadaptive queries, plain $K$ (unreviewed).** [SS22, Cor. 32], crediting Hirahara, gives every
  $L\in\mathrm{NEXP}$ a polynomially honest, randomized, nonadaptive, constant-advantage reduction to $c\log|q|$-additive
  approximation of $K$, and exact $K$ values come nonadaptively from $|q|+O(1)$ threshold MKP queries. So a version of
  Theorem 2 for polynomially many nonadaptive queries with an arbitrary combiner would give
  $\mathrm{NEXP}\subseteq\mathrm{SZK/poly}$, which is open (not known to be false; $\mathrm{NEXP}\subseteq\mathrm{P/poly}$
  is open). The plain/prefix-free convention of [SS22] has not been checked against plain $U$ for this step. The
  one-query restriction is where these methods currently stop, not a proven necessity.

*Reading (unreviewed as a general statement).* Prefix-free encodings that fit within Kraft's inequality move only a
vanishing share of the mass at threshold $s$, so they need many queries. Encodings that one random query can see need
constant Kraft mass per length, and the sum then diverges.

## 7. Related work

### 7.1 The Goldberg–Kabanets line

- **[GK24, Thms. 5, 6, 8; GK-E, Thms. 1.4, 6.1, 7.1, 7.4].** Fixed $U$ (plain), exact MKP, no honesty, failure at most
  $1/p(t_R)$; conclusions $\mathrm{NP}\subseteq\mathrm{coAM}$, the conditional $\mathrm{NP}\subseteq\mathrm{BPP}$, and
  (co)NISZK for decidable languages. Theorem 2 gives a nonuniform PH collapse at constant failure; Theorem 1 gives
  uniform SZK at constant gap for prefix-free $K$.
- **Goldberg's PhD thesis [Gol26]** (unrefereed; Chapter 7 is the thesis version of [GK24]). Theorem 164 (p. 148):
  "For any polynomial tR and decidable language L, if MKP is hard for L under a randomized many-one reduction running
  in time tR(n) and with failure probability at most 1/tR(n)^16, then L ⊆ coNISZK." Theorem 167 (p. 149) is the
  equivalence of $L\subseteq\mathrm{coNISZK}$, MKP-hardness at two-sided failure $\le1/t_R^{16}$, and honest one-sided
  hardness of an approximation problem. Footnote 9 (p. 151) repeats that the coding-theorem estimate holds for both
  plain and prefix-free $K$. The error is inverse polynomial throughout; we found no constant-error statement there, and
  the thesis's open questions (§10.1) do not restate question 4. It is the newest form of the GK precedent.
- **[MKP-A]** (companion). For plain $K$ and decidable $L$: SZK when the NO error is below a constant
  $\varepsilon_0(L,R,U,\eta)$ (Corollary A.1; Theorem A is the vanishing-NO-error statement), SZK at constant
  two-sided error with a gap $g(U,R,\text{enumerator})$ (Theorem B), and the constructed machines of Theorem D.
  Theorem 2 here is the nonuniform complement at arbitrary constant error and gap zero. It proves the conjecture of
  [MKP-A, §7, item 8] (SZK/poly at two-sided error $1/3$ for decidable $L$; see Section 1.4), Theorem 1 with
  Corollary 5.2 settles [MKP-A, §7, item 4] (prefix-free $K$), and Theorem 1 supersedes the unreviewed prefix-free
  analogue of Theorem A in [MKP-A, §8, item 6].

### 7.2 Randomized reductions to random strings

- **Saks–Santhanam [SS22].** Theorem 30 (p. 29:22): a computable language with an $O(1)$-query nonadaptive, weakly
  honest reduction with advantage $\Omega(1)$, correct for every oracle that $(2\log K(q)+\eta(|q|))$-approximates $K$
  for computable $\eta=\omega(1)$, lies in $\mathrm{AM}\cap\mathrm{coAM}$. This is the only constant-error statement
  we found and the closest uniform statement. Differences: robustness to a superconstant additive approximation (a
  stronger hypothesis than exactness at one fixed machine), weak honesty, conclusion $\mathrm{AM}\cap\mathrm{coAM}$
  rather than SZK, languages rather than promise problems with a c.e. NO side, $O(1)$ queries against one, and an
  arbitrary combiner on the returned value against one positive threshold query. SS22 work with an oracle that returns
  (approximate) values of $K$ [SS22, footnote 4], so a one-query SS22 reduction may apply any polynomial-time, possibly
  non-monotone, combiner to the returned number; that is not in general one positive many-one MKP query, and the two
  hypothesis classes are incomparable. In the special case of a threshold combiner (accept iff the returned value is
  at most $s$), robustness evaluated at the exact oracle $K_U$ yields (1), because $K_U$ is within
  $2\log K(q)+O(1)$ of either convention and is therefore an admissible oracle for large $|q|$. In that special case,
  [SS22, Thm. 30] restricted to one query and SAT gives $\mathrm{NP}\subseteq\mathrm{coAM}$ under strictly stronger
  hypotheses than Theorem 1, and Theorem 1 gives $\mathrm{NP}\subseteq\mathrm{SZK}$. For Theorem 2, [SS22, Thm. 30]
  reaches a uniform conclusion because its robustness hypothesis absorbs the machine dependence that [MKP-A, Thm. D]
  shows is real for exact plain MKP. Theorem 39 (Appendix A, p. 29:29): "Let L be any decidable language such
  that there is a randomized poly-time m-reduction with error 1/n^ω(1) from L to R_K with gap g for some
  time-constructible g = ω(log(n)). Then L ∈ SZK." Its proof pads queries to a common length, compares the entropy of
  the output law with a threshold, and codes the heavy queries of the first failing input of a given length at cost
  $O(\log n)$, which the gap absorbs. This is the closest randomized precedent for the method. Theorem 1 differs in
  statement (gap $0$ against $\omega(\log n)$; any constant two-sided gap against error $1/n^{\omega(1)}$; no
  honesty; one fixed prefix-free $U$) and in method (a first violation over all NO inputs under a constant header at
  $O(1)$ cost with one joint Kraft code; a conditional-entropy test with universal hashing at a padded common scale).
  Theorem 3 (p. 29:4) allows inverse-polynomial advantage and several nonadaptive queries, with polynomial honesty and
  additive $\omega(\log n)$ approximation, concluding $\mathrm{AM}\cap\mathrm{coAM}$.
- **Allender–Hirahara–Tirumala [AHT23, AHT-E].** [AHT23, Thm. 15] characterizes NISZK for decidable promise problems
  by honest reductions with negligible error to a gapped random-string problem (used in Section 5.3). [AHT23,
  Remark 17] explains that the entropy argument breaks already at inverse-polynomial error: a failure probability
  $1/q(n)$ on NO inputs adds an entropy term of order $Q(n)/q(n)$ that exceeds the YES/NO entropy gap. [AHT-E,
  Thm. 36]: "Let A be a decidable promise problem. If A ≤^RP_m ~R_K, then A has a solution in AM ∩ coAM", using "a
  single reduction R such that, for each universal Turing machine U, R reduces A to R_{K_U} for all large inputs …
  without relying on the ω(log n) 'approximation' term"; [AHT-E, Remark 39] extends it to "nonadaptive probabilistic
  reductions that make at most one query along any path". It has an exact threshold and no honesty. Differences from
  Theorem 1: one reduction at every plain machine against one fixed prefix-free machine; negligible one-sided error
  against a constant two-sided gap; $\mathrm{AM}\cap\mathrm{coAM}$ against SZK. A journal version (ACM TOCT, 2026) was
  not read [verify].
- **Allender–Buhrman–Koucký [ABK06].** Theorem 8 (p. 10): "2. {A ∈ REC : A ≤P_btt R_C} ⊆ P. 3. {A ∈ REC : A ≤P_mtt R_C}
  ⊆ P/poly"; Theorem 9 and Corollary 10 give advice bounds for $f(n)$-tt reductions. The proofs use the first input on
  which a simulation errs and describe its queries in $O(\log)$ bits, the same compression as Section 4.1. This is the
  **deterministic analogue** of the /poly conclusion of Theorem 2. Theorem 13 is the precedent for [MKP-A, Thm. D];
  Theorem 16 concerns every plain machine with disjunctive access.
- **Allender–Friedman–Gasarch [AFG13].** Theorem 11 (Section 6). Proposition 5 (coding a prefix-free entropy function
  into a prefix-free machine) is the in-area source for the Kraft coding; Section 3.1 uses a finite one-witness version
  [verify: Proposition 5 not re-read].
- **Hirahara–Watanabe [HW16, Thm. 1.2].** One-query randomized oracle-independent reductions to MCSP with negligible
  error give $\mathrm{AM}\cap\mathrm{coAM}$. This is the closest published one-query statement, for a time-bounded
  measure and with a common reduction across oracles. We know of no implication between it and Theorem 2 in either
  direction.

### 7.3 Nonuniform route and entropy tools

- **Feigenbaum–Fortnow [FF93] and Bogdanov–Trevisan [BT06]** [verify: theorem numbers not checked]: nonadaptive random
  self-reductions, respectively nonadaptive worst-case to average-case reductions, for NP-complete sets give
  $\mathrm{coNP}\subseteq\mathrm{NP/poly}$, with advice summarizing the reduction's query distribution. Same
  conclusion shape as Corollary 2.1; the standard precedent for the nonuniform route.
- **Berman–Degwekar–Rothblum–Vasudevan [BDRV19]** (abstract checked only): polarization lemmas for triangular
  discrimination and Jensen–Shannon divergence. The nearest suspected precedent for Section 4.4's use of the entropy of
  a mixture as a function of the mixing weights. Whether that paper places such problems in SZK via entropies of
  mixtures was not checked.
- **Goldreich–Vadhan [GV99], Goldreich–Sahai–Vadhan [GSV98]**: Entropy Difference and its SZK-completeness; HVSZK =
  SZK.

### 7.4 Priority search

We read at source the papers above marked as checked. We screened all works that a bibliographic search engine lists
as citing [GK24] (5), [SS22] (15) and [AHT23] (12, merged with the journal version), and ran several keyword searches
for constant-error reductions to Kolmogorov complexity concluding SZK, with or without advice. We found no statement of
Theorem 1, Theorem 2 or Corollary 5.2, and no work separating plain from prefix-free MKP at constant error; [AHT23] and
[SS22] treat the two measures as interchangeable because their gaps are $\omega(\log n)$ or at least $2\log K(q)$.
Residual risks: the journal version of [AHT-E] was not read, and ECCC preprints not indexed as citing works were not
searched by keyword. Priority is therefore not confirmed.

## 8. Open problems

1. **Uniform coAM for plain $K$ (the first sentence as posed).** Does SAT satisfying (7) at a fixed optimal plain $U$
   imply $\mathrm{NP}\subseteq\mathrm{coAM}$? And, if in addition no one-way function exists, $\mathrm{NP}\subseteq
   \mathrm{BPP}$? Corollary 5.2 shows a proof must use a property of SAT beyond decidability (the advice cannot be
   removed for general decidable $L$). A coAM protocol in which Merlin sends the labelled lists of Section 4.2 fails
   because NO labels are not certifiable: a cluster of YES instances with similar output laws, all labelled NO, is
   self-consistent under leave-one-out checks. Possible routes: shrink the advice to $O(\log n)$ bits by restricting the
   test to a structured family and certify it with set lower- and upper-bound protocols as in [FF93, BT06]; or build
   the advice by multiplicative weights, which needs at each round an input on which the current test errs (a
   $\Sigma_2$-type search for SAT).
2. **SAT-specific Kraft budget for plain $K$.** By Remark 5.4, the proof of Theorem 1 needs only
   $\sum_s2^{-s}|A_s\cap\mathrm{Im}|<\infty$ on the image the reduction actually uses (equivalently, the bound on $T$).
   For SAT under a plain $U$: can paddability force the YES-compressible outputs at threshold $s$ into a subset of
   $\{x:C_U(x)\le s\}$ of size $o(2^s)$, uniformly in $s$? If so the uniform proof transfers. [MKP-A, Thm. D] shows
   this fails for generic decidable $L$.
3. **NISZK equivalence (the second sentence, prefix-free).** Is $\mathcal C_{\rm pf}(U)$ equal to decidable coNISZK
   (Section 5.3)? Candidate routes: rerun [GK-E, Lemma 7.7] with a first violation across all lengths under a constant
   header, aiming at an $O(1)$ error in [GK-E, Eq. (8)] on NO instances; or a distance-from-uniform test, which would
   need a polarization for Statistical Difference from Uniform at constant thresholds that stays in NISZK. Together
   with the converse direction (whose $\omega(\log n)$ gap absorbs the plain/prefix-free difference), a positive answer
   would give the prefix-free form of GK's Theorem 8 at constant gap. Two unverified directions (not checked; each
   needs a proof and an independent check before use):
   - *Small NO error, unconditioned entropy test.* Conjecture: for every optimal prefix-free $U$ and every $L$ with a
     c.e. NO set, if a one-query map has YES success at least a constant $\alpha$ and NO error at most $\beta(n)$, with
     $\beta$ computable and $\beta(n)M(n)\le c_0$ for a constant $c_0$ ($M(n)$ bounding $S$; so NO error $O(1/t_R)$
     would suffice), then $L\in\mathrm{coNISZK}$. Sketch: Claim 3.1 should hold with $\beta(n)$ in place of $\beta$,
     since a strict violation of a computable bound is still semi-decidable. Fix $j=c+1$ and choose $B$ as in (4) with
     $\alpha/2$ in place of $\delta$, so that $|T|\le(\alpha/8)2^m$. Sample a uniform linear $\Gamma$ to $m+t$ bits and
     output $(\Gamma,Y)$, where $Y=0^{m+t}$ if $s\le B$ and $x\in A_s$, $Y$ is uniform if $s\le B$ and $x\notin A_s$, and
     $Y=\Gamma z$ if $s>B$. The predictor of Section 3.3 should give $\mathrm H(Y\mid\Gamma)\le m+3+(1-\alpha)t+\alpha t/8$
     on YES, and the categories of Section 3.3 should give $\mathrm H(Y\mid\Gamma)\ge(1-\beta(n))(m+t)-1$ on NO; with
     $\beta(n)M(n)\le c_0$ the heavy NO mass costs only $O(1)$ bits, so the gap is at least $(7/8)\alpha t-c_0-4$, and
     a threshold $k$ separates for large constant $t$. Entropy Approximation is NISZK-complete [GSV99, verify]; the
     orientation must be checked against its definition there. With the left inclusion of Section 5.3 this would
     give, at every optimal prefix-free $U$: the decidable problems with one-query reductions of constant YES success
     and NO error $O(1/t_R)$ are exactly decidable coNISZK.
   - *Constant thresholds through Statistical Difference from Uniform.* Hash to $m+t-e$ bits instead. On NO inputs the
     leftover hash lemma (light part) should give statistical distance from uniform at most $\beta+2^{-e/2-1}$; on YES
     inputs the set $\{Y=0\}\cup\Gamma(T)$ has small uniform measure and mass at least $\alpha$, so the distance is at
     least $\alpha-o(1)$ for large constants $e$ and $t-e$. Then the complement of every problem in
     $\mathcal C_{\rm pf}(U)$ would Karp-reduce to SDU at thresholds $(\alpha-\varepsilon',\beta+\varepsilon')$, and
     this open problem would reduce to: is SDU at constant thresholds $a>b$ in NISZK? The obstacle is polarization:
     for $a^2>b$ the direct-product step of Sahai–Vadhan [SV03, verify] keeps the uniform side, but the XOR step does
     not. An SDU
     polarization at $a^2>b$ would answer the prefix-free form of the second sentence for two-sided failure below
     $(3-\sqrt5)/2\approx0.38$. The NISZK polarization literature must be checked at source first.
4. **$O(1)$ queries.** Extend Theorem 1 to $k=O(1)$ nonadaptive queries, with a joint Kraft code over heavy $k$-tuples
   and a conditional-entropy test per acceptance pattern. [AFG13, Thm. 11] rules out $k=\Theta(n)$ at some machine.
   Locating the threshold between $O(1)$ and $\Theta(n)$ at one fixed prefix-free machine is open. For Theorem 2 with
   conjunctive $O(1)$ queries, the comparator of Section 4.2 survives (support at most $|\mathcal T|^k$); the open step
   is Section 4.1, since a rank description of a jointly heavy tuple does not give each coordinate its own description
   of length at most $s_i$. An unverified direction (not checked) for monotone combiners in a gap regime: use
   heaviness of each coordinate's marginal law, and let the first-violation search code all marginally heavy pairs of
   the witness under a header that includes the coordinate index, at Kraft cost at most $k$. For the AND combiner, on
   NO inputs $\Pr[\text{every coordinate compressible or heavy}]\le\beta$, and the test $\sum_i\mathrm H(W_i\mid V_i)$
   (one marginal sampler per coordinate) should give at most $k((1-\alpha)t+2+\delta't/4)$ on YES ($\delta'$ a small
   constant fixed with the cutoff, playing
   the role of $\delta$ in (5)) and at least
   $(1-\beta)t-k$ on NO, which separates whenever $1-\beta>k(1-\alpha)$, for example with perfect completeness and any
   $\beta<1$. The symmetric computation for the OR combiner should work whenever $\alpha>k\beta$, for example with
   perfect soundness and any $\alpha>0$. General combiners at constant $k$, and the regime where the factor-$k$ loss of
   the union bound bites, stay open; non-monotone combiners, where coding a heavy query can lower NO acceptance, look
   like the main obstruction.
5. **Is the c.e. NO hypothesis needed?** Let $H$ be the halting problem. For $L=(\bar H,H)$, whose NO set $H$ is c.e.,
   no reduction satisfying (1) exists at any optimal prefix-free $U$: Theorem 1 would put $L$ in SZK, hence in PSPACE,
   and since the promise is total this would make $H$ decidable. Only the other orientation $(H,\bar H)$, whose NO set
   is not c.e., is open. Exhausting the coins turns a one-query randomized polynomial-time reduction into a
   truth-table reduction to $\mathrm{ov}(K_U)$, which [MP02, Thm. 2.7, verify] rules out at some prefix-free $U$. At
   every $U$ this orientation is open.
6. **Time-bounded measures.** Both first-violation searches have unbounded running time and give no KT or circuit-size
   bound on the decoded strings, so neither theorem says anything about MKTP or MCSP.

## 9. Further remarks (unreviewed)

- **One-way functions.** Under the hypothesis of Corollary 1.1, $\mathrm{NP}\subseteq\mathrm{SZK}$. Hirahara and
  Nanashima state, in a non-uniform form and without proof in that section, "If NP ⊆ SZK and NP ⊄ i.o.P/poly, then
  there exists a one-way function" [HN24, §3.1]; combined with Corollary 1.1 this would give: if SAT has a one-query
  constant-gap reduction to $\mathrm{MKP}^{\rm pf}_U$ and $\mathrm{NP}\not\subseteq\mathrm{i.o.P/poly}$, then a one-way
  function exists. We do not reprove the [HN24] statement. The uniform clause of GK's Theorem 5 ("if no one-way
  functions exist, then NP ⊆ BPP") would follow from Corollary 1.1 by the argument Goldberg–Kabanets indicate for
  their Theorem 6.1 Item 2 ("One can also obtain Item 2 of Theorem 6.1 from Theorem 7.1 by combining ideas from
  [Ost91; OW93] and [Nan21]" [GK-E, p. 31]), provided that argument gives the uniform step from SZK membership of SAT
  to $\mathrm{NP}\subseteq\mathrm{BPP}$ under no one-way functions. We have not checked that argument; the derivation
  we have rests on an unpublished lemma, so this clause is **not claimed** here.
- **Auxiliary-input one-way functions (plain).** Suppose SAT satisfies (7) and $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.
  Then the advice-taking ED promise problem produced by Theorem 2 is not in BPP (otherwise
  $\mathrm{SAT}\in\mathrm{BPP/poly}=\mathrm{P/poly}$), so auxiliary-input one-way functions would exist by
  Ostrovsky–Wigderson [OW93, verify; the promise-problem form was not checked]. This gives auxiliary-input one-way
  functions, not one-way functions.
- **Relativization.** As far as we can see, every step of both proofs relativizes: the first-violation search, the
  Kraft code, the minimax advice, the entropy calculus, and ED with oracle gates. If so, the theorems hold relative to
  every oracle (with $K^A_U$, $C^A_U$ and NO sets c.e. in $A$), and no oracle world can contradict them. We know of no
  published oracle with a constant-error one-query reduction from $\mathrm{SAT}^A$ to $\mathrm{MKP}^A$ and
  $\mathrm{NP}^A\not\subseteq\mathrm{coNP}^A/\mathrm{poly}$.
- **Unconditional plain corollary.** $\mathrm{SZK/poly}\subseteq\mathrm{PSPACE/poly}$, and by diagonalization some
  decidable language (in EXPSPACE) lies outside PSPACE/poly. So, given Theorem 2, at every optimal plain $U$ some
  decidable language has no one-query reduction satisfying (7). This is the plain counterpart of Corollary 1.2 with
  PSPACE/poly in place of PSPACE; we have not searched for a published statement.

## 10. Status of each result

Every result already present in version 1 was also covered by the two paper-level checks of version 1 (a
cross-model check and a fresh check given only the paper), which found no mathematical error.

| result | status |
|---|---|
| Theorem 1, Claim 3.1 | proof complete; fresh check and adversarial check, both no mathematical error, repairs applied; the general-threshold proof text, the comparison length, the mixing route and the Kraft argument of Section 5.1 re-derived in a further check |
| Corollaries 1.1, 1.2 | follow from Theorem 1 and the cited inclusions ($\mathrm{SZK}\subseteq\mathrm{AM}\cap\mathrm{coAM}$ and [BHZ87] not read at source) |
| Theorem 2 | proof complete; fresh check and adversarial check, both no mathematical error, repairs applied; the repaired proof text (Section 4.2 constant $B/\lambda$, Section 4.3 mesh, Proposition 2.2) rechecked by derivation and numerically; version 2 makes the quadrature mesh exact and completes the rounding dependencies (Sections 4.3, 4.5, 4.6) |
| Corollary 2.1 | follows from Theorem 2 and cited results; [Yap83] theorem number and [CCHO05] not verified at source |
| Proposition 2.2 | checked with Theorem 2 |
| Corollary 2.3 (version 2) | short proof by mixing, given in full; **proof checked once**, not yet independently checked |
| Section 5.1, Corollary 5.2 | checked; item 1 is [MKP-A, Thm. D] |
| Section 5.3 trivial witnesses | checked with the theorems |
| Section 5.3 prefix-free bracket, left inclusion | short derivation; checked in the two paper-level checks of version 1, whose repairs (integer threshold, computable $e$) are applied |
| Section 5.3 plain bracket | follows from [GK24, Thm. 8] and Theorem 2 |
| Remark 5.4 | first claim is (8) of Section 4.1 up to the header; the last sentence was checked only in the paper-level checks |
| Section 6, NEXP item, the two informal readings and "Reading" | **unreviewed** |
| Section 8 | open problems; the directions marked unverified in items 3 and 4 are not checked |
| Section 9 | **unreviewed**; the BPP clause is not claimed |
| Novelty labels | no published statement found in the searches of Section 7.4; priority not confirmed; the compiler of Theorem 2 may be a new composition, pending [BDRV19] at source (Section 1.4) |

**Changes in version 2.** Abstract: quantifier order in item 3 ($\forall\varepsilon\,\exists U_\varepsilon$, as in
Corollary 5.2), the scope of "behave differently" (general decidable problems; SAT open), and the MKP notation. Section
1.1: Allender–Hirahara–Tirumala's $K$ described correctly (plain by definition, footnote 4), and the hypotheses
matched to Theorems 1 and 2. Corollary 2.3 (general thresholds for plain $K$) added, and former open problem 6
removed. Section 1.2: the role of the summable tail stated precisely. Section 1.3: the "$s\le n$" point corrected, and
"optimal" used throughout. Section 1.4: credit for removing the inverse-polynomial dependence assigned to the right
steps of each proof; novelty of the compiler stated with its prior-art risk; links to the companion paper's open
problems. Proposition 2.2: the c.e. NO hypothesis made explicit. Sections 4.3–4.6: exact uniform quadrature mesh and
step count, complete dependencies of the rounding steps, and local variables renamed to avoid clashes ($u$ for the
Frullani variable, $\nu_i$ for Poisson counts, $D_0$ for the derivative bound, $\Delta$ for the mesh,
$(\sigma_1,\sigma_2)$ for the finite differences). Section 5.2: lightness at NO lengths derived from (8), and the
hard decidable $D$ constructed in one line. Section 5.3: integer threshold and computable $e$ in the prefix-free
bracket. Remark 5.4 tied to (8). Section 6: informal readings marked. Section 7.1: companion results cited
correctly. Section 7.2: the comparison with [SS22, Thm. 30] restricted to threshold combiners (otherwise the
hypotheses are incomparable); the [HW16] sentence corrected. Section 8: the settled orientation of item 5 stated, and
unverified directions added to items 3 and 4. Section 3.3 and Section 4.1: two clarifying remarks.

## References

Theorem and section numbers were checked at source unless marked [verify].

- **[ABK06]** E. Allender, H. Buhrman, M. Koucký. What can be efficiently reduced to the K-random strings? Annals of
  Pure and Applied Logic 138 (2006). Theorems 8 (p. 10), 9, 12, 13, 16 and the remark on p. 18 read in the author copy
  (people.cs.rutgers.edu/~allender/papers/efficient.k.pdf); the journal text was not compared.
- **[AFG13]** E. Allender, L. Friedman, W. Gasarch. Limits on the computational power of random strings. ICALP 2011;
  Information and Computation 222 (2013). Theorem 11 (p. 17) read in the author copy
  (people.cs.rutgers.edu/~allender/papers/limitsk.pdf). Proposition 5 [verify].
- **[AH91]** W. Aiello, J. Håstad. Statistical zero-knowledge languages can be recognized in two rounds. JCSS 42
  (1991). [verify: contents not read]
- **[AHT23]** E. Allender, S. Hirahara, H. Tirumala. Kolmogorov complexity characterizes statistical zero knowledge.
  ITCS 2023, LIPIcs 251, paper 3. §1, footnote 4, §2 (definition of decidable promise problem), Definition 4,
  Theorem 15 and Remark 17 checked.
- **[AHT-E]** The longer version of [AHT23]: author manuscript (people.cs.rutgers.edu/~allender/papers/aht.pdf),
  Theorem 36 and Remark 39 checked; ECCC TR22-127. Journal version, ACM TOCT 18(2) (2026) [verify: not read].
- **[Alt94]** I. Althöfer. On sparse approximations to randomized strategies and convex combinations. Linear Algebra
  and its Applications 199 (1994). [verify]
- **[BDRV19]** I. Berman, A. Degwekar, R. Rothblum, P. N. Vasudevan. Statistical difference beyond the polarizing
  regime. TCC 2019; ECCC TR19-038. Abstract checked only.
- **[BHZ87]** R. Boppana, J. Håstad, S. Zachos. Does co-NP have short interactive proofs? Information Processing
  Letters 25(2) (1987), 127–132. [verify: contents not read]
- **[BM88]** L. Babai, S. Moran. Arthur–Merlin games: a randomized proof system, and a hierarchy of complexity
  classes. JCSS 36 (1988). [verify]
- **[BT06]** A. Bogdanov, L. Trevisan. On worst-case to average-case reductions for NP problems. SIAM J. Computing 36
  (2006). [verify]
- **[CCHO05]** J.-Y. Cai, V. Chakaravarthy, L. Hemaspaandra, M. Ogihara. Competing provers yield improved Karp–Lipton
  collapse results. Information and Computation 198(1) (2005). [verify: Corollary 5.7 and its $k=1$ reading not
  checked]
- **[FF93]** J. Feigenbaum, L. Fortnow. Random-self-reducibility of complete sets. SIAM J. Computing 22 (1993).
  [verify]
- **[For89]** L. Fortnow. The complexity of perfect zero-knowledge. In Advances in Computing Research 5 (1989),
  327–343. [verify: contents not read]
- **[GK24]** H. Goldberg, V. Kabanets. Consequences of randomized reductions from SAT to time-bounded Kolmogorov
  complexity. APPROX/RANDOM 2024, LIPIcs 317, paper 51. Theorems 5, 6, 8, §4.4 and §6 open question 4 (p. 51:16)
  checked.
- **[GK-E]** The full version of [GK24]: ECCC TR24-120. §1.1, §2.1, Definitions 2.1, 2.7, 2.18, Theorems 1.4, 1.5, 6.1,
  7.1, 7.4, Lemma 7.7 with proof, footnotes 8 and 9, p. 31 (remark on Item 2 of Theorem 6.1), §9 open question 4
  checked. Theorem 7.3 [verify].
- **[Gol26]** H. Goldberg. Possible worlds, learning, and meta-complexity. PhD thesis, Simon Fraser University, 2026
  (summit.sfu.ca/item/40665). Unrefereed. Theorems 150, 164, 167, footnote 9 (p. 151) and §10.1 checked.
- **[GS86]** S. Goldwasser, M. Sipser. Private coins versus public coins in interactive proof systems. STOC 1986.
  [verify]
- **[GSV98]** O. Goldreich, A. Sahai, S. Vadhan. Honest-verifier statistical zero-knowledge equals general statistical
  zero-knowledge. STOC 1998. Theorem 2 and the §1 remark on promise problems checked in the author copy
  (wisdom.weizmann.ac.il/~oded/PSX/gsv.pdf).
- **[GSV99]** O. Goldreich, A. Sahai, S. Vadhan. Can statistical zero knowledge be made non-interactive? Or on the
  relationship of SZK and NISZK. CRYPTO 1999. [verify: cited for the NISZK-completeness of Entropy Approximation and
  the definition of SDU; not read]
- **[GV99]** O. Goldreich, S. Vadhan. Comparing entropies in statistical zero knowledge with applications to the
  structure of SZK. CCC 1999; ECCC TR98-063. Definition 1.1, Theorem 1.3 and p. 3 checked in the author copy
  (wisdom.weizmann.ac.il/~oded/PSX/gv2.pdf).
- **[HN24]** S. Hirahara, M. Nanashima. One-way functions and zero knowledge. STOC 2024; ECCC TR24-063. §3.1 checked in
  the ECCC version.
- **[HW16]** S. Hirahara, O. Watanabe. Limits of minimum circuit size problem as oracle. CCC 2016, LIPIcs 50, paper 18.
  Theorem 1.2 checked.
- **[LY94]** R. Lipton, N. Young. Simple strategies for large zero-sum games with applications to complexity theory.
  STOC 1994. [verify]
- **[MKP-A]** Plain-K MKP reductions at constant error: SZK bounds, constructed machines, and Goldberg–Kabanets
  question 4. Draft, December 2026, this directory (`mkp_reductions_gk_q4.md`). Unrefereed; Theorems A, B, D,
  Corollaries A.1 and E, §5.2, §7 items 4 and 8, §8 item 6.
- **[MP02]** An. A. Muchnik, S. Positselsky. Kolmogorov entropy in the context of computability theory. Theoretical
  Computer Science 271 (2002). [verify: cited through ABK06, p. 18; not read]
- **[Nan21]** M. Nanashima. On basing auxiliary-input cryptography on NP-hardness via nonadaptive black-box
  reductions. ITCS 2021. [verify: cited only through GK-E, p. 31]
- **[Ost91]** R. Ostrovsky. One-way functions, hard on average problems, and statistical zero-knowledge proofs.
  Structure in Complexity Theory 1991. [verify: cited only through GK-E and HN24]
- **[OW93]** R. Ostrovsky, A. Wigderson. One-way functions are essential for non-trivial zero-knowledge. ISTCS 1993.
  [verify: contents not read]
- **[SS22]** M. Saks, R. Santhanam. On randomized reductions to the random strings. CCC 2022, LIPIcs 234, paper 29.
  Theorems 3, 30, 39, Corollary 32 and footnote 4 checked.
- **[SV03]** A. Sahai, S. Vadhan. A complete problem for statistical zero knowledge. Journal of the ACM 50(2) (2003).
  [verify: polarization lemma; not read]
- **[Yap83]** C. Yap. Some consequences of non-uniform conditions on uniform classes. Theoretical Computer Science 26
  (1983), 287–300. Abstract checked; theorem number [verify].
