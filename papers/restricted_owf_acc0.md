# A locality-three permutation against constant-depth decoders with oracle gates: near-linear hardness for AC⁰[pʳ], the ACC⁰ boundary, and restricted symmetry of information


Draft of 15 December 2026, version 1.

**Status.** Draft. It has had in-house automated review only and no external peer review. It is not machine-checked.
The underlying proofs passed in-house automated reviews: a cross-model review, independent fresh reviews of the
final argument, and an independent wiring check. Small instances were also checked by exhaustive computation: all
4,096 images of one block at $h=2$, the masked products and mask bijections at $h=2,3$, and the two-shear step on all
inputs at three steps. This write-up was produced afterwards and has not had a separate review. An outside expert
should read it before any result here is claimed. Nothing here proves or refutes the existence of one-way functions
against polynomial-time adversaries. Every permutation in this note can be inverted in polynomial time.

Citations marked [verify] were not confirmed at source.

## Abstract

A *companion draft in this repository* (`fixed_clock_soi_owf.md`) studies the same-clock symmetry-of-information
gap $G=K(x\mid y)+K(y)-K(x,y)$ for time-bounded probabilistic Kolmogorov complexity. It measures fixed-clock evidence
for one-way functions by a ratio (gap exponent)/(1 + sampler exponent + tail exponent). Here the Turing clock is
replaced by a **restricted decoder**: a constant-depth circuit family of polynomial size $n^d$, drawn from AC⁰,
AC⁰[$P$] or ACC⁰, which may also contain a bounded number $q$ of **arbitrary one-bit gates** (oracle answers). This
note defines everything it uses and does not depend on the companion draft.

1. **Oracle gates (Lemma 3.1).** Let $X$ be uniform and $Y=f(X)$ for a permutation $f$. Suppose every ordinary circuit
   of the given depth and size inverts $f$ on at most a $2^{-H}$ fraction. Then, outside an event of probability
   $O(2^{-v})$, every admitted decoder satisfies $G+q\ge H-2v-O(1)$. So $q$ oracle answers cost at most $q$ bits of gap.
2. **Warm-up (Theorem 1).** For the adjacent-XOR permutation, Håstad's correlation bound gives
   $H=\Omega_{\Delta,d}(n/(\log n)^{\Delta+1})$ against AC⁰. The restricted ratio is infinite, even with
   $q=n^{1-\epsilon}$ oracle gates.
3. **One permutation for all prime powers (Theorem 2).** We give one explicit permutation $\Phi_n$ on $\{0,1\}^n$.
   Each output bit is a polynomial of degree at most 2 over $\mathbb F_2$ in at most three input bits. For every fixed
   prime power $P$, depth $\Delta\ge1$ and size exponent $d$, every AC⁰[$P$] circuit of depth $\Delta$ and size $n^d$
   inverts $\Phi_n$ on at most a $2^{-H}$ fraction, where
   $$H=\Omega_{P,\Delta,d}\bigl(n/(\log n)^{2\Delta-2}\bigr).$$
   So the restricted ratio against AC⁰[$P$] is infinite, unconditionally, with up to $n^{1-\epsilon}$ oracle gates.
4. **The ACC⁰ boundary (Theorem 3).** For the same $\Phi$, consider the property that the gap exceeds every
   $c\log n$ against all ACC⁰ decoders with $O(\log n)$ oracle gates. This property holds **at infinitely many
   lengths** iff $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{ACC}^0$. It holds **at all large lengths** iff
   $\oplus\mathrm L/\mathrm{poly}\not\subseteq\text{io-}\mathrm{ACC}^0$. Both separations are open circuit lower
   bounds.

These results concern restricted decoders only. They do not bear on one-way functions in the usual sense, nor on the
unrestricted ratio of the companion draft (Section 1.3). The statements are new as far as we found. The techniques
are standard: Håstad's correlation bound, the Razborov–Smolensky polynomial method, and Kilian / Ishai–Kushilevitz
randomization of matrix products. Section 9 sets out the prior art, including some we could not rule out.

## 1. Introduction

### 1.1 Background and motivation

Symmetry of information (SoI) says that $K(x,y)\approx K(y)+K(x\mid y)$ up to logarithmic terms. For time-bounded
complexity, Hirahara, Ilango, Lu, Nanashima and Oliveira (STOC 2023) proved the following. Infinitely-often one-way
functions fail to exist iff same-clock average-case SoI holds for $\mathrm{pK}^t$ over every samplable distribution,
at clocks $t\ge p$, with $p$ depending on the distribution. The companion draft turns this into a number. It defines
the ratio $\min(d,\alpha)/(1+e+a)$ of a sampler running in time $n^e$ whose gap at clock $n^d$ exceeds
$\alpha\log n$ with probability $n^{-a}$. It shows that ratios tending to infinity are equivalent to ioOWFs, and it
proves relativization and algebrization barriers for this.

This note asks the same question with the decoder restricted. The program that prints $x$ from $y$ (and $y$, and
$(x,y)$) is no longer a clocked Turing machine. It is a constant-depth circuit family of polynomial size from a fixed
class, and it may have a few gates of unlimited power. The gap lower bound then reduces to an **average-case
inversion lower bound for the restricted class** (Lemma 3.1). We give an explicit witness, local and of degree two,
whose inversion is provably hard for AC⁰ and for every AC⁰[$P$]. For ACC⁰ we show that this witness works exactly
when a named open circuit lower bound holds.

### 1.2 Results

Definitions are in Section 2. Here $\Delta$ is the depth, $n^d$ the size, $q$ the number of arbitrary one-bit gates,
and $G$ the gap of an admitted decoder (Section 2.2).

**Lemma 3.1 (counting with oracle gates).** Let $f$ be a permutation of $\{0,1\}^n$. Suppose every ordinary circuit of
depth $\Delta$ and size $n^d$ over the basis inverts $f$ on at most a $2^{-H}$ fraction of $\{0,1\}^n$. Let $X$ be
uniform and $Y=f(X)$. Then for every admitted decoder with at most $q$ arbitrary gates, and every $v\ge0$, outside an
event of probability $O(2^{-v})$,
$$P(X\mid Y)+q\ge H-v-O(1),\qquad G(X,Y)+q\ge H-2v-O(1).$$

**Theorem 1 (adjacent XOR, warm-up; Section 4).** Let $A_n(x)=(x_1,x_1\oplus x_2,\ldots,x_{n-1}\oplus x_n)$. For
fixed $\Delta,d$, every AC⁰ circuit of depth $\Delta$ and size $n^d$ inverts $A_n$ on at most a
$2^{-H}$ fraction, where $H=\Omega_{\Delta,d}(n/(\log n)^{\Delta+1})$. Hence, for decoders of depth $\Delta\ge2$ with
$q\le H/4$ arbitrary gates, $G\ge H/2-O(1)$ outside probability $O(2^{-H/8})$. The restricted AC⁰ ratio is
infinite. This includes $q=n^{1-\epsilon}$ for any fixed $0<\epsilon<1$.

**Theorem 2 (one local permutation for every prime power; Sections 5 and 8).** There is an explicit family
$\Phi_n$ of permutations of $\{0,1\}^n$ with these properties. Every output bit is a polynomial of degree at most 2
over $\mathbb F_2$ in at most three input bits. $\Phi_n$ is computable in time $O(n^3)$ by a multitape Turing
machine. The inverse $\Phi_n^{-1}$ is computable in polynomial time, and each of its bits is in $\oplus\mathrm
L/\mathrm{poly}$.

(a) For fixed $\Delta,d$, every AC⁰ circuit of depth $\Delta$ and size $n^d$ inverts $\Phi_n$ on at most a
    $2^{-\Omega_{\Delta,d}(n/(\log n)^{\Delta+1})}$ fraction.

(b) For every fixed prime power $P=p^r$, every $\Delta\ge1$ and every $d$, every AC⁰[$P$] circuit of depth $\Delta$
    and size $n^d$ inverts $\Phi_n$ on at most a $2^{-H}$ fraction, where $H=\Omega_{P,\Delta,d}(n/(\log n)^{2\Delta-2})$.

(c) Hence, for every fixed prime power $P$ and every depth $\Delta\ge2$, the following holds for AC⁰[$P$] decoders
    with $q\le H/4$ arbitrary gates. With $X$ uniform and $Y=\Phi_n(X)$, we have $G\ge H/2-O(1)$ outside probability
    $O(2^{-H/8})$, at every large length. The restricted AC⁰[$P$] ratio is infinite, including for $q=n^{1-\epsilon}$.

The construction of $\Phi$ does not depend on $\Delta$, $d$ or $P$.

**Theorem 3 (the ACC⁰ boundary; Section 7).** Let $\mathcal L$ be the class of languages with polynomial-size parity
branching programs; it equals $\oplus\mathrm L/\mathrm{poly}$ (Section 2.4). For $\Phi$ the following are
equivalent:

1. $\mathcal L\not\subseteq\mathrm{ACC}^0$.
2. For every fixed depth, size exponent, modulus and constant $b>0$, at infinitely many $n$ every ordinary circuit of
   that kind inverts $\Phi_n$ on less than an $n^{-b}$ fraction.
3. For every sufficiently large fixed depth and size exponent, every fixed modulus, every $q=O(\log n)$ and all
   constants $c,a>0$, there are infinitely many $n$ such that every admitted decoder has
   $\Pr[G(X,\Phi_n(X))>c\log n]\ge1-n^{-a}$. The lengths are common to all decoders. The exceptional inputs may
   depend on the decoder, which could otherwise hardwire any single input.

The following three statements are again equivalent: item 1 with $\mathrm{ACC}^0$ replaced by
$\text{io-}\mathrm{ACC}^0$, and items 2 and 3 with "infinitely many $n$" replaced by "all sufficiently large $n$".
In short:

- the gap at infinitely many lengths $\iff\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{ACC}^0$;
- the gap at almost all lengths $\iff\oplus\mathrm L/\mathrm{poly}\not\subseteq\text{io-}\mathrm{ACC}^0$.

Both separations are open. The equivalence concerns this one sampler.

**Proposition 8.3 (the trace permutation alone).** Let $F$ be the component of $\Phi$ defined in Section 5.1. For each
fixed prime $p$, every AC⁰[$p$] circuit of depth $\Delta$ and size $n^d$ inverts $F_n$ on at most a $2^{-H}$
fraction, with $H=\Omega_{p,\Delta}(n^{1/(8(\Delta+20))})$. This bound is weaker than Theorem 2. We include it because
it shows that the trace permutation needs no direct-product partner to be hard for every prime.

### 1.3 What these results show and do not show

- **No bearing on one-way functions.** $\Phi$, $F$ and $A$ are inverted in polynomial time (Lemma 5.1 gives the
  inverse recurrence). With a clocked decoder as in the companion draft, a program of constant length that runs the
  inverse gives $\mathrm{pK}^{t}(x\mid\Phi(x))=O(1)$ once the clock exceeds the inverse's running time. Since
  $\mathrm{pK}^t(y)\le\mathrm{pK}^t(x,y)+O(1)$, the same-clock gap of these samplers is then $O(1)$ on every pair
  (simple observation). The infinite ratios of Theorems 1 and 2 are statements about restricted decoders. They give
  no information about the unrestricted ratio $R_\emptyset$ of the companion draft, about ioOWFs, or about
  P vs NP. In particular they do not contradict, and are not evidence for, either answer to those questions.
- **AC⁰ and AC⁰[$P$] are settled for this witness, unconditionally (Theorems 1 and 2).** The proofs use two circuit
  lower-bound methods: Håstad's correlation bound and Razborov–Smolensky approximation. Lemma 3.1 converts any
  average-case inversion lower bound into a gap lower bound, losing one bit per oracle answer. It does no work beyond
  that conversion.
- **For ACC⁰ the boundary is exactly a named open circuit lower bound (Theorem 3).** The io gap for $\Phi$ is
  equivalent to $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{ACC}^0$. The almost-everywhere gap is equivalent to
  $\oplus\mathrm L/\mathrm{poly}\not\subseteq\text{io-}\mathrm{ACC}^0$. Since
  $\mathrm{NC}^1\subseteq\mathrm L/\mathrm{poly}\subseteq\oplus\mathrm L/\mathrm{poly}$, the first separation would
  follow from $\mathrm{NC}^1\not\subseteq\mathrm{ACC}^0$. As far as we know that is open. The known ACC⁰ lower bounds
  (Williams [Wil14]; Murray–Williams [MW18]) are for $\mathrm{NEXP}$ and $\mathrm{NQP}$, and are not known to reach
  $\oplus\mathrm L/\mathrm{poly}$. So Theorem 3 neither proves nor refutes the ACC⁰ gap. It identifies the gap with a
  separation that is a standing open problem.
- **Theorem 3 is about one sampler.** If $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{ACC}^0$, the restricted
  ACC⁰ ratio is infinite (witnessed by $\Phi$). The converse direction shows only that **this** witness fails when
  $\oplus\mathrm L/\mathrm{poly}\subseteq\mathrm{ACC}^0$. Whether some other polynomial-time sampler gives an infinite
  ACC⁰-restricted ratio unconditionally is open. We do not claim it is equivalent to any separation.
- **Oracle gates.** A decoder may use up to $q$ gates of unlimited power. Their answers can depend on one another. The
  price is additive: $G+q\ge H-2v-O(1)$. Hence $q$ up to $n^{1-\epsilon}$ is harmless for AC⁰ and AC⁰[$P$], and
  $q=O(\log n)$ is harmless in the ACC⁰ equivalence. Some bound on $q$ is necessary: $n$ unrestricted answers can
  output the whole preimage.
- **Modelling choices.** The decoder family is fixed before the sample. The gap is required against every admitted
  decoder. Admitted decoders carry fixed literal and graph formats (Section 2.2). The lower bounds on the conditional
  and marginal costs need no formats. The joint upper bound used in the gap does need them. These choices avoid
  assuming a universal evaluator of the same depth, which would not exist for fixed-depth classes.

### 1.4 What is new and what is not

- **Lemma 3.1.** A counting argument in the style of incompressibility. The oracle-gate accounting (enumerate all
  $2^q$ answer vectors; consistency is not needed) is elementary. As far as we found, the statement as a gap bound is
  new.
- **Theorem 1.** The inversion lower bound is known. The permutation is Håstad's NC⁰ one-way permutation against AC⁰
  [Hås87] (as presented in [Vas18, §1, p. 18]; [Hås87] itself was not opened [verify]). The exponent is Håstad's
  correlation bound [Hås14, Corollary 3.2], checked at source. The verified-parity reduction appears in
  Degwekar–Vaikuntanathan–Vasudevan [DVV16] (full version, Appendix A [verify: not opened; the ePrint copy was not
  accessible]). New here: the tradeoff with arbitrary one-bit answers and the gap interpretation. This is a new
  statement with a known technique.
- **Theorem 2.** As far as we found, a new result with known techniques: Razborov–Smolensky approximation, Lucas's
  theorem for prime-power moduli, a direct-product dimension count, and correlated resampling (Section 8.6). The total-excess
  dimension estimate (Lemma 8.4) also appears as a theorem in a public, unrefereed Lean library [CSF] (Section 9).
  **Prior-art risk:** we did not check the literature on direct-product and XOR lemmas for low-degree polynomials and
  AC⁰[$p$] (e.g. Viola–Wigderson [VW08] [verify]). Part (b) might follow from, or be close to, a known direct-product
  theorem. The locality-three trace permutation itself is not something we found stated.
- **Theorem 3.** As far as we found, a new result with known techniques. One direction runs as follows: a separation
  gives hardness of a local function. This is the ACC⁰ analogue of Degwekar–Vaikuntanathan–Vasudevan, who obtain
  infinitely-often one-way functions in NC⁰ against NC¹ from $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{NC}^1$
  [Vas18, Theorem 26 and Remark 13, p. 128]. Their generic theorem assumes that the adversary class "can compute
  arbitrary thresholds" (Theorem 26, hypothesis 5), so it does not apply to ACC⁰ as stated. We use a **search**
  self-reduction with a local check, which needs no threshold. The masking is the randomization of iterated matrix
  products due to Kilian [Kil88] [verify] and, with unitriangular matrices, Ishai–Kushilevitz [IK00] (as presented in
  [Vas18, Construction 4.3.1]). Chen and Ren use random self-reducibility of a $\oplus$L-complete problem in the
  opposite direction, for ACC⁰ lower bounds [CR20] [verify: §1.3.3 not opened; the abstract was checked]. The
  converse direction (containment refutes the gap) is a direct construction.

**Reach.** Theorems 1 and 2 are precision results for restricted decoders. Theorem 3 is a route result: it reduces the
ACC⁰ case for this witness to a named separation. None of them is a route to one-way functions against
polynomial-time adversaries.

## 2. Definitions and conventions

Logarithms are to base 2. $\mathbb F_2$ is the binary field.

### 2.1 Circuits and oracle gates

Circuits are nonuniform. They have unbounded fan-in AND and OR gates, and NOT gates that are free (they do not count
towards depth). Where stated, they also have $\mathrm{MOD}_m$ gates for **one fixed modulus $m$**. A
$\mathrm{MOD}_m$ gate outputs 1 iff the number of its inputs equal to 1 is $\not\equiv0\pmod m$. Since NOT is free,
the opposite convention gives the same classes. Depth is the largest number of AND, OR and MOD gates on an
input-output path. Size is the number of gates (wires may be included in the count; nothing changes).

- $\mathrm{AC}^0$: fixed depth, polynomial size, no MOD gates.
- $\mathrm{AC}^0[m]$: also $\mathrm{MOD}_m$ gates.
- $\mathrm{ACC}^0=\bigcup_m\mathrm{AC}^0[m]$, where each family has one fixed modulus and one fixed depth.
- For a class $\mathcal C$ of language families, $\text{io-}\mathcal C$ is the class of languages $L$ for which some
  family in $\mathcal C$ computes $L$ correctly on **all** inputs of length $N$, for infinitely many $N$.

If $m\mid m'$, a $\mathrm{MOD}_m$ gate is simulated by a $\mathrm{MOD}_{m'}$ gate that reads each input $m'/m$
times. So circuits over moduli $m$ and $2$ are circuits over $\mathrm{lcm}(m,2)$ with the same depth.

**Oracle gates.** A *$(\Delta,q)$-circuit* is an ordinary circuit that may also contain at most $q$ **arbitrary
gates**. Each computes an arbitrary Boolean function of its inputs, and its inputs may include outputs of other
arbitrary gates. We require that replacing the output of every arbitrary gate by a constant yields an ordinary circuit
of depth at most $\Delta$. The usual fixed-depth model is the case $q=0$. The arbitrary gates model a bounded number
of oracle answers that are not computed by the circuit. No gate is shared between different executions as mutable
state.

### 2.2 Decoders, costs and the gap

Fix a basis (AC⁰, AC⁰[$m$]), a depth $\Delta$, a size exponent $d$ and a gate budget $q=q(n)$. A **decoder** is a
family which, for each $n$, each $j\in\{0,\ldots,3n\}$ and each task in {conditional, marginal, joint}, specifies a
$(\Delta,q)$-circuit $C^{\mathrm{task}}_{n,j}$ of size at most $n^d$. Its inputs are:

- a program $w\in\{0,1\}^j$;
- a public random string $r\in\{0,1\}^{n^d}$;
- for the conditional task, a condition $y\in\{0,1\}^n$.

It outputs $n$ bits (marginal and conditional) or $2n$ bits (joint). Unused inputs may be ignored. The costs are
$$P(x\mid y)=\min\Bigl\{j:\Pr_r\bigl[\exists w\in\{0,1\}^j:\ C^{\mathrm{cond}}_{n,j}(w,r,y)=x\bigr]\ge2/3\Bigr\},$$
and analogously $P(y)$ (marginal) and $P(x,y)$ (joint, on the $2n$-bit pair). All three tasks have the same size
budget $n^d$. The **gap** is
$$G(x,y)=P(x\mid y)+P(y)-P(x,y).$$
This mirrors $\mathrm{pK}^t$ (public randomness, success $2/3$, exact program length), with the clock replaced by
circuit size. The decoder is fixed before the sample is drawn.

**Admitted decoders.** Let $f_n$ be a length-preserving function. A decoder is *admitted for $f$* if it contains the
following formats:

- literals: $C^{\mathrm{cond}}_{n,n}(w,r,y)=w$, $C^{\mathrm{marg}}_{n,n}(w,r)=w$ and $C^{\mathrm{joint}}_{n,2n}(w,r)=w$;
- the graph: $C^{\mathrm{joint}}_{n,n}(w,r)=(w,f_n(w))$.

So $P(x\mid y)\le n$, $P(y)\le n$ and $P(x,f_n(x))\le n$. The graph format needs enough depth to compute $f_n$. For
the maps of this note (locality three), depth 2 suffices. The lower bounds on $P(x\mid y)$ and $P(y)$ below hold for
every decoder, with or without formats. Only the gap conclusion uses the joint upper bound. We use formats instead of
minimizing over circuit descriptions after seeing $x$: that would require a universal evaluator of the same depth,
which fixed-depth classes do not have.

### 2.3 The restricted ratio

Fix a basis $\mathcal C$, a depth $\Delta$ and a gate budget $q(n)$. Let $D$ be a sampler that runs in time $O(n^e)$
and outputs pairs $(x,y)\in\{0,1\}^n\times\{0,1\}^n$. Call $(d,\alpha,e,a,D)$ *admissible* if
$\Pr_{(x,y)\sim D_n}[G(x,y)>\alpha\log n]\ge n^{-a}$ for **every** admitted decoder of basis $\mathcal C$, depth
$\Delta$, size $n^d$ and at most $q(n)$ arbitrary gates, at infinitely many $n$. These lengths are common to all such
decoders. The **restricted ratio** is
$$R_{\mathcal C,\Delta,q}=\sup\Bigl(\{1\}\cup\Bigl\{\tfrac{\min(d,\alpha)}{1+e+a}:(d,\alpha,e,a,D)\text{ admissible}\Bigr\}\Bigr).$$
This is the definition of the companion draft, with the clock $n^d$ replaced by the size $n^d$ and the universal
machine replaced by "every admitted decoder". Requiring the gap against every decoder is the strong convention. If a
single sampler of exponent $e$ has $G>\alpha\log n$ with $\alpha\ge d$ on probability at least $1/2$ at infinitely
many $n$, for each large $d$, then $R_{\mathcal C,\Delta,q}=\infty$. The inversion equivalences of the companion
draft are **not** used inside the circuit class. The restricted ratio is a separate quantity.

### 2.4 Parity branching programs and $\oplus\mathrm L/\mathrm{poly}$

A **parity branching program** on $m$ input bits is a layered directed acyclic graph with a source and a sink. Each
edge is labelled by a constant or a literal ($z_i$ or $\neg z_i$). On input $z$ it outputs the parity of the number
of source-to-sink paths all of whose labels are true. Its size is the number of vertices. Let $\mathcal L$ be the
class of languages computed by polynomial-size parity branching programs.

$\mathcal L=\oplus\mathrm L/\mathrm{poly}$. This identification is standard [Dam90; KW93] [verify: not opened]; here
is the short argument. Given a $\oplus$L machine with advice, clocked so that every path halts in polynomial time,
its configuration graph, stamped with the time, is a layered DAG. Its edges are labelled by the input bit read, or by
a constant. Its accepting-path count is the path count. Conversely, a logspace nondeterministic machine with the
program as advice walks from the source, guessing edges and checking labels, and accepts at the sink. All theorems
below are stated for $\mathcal L$, so they do not depend on this identification.

## 3. The counting step

**Lemma 3.1.** Let $f$ be a permutation of $\{0,1\}^n$. Let $X$ be uniform and $Y=f(X)$. Suppose every ordinary
circuit of depth $\Delta$ and size $n^d$ over the basis outputs $f^{-1}(y)$ on at most a $2^{-H}$ fraction of
$y\in\{0,1\}^n$. Then for every decoder with at most $q$ arbitrary gates and every integer $s\ge0$:
$$\Pr[P(X\mid Y)\le s]\le3\cdot2^{s+q-H},\qquad\Pr[P(Y)\le n-v]\le3\cdot2^{-v}\quad(v\ge0).\tag{3.1}$$
Consequently, outside an event of probability $O(2^{-v})$,
$$P(X\mid Y)+q\ge H-v-O(1),\qquad G(X,Y)+q\ge H-2v-O(1)\ \text{ for admitted decoders.}\tag{3.2}$$

*Proof.* Conditional bound. Fix a tape $r$, a length $j\le s$, a program $w\in\{0,1\}^j$ and a vector
$\mathbf a\in\{0,1\}^q$ of answers. Replace the arbitrary gates of $C^{\mathrm{cond}}_{n,j}$ by the constants
$\mathbf a$, and hardwire $w$ and $r$. The result is an ordinary circuit of depth at most $\Delta$ and size at most
$n^d$ in the input $y$. So it outputs $f^{-1}(y)$ on at most a $2^{-H}$ fraction of $y$. On any input, the true
output of $C^{\mathrm{cond}}_{n,j}(w,r,y)$ equals the output of the circuit obtained with $\mathbf a$ equal to the
actual answers on that input. So the set of $y$ for which some $w$ of length at most $s$ prints $f^{-1}(y)$ under $r$
lies in the union, over fewer than $2^{s+1}$ programs and $2^q$ answer vectors, of sets of density at most $2^{-H}$.
The guessed answers need not be consistent with one another. Every $y$ with $P(f^{-1}(y)\mid y)\le s$ lies in this
set for at least $2/3$ of the tapes. Averaging over $r$ gives
$\tfrac23\Pr[P(X\mid Y)\le s]\le2^{s+1+q-H}$.

Marginal bound. $Y$ is uniform because $f$ is a permutation. For a fixed tape, each program yields exactly one output,
with every gate in place, so no answer vectors are needed. There are fewer than $2^{n-v+1}$ programs of length at most
$n-v$. A string with $P(y)\le n-v$ is output for at least $2/3$ of the tapes, so there are at most
$\tfrac32\cdot2^{n-v+1}$ such strings.

For (3.2), take $s=H-q-v-2$ in the first bound. Combine it with the second bound and with $P(X,Y)\le n$ (the graph
format). A negative threshold is trivially fine. $\square$

**Remarks.** (i) Answers can equally be supplied as extra existential program bits to a decoder with those gates cut
out; nothing computes their values. (ii) Some bound on $q$ is necessary: with $n$ arbitrary gates, a decoder can
output every bit of $f^{-1}(y)$ directly, and then $P(X\mid Y)=0$.

## 4. Warm-up: adjacent XOR (proof of Theorem 1)

Let $A_n(x)_1=x_1$ and $A_n(x)_i=x_{i-1}\oplus x_i$ for $i>1$. The inverse is given by prefix parities:
$x_i=y_1\oplus\cdots\oplus y_i$. Let $C$ be an AC⁰ circuit of depth $\Delta$ and size $S\le n^d$ that inverts on a
fraction $\epsilon$. For $b\in\{0,1\}$ define the predicate
$$\Pi_b(y)=[A_n(C(y))=y]\wedge[C(y)_n=b].$$
Each local check $y_i=C(y)_{i-1}\oplus C(y)_i$ is a CNF on three bits. The common AND absorbs the last-bit test, so
$\Pi_b$ has depth at most $\Delta+2$ and size $S+O(n)$. If $\Pi_b(y)=1$ then $C(y)=A_n^{-1}(y)$, so
$b=C(y)_n=y_1\oplus\cdots\oplus y_n$. Hence the accepting set of $\Pi_b$ lies inside one parity class, and
$\Pr[\Pi_0]+\Pr[\Pi_1]=\epsilon$.

In the convention of Håstad [Hås14, Definition 2.4], $g$ has correlation $c$ with $h$ iff $\Pr[g=h]=(1+c)/2$. If an
indicator $\Pi$ is supported in one parity class, then
$\Pr[\Pi=\oplus]-\Pr[\Pi\ne\oplus]=\pm2\Pr[\Pi]$, because parity has mean zero in sign form. So the absolute
correlation is twice the density. Complementing the output does not change depth or size. [Hås14, Corollary 3.2]
(checked at source) states that the correlation with parity of any depth-$d$ circuit of size $S$ is at most
$2^{-c_dn/(\log S)^{d-1}}$, with $c_d>0$ depending only on $d$. Applied with depth $\Delta+2$, it gives
$$\epsilon\le2^{-\Omega_{\Delta,d}(n/(\log n)^{\Delta+1})}.$$
Take $H$ equal to this exponent in Lemma 3.1. If $q\le H/4$ and $v=H/8$, then $G\ge H/2-O(1)$ outside probability
$O(2^{-H/8})$. The sampler $x\mapsto(x,A_n(x))$ runs in linear time at every length and for every $d$. The joint
graph format needs depth 2. So for every fixed $\Delta\ge2$ and every $d$, at all large $n$, the gap exceeds
$d\log n$ with probability above $1/2$. Hence $R_{\mathrm{AC}^0,\Delta,q}=\infty$, including for
$q=n^{1-\epsilon}$. $\square$

## 5. The permutations

### 5.1 The trace permutation $F$

Write $U_h$ for the group of $h\times h$ upper unitriangular matrices over $\mathbb F_2$. A **block** with parameter
$h$ consists of the following bits:

- for $i=1,\ldots,h$ and $1\le r<s\le h$: bits $b_{irs}$, the strict upper entries of a matrix $M_i\in U_h$;
- vectors $z_0,z_1,\ldots,z_h\in\mathbb F_2^h$;
- for each $b_{irs}$, two further bits $w_{irs}$ and $v_{irs}$.

So a block has $B_h=3h\binom h2+h(h+1)$ bits. Use the convention $v_{ir,r}:=z_{i-1,r}$. The block map copies every
$b_{irs}$ and $z_0$ to the output, and outputs in addition
$$u_{irs}=w_{irs}\oplus b_{irs}z_{i-1,s},\qquad a_{irs}=v_{irs}\oplus v_{ir,s-1}\oplus w_{irs},\qquad y_{ir}=z_{ir}\oplus v_{ir,h},$$
for $1\le r<s\le h$ and $1\le r\le h$ respectively. The last formula covers $r=h$, where $v_{ih,h}=z_{i-1,h}$. Counting
outputs gives $h\binom h2+h+2h\binom h2+h^2=B_h$.

For a general length $n$, let $h$ be maximal with $hB_h\le n$. $F_n$ applies the block map to $h$ disjoint blocks and
copies the remaining bits. For small $n$, where no $h\ge2$ fits, $F_n$ is the identity. Since $B_h=\Theta(h^3)$, we
have $h=\Theta(n^{1/4})$.

**Lemma 5.1.** $F_n$ is a permutation. Each output bit is affine or quadratic over $\mathbb F_2$ and reads at most three
input bits. In each block, with the convention $z_0=$ the copied vector,
$$z_i=M_iz_{i-1}\oplus\eta_i,\qquad\eta_{ir}=y_{ir}\oplus\bigoplus_{s>r}(a_{irs}\oplus u_{irs}).\tag{5.1}$$
Here $\eta_i$ depends on the image only. In particular, changing only the copied $z_0$ by $e_j$ changes the recovered
$z_h$ by $M_h\cdots M_1e_j$.

*Proof.* Locality is read off. Inversion proceeds in increasing $i$. Given $z_{i-1}$, solve
$w_{irs}=u_{irs}\oplus b_{irs}z_{i-1,s}$, then $v_{irs}=a_{irs}\oplus v_{ir,s-1}\oplus w_{irs}$ in increasing $s$
(starting from $v_{ir,r}=z_{i-1,r}$), then $z_{ir}=y_{ir}\oplus v_{ir,h}$. This left inverse of a map from a finite
set to itself shows bijectivity. Unrolling,
$v_{ir,h}=z_{i-1,r}\oplus\bigoplus_{s>r}b_{irs}z_{i-1,s}\oplus\bigoplus_{s>r}(a_{irs}\oplus u_{irs})$, which gives
(5.1). $\square$

The forward map checks the trace of the iterated product one local equation at a time. Inversion computes the trace.
The right-hand sides $u,a,y$ are arbitrary, so the whole image cube is used.

### 5.2 The shear permutation $S$

Use $T$ steps of five bits each. Step $i$ has a control bit $b_i$, state bits $x_i,y_i$ and auxiliary bits
$v_i,w_i$. The initial state is $x_0=y_0=0$. Output $b_i$ and
$$v_i\oplus b_iy_{i-1},\qquad x_i\oplus x_{i-1}\oplus v_i,\qquad w_i\oplus b_ix_i,\qquad y_i\oplus y_{i-1}\oplus w_i.$$
At a general length, use $T=\lfloor n/5\rfloor$ steps and copy the leftover bits.

**Lemma 5.2.** $S$ is a permutation. Each output reads at most three bits and is affine or quadratic. Inversion solves
successively for $v_i,x_i,w_i,y_i$ using only XOR and products with a copied bit. Suppose two inversions have the same
image bits at step $i$ (control included) and differ in the incoming state by $\delta\in\mathbb F_2^2$. Then the
outgoing states differ by $\Sigma^{b_i}\delta$, where
$$\Sigma=\begin{pmatrix}1&1\\1&0\end{pmatrix}.$$
$\Sigma$ permutes the three nonzero vectors cyclically, and $\Sigma^2+\Sigma+I=0$. Fix any $\mathbb F_2$-linear
bijection $\psi:\mathbb F_2^2\to\mathbb F_4$ that sends some nonzero $\delta_0$ to $1$ and $\Sigma\delta_0$ to $\omega$,
where $\omega^2+\omega+1=0$. Then $\psi(\Sigma\delta)=\omega\psi(\delta)$ for all $\delta$.

*Proof.* Let the outputs at step $i$ be $o_1,\ldots,o_4$. Then $x_i=x_{i-1}\oplus b_iy_{i-1}\oplus o_1\oplus o_2$ and
$y_i=y_{i-1}\oplus b_ix_i\oplus o_3\oplus o_4$. The first shear adds $b_i$ times the old second coordinate to the
first. The second adds $b_i$ times the new first coordinate to the second. For $b_i=1$ the difference map is
$(\delta_x,\delta_y)\mapsto(\delta_x+\delta_y,\delta_x)$, which is $\Sigma$. Direct computation gives
$\Sigma^2+\Sigma=I$. $\psi$ intertwines $\Sigma$ with multiplication by $\omega$ on the basis $\delta_0,\Sigma\delta_0$,
since $\Sigma^2\delta_0=\delta_0+\Sigma\delta_0\mapsto1+\omega=\omega^2$. $\square$

### 5.3 The combined permutation $\Phi$

Split $n=n_1+n_2+n_3$ with $n_1=n_2=\lfloor n/3\rfloor$. Define
$$\Phi_n(x)=\bigl(A_{n_1}(x^{(1)}),\ F_{n_2}(x^{(2)}),\ S_{n_3}(x^{(3)})\bigr).$$
Every output bit is a polynomial of degree at most 2 in at most three input bits. A joint printer needs depth 2 and
linear size. A sequential sampler can compute each output by locating its three input bits, which takes $O(n^3)$ time
on a multitape machine (crudely), so $e=3$. The inverse is computed by prefix XOR, by the recurrence (5.1) and by
Lemma 5.2, in polynomial time.

**Lemma 5.3 (components).** If a circuit of depth $\Delta$ and size $S$ inverts $\Phi_n$ on a fraction $\epsilon$,
then for each component, some circuit of depth $\Delta$ and size $S$ inverts that component on at least an $\epsilon$
fraction.

*Proof.* The images of the three components are independent and uniform. By averaging, fix the other two images so
that the conditional success is at least $\epsilon$, hardwire them, and keep the relevant output bits. $\square$

### 5.4 Locality two is not enough

**Proposition 5.4.** Every permutation of $\{0,1\}^n$ in which each output bit reads at most two input bits is affine
over $\mathbb F_2$, with an affine inverse. Its inverse is computed exactly by depth-1 polynomial-size AC⁰[2] circuits.

*Proof.* Each output bit of a permutation is balanced. The balanced functions of at most two bits are the six
functions $z_1,\neg z_1,z_2,\neg z_2,z_1\oplus z_2,\neg(z_1\oplus z_2)$, all affine. An affine bijection has an affine
inverse. Each bit of the inverse is one MOD₂ gate, possibly negated. $\square$

So locality three is the least locality at which one binary permutation can be hard for AC⁰[$P$] at every prime
power, including $P=2$. In particular adjacent XOR, which has locality two, is easy for AC⁰[2].

## 6. From rare inversion to exact iterated products

Throughout this section, $C$ is an ordinary circuit of depth $\Delta$ and size $S$ over some basis. It inverts $F_n$
on a fraction $\epsilon\ge2^{-h/32}$ of the uniform cube, where $h=h(n)$ is the block parameter. All reductions are
nonuniform: they use parallel copies and hardwired constants.

**Lemma 6.1 (one block, high success).** There is a randomized circuit of depth $\Delta+3$ and size
$\mathrm{poly}(n)(S+1)/\epsilon$, over the same basis, with the following property. On a uniform block image $t$, it
outputs a flag and a candidate. With probability above $0.9$ the flag is set. Whenever the flag is set, the candidate
is the block preimage of $t$.

*Proof.* For block position $i\in[h]$ let $p_i(t)$ be the probability that $C$ gets block $i$ right, given that image
block $i$ equals $t$. The probability is over all other image bits, which are independent and uniform, padding
included. Let $D=\{t:\max_ip_i(t)\ge\epsilon/(2h)\}$, and let $\mu$ be the uniform block measure. Success means every
block is right. If all $h$ image blocks lie in $D$, which has probability $\mu(D)^h$, we bound nothing further.
Otherwise some block $i$ has $t_i\notin D$, and $\Pr[\text{block }i\text{ right}\wedge t_i\notin D]\le\epsilon/(2h)$.
Summing over $i$,
$$\epsilon\le\mu(D)^h+\epsilon/2,$$
so $\mu(D)\ge2^{-1/32-1/h}>0.95$ for large $h$.

On input $t$, for each position $i$ make $\lceil10h/\epsilon\rceil$ independent random completions with $t$ placed
at position $i$. Run $C$ on each, and check the proposed block $i$ against $t$ with the forward equations (one CNF of
constant-width clauses on candidate and input bits). Output the bitwise OR of all verified candidates, and a flag that
is the OR of the verifications. All verified candidates are equal to the unique preimage, since the block map is a
bijection. If $t\in D$, the best position fails all its trials with probability at most
$(1-\epsilon/(2h))^{10h/\epsilon}\le e^{-5}$. So the flag is set with probability at least $0.95(1-e^{-5})>0.9$. The
selection "verified AND candidate bit" merges with the CNF's top AND, and one OR follows. This gives depth $\Delta+3$.
$\square$

**Lemma 6.2 (exact products).** If $C$ has modulus $m$ (or none), there is a deterministic circuit of depth at most
$\Delta+20$ and size $\mathrm{poly}(n)(S+1)/\epsilon$, with modulus $\mathrm{lcm}(m,2)$ (or 2). On **every** input
$A_1,\ldots,A_h\in U_h$ it outputs the product $A_h\cdots A_1$.

*Proof.* Take independent uniform $R_1,\ldots,R_h\in U_h$, put $R_0=I$, and set $M_i=R_iA_iR_{i-1}^{-1}$. For fixed
$A$, the map $R\mapsto M$ is a bijection: solve $R_1=M_1A_1^{-1}$ and then $R_i=M_iR_{i-1}A_i^{-1}$. So the $M_i$ are
independent and uniform. The product telescopes to $M_h\cdots M_1=R_hA_h\cdots A_1$. Fill in a block image with
$b=$ the entries of the $M_i$, a uniform $z_0$, and uniform $u,a,y$. This image is uniform. Run Lemma 6.1 on it, and
again on the same image with bit $j$ of $z_0$ flipped. Each run sees a uniform image, so with probability at least
$0.8$ both flags are set. Then, by Lemma 5.1, the recovered final states differ by $R_hA_h\cdots A_1e_j$. Multiplying
by $R_h^{-1}$ gives column $j$ of the product.

For each $j$, repeat $4h^3$ times with fresh randomness, keep only trials in which both flags are set, and take the
bitwise OR. All kept trials give the same correct column. For a fixed $(A,j)$, the probability that no trial is kept
is at most $0.2^{4h^3}$. There are at most $h\,2^{h\binom h2}\le h2^{h^3}$ pairs $(A,j)$, so one fixing of all
randomness works for every input simultaneously. This includes the completions inside Lemma 6.1.

After fixing, the entries of each $M_i$ are affine forms over $\mathbb F_2$ in the entries of $A_i$, since the masks
are constants. Unmasking with $R_h^{-1}$ is also linear. Both steps use MOD₂ gates. A generous depth count: two layers
for masked inputs, three for Lemma 6.1, two for the difference and unmasking, and two for selection and OR, on top of
$\Delta$. MOD₂ and MOD$_m$ gates merge into MOD$_{\mathrm{lcm}(m,2)}$ gates (Section 2.1). $\square$

**Lemma 6.3 (odd $p$: exact parity without parity gates).** Let $p$ be an odd prime and let $C$ be an AC⁰[$p$]
circuit. Then there is an AC⁰[$p$] circuit of depth at most $\Delta+20$ and size $\mathrm{poly}(n)(S+1)/\epsilon$ that
computes the parity of $h$ bits exactly.

*Proof.* On input $c\in\{0,1\}^h$, take $A_i=I+c_iE_{1h}$, where $E_{1h}$ is a matrix unit. Each masked entry of
$M_i=R_iR_{i-1}^{-1}\oplus c_iR_iE_{1h}R_{i-1}^{-1}$ is a constant or a literal of $c_i$, so no parity gates are
needed. Use column $h$ only. Since $E_{1h}^2=0$, we get $A_h\cdots A_1=I+(\bigoplus_ic_i)E_{1h}$. Since $R_he_1=e_1$,
the final difference before unmasking is
$$R_he_h\oplus\Bigl(\bigoplus_ic_i\Bigr)e_1.$$
Its first coordinate is $\bigoplus_ic_i$ plus a constant (the first entry of $R_he_h$), which is fixed for each trial.
Forming this coordinate takes one two-input XOR, built from AND, OR and NOT. Select by flags and take the OR as
before. The union bound is now over $2^h$ inputs. $\square$

**Lemma 6.4 ($p=2$: MOD₃ from products).** If $C$ is an AC⁰[2] circuit, there is an AC⁰[2] circuit of depth at most
$\Delta+20$ and size $\mathrm{poly}(n)(S+1)/\epsilon$. On $k=\lfloor h/3\rfloor-1$ input bits it outputs the three
indicators of the Hamming weight modulo 3.

*Proof.* Allocate $k+1$ disjoint triples of coordinates numbered $0,\ldots,k$, with later triples at smaller indices.
For $1\le i\le k$ let $A_i$ be the identity plus a block from triple $i-1$ (columns) to triple $i$ (rows). This block
is the cyclic shift of residues by $c_i$, and its entries are constants or literals. It is strictly upper triangular
because triple $i$ has smaller indices. Take the remaining factors to be the identity. Apply the product to the basis
vector of residue $0$ in triple $0$. At step $i$, $A_i$ reads only triple $i-1$ and writes only triple $i$, which is
still zero. So triple $i$ receives the one-hot vector of $c_1+\cdots+c_i\bmod3$. Read triple $k$ of this column of
the product, using Lemma 6.2. $\square$

## 7. The ACC⁰ boundary: proof of Theorem 3

**Lemma 7.1 (embedding).** Let $\mathcal P$ be a parity branching program of size $s$ on $m$ inputs. There are
$h=\mathrm{poly}(s)$, matrices $A_1(z),\ldots,A_h(z)\in U_h$ whose entries are constants or literals of $z$, a column
$j$ and a row $r$ such that $\mathcal P(z)=(A_h(z)\cdots A_1(z))_{rj}$ for all $z$.

*Proof.* First subdivide. Replace every edge between layers $t-1$ and $t$ by a path of length two through a private
new vertex, with the label on the first half and the constant 1 on the second. Do this for all edges between those two
layers, so that layering is preserved. Afterwards, each pair of vertices in consecutive layers is joined by at most one
edge, whose label is a single constant or literal. Give each vertex its own coordinate, with later layers at smaller
indices. Let $A_t=I+N_t$, where $N_t$ has entry $(v,u)$ equal to the label of the edge $u\to v$ from layer $t-1$ to
layer $t$, and 0 elsewhere. $N_t$ is strictly upper triangular.

Let $j$ be the source coordinate. By induction on $t$, the vector $A_t\cdots A_1e_j$ holds the parity of the number
of true paths from the source to each vertex in layers up to $t$, and zero beyond. Step $t+1$ reads only layer $t$ and
writes only into layer $t+1$, which was zero. Take $r$ to be the sink. Pad with unused coordinates and identity
factors up to $h$. $\square$

**Lemma 7.2 (the inverse is in $\mathcal L$).** Let $\mathrm{IP}_\Phi$ be the language on $N$-bit inputs defined as
follows. Read the first $n=\lfloor N/2\rfloor$ bits as an image $y$ of $\Phi_n$ and the next $n$ bits as a selector
$\sigma$; ignore any spare bit. Output $\langle\Phi_n^{-1}(y),\sigma\rangle\bmod2$. Then $\mathrm{IP}_\Phi\in\mathcal L$.

*Proof.* Build a DAG with one vertex per inverse bit, in order of computation. In the parity-of-paths semantics, an
XOR of values is a sum of in-edges. Multiplying an earlier value by an image bit adds one edge labelled by that bit.
Constants and copied fields are single edges from the source. The recurrences of Section 4 (prefix XOR), (5.1) with
its auxiliary bits, and Lemma 5.2 use only these operations, since every product has a copied image bit as one
factor. The sink receives an edge from each inverse-bit vertex, labelled by the corresponding selector bit. Layering
by padding with unit edges costs polynomial size. $\square$

*Proof of Theorem 3, first version (infinitely many lengths).*

(1 ⇒ 2), by contraposition. Suppose 2 fails. Then there are a depth $\Delta$, a size exponent $d$, a modulus $m$ and
$b>0$ such that, at all sufficiently large $n$, some such circuit inverts $\Phi_n$ on at least an $n^{-b}$ fraction.
By Lemma 5.3 the same holds for $F_{n_2}$. Let $L\in\mathcal L$ have programs of size at most $m'^{K'}$ on inputs of
length $m'$. By Lemma 7.1, choose $h$ polynomial in $m'$ large enough for the embedding, and choose $n$ with
$n_2=\lfloor n/3\rfloor=hB_h$ (say $n=3hB_h$). Since $n^{-b}\ge2^{-h/32}$ for large $n$, Lemma 6.2 gives exact
products of $h$ matrices in $U_h$. It uses depth $\Delta+20$, modulus $\mathrm{lcm}(m,2)$ and size polynomial in $n$,
hence polynomial in $m'$. Feeding in the projections of Lemma 7.1 and reading one entry computes $L$ at length $m'$.
Hardwire finitely many small lengths. So $\mathcal L\subseteq\mathrm{ACC}^0$.

(2 ⇒ 3). Fix $\Delta\ge2$, $d$, $m$, $q\le\kappa\log n$, and $c,a>0$. Put $v=(a+2)\log n$ and choose
$b>c+2(a+2)+\kappa+O(1)$. Apply 2 with this $b$. At each of its infinitely many good lengths, Lemma 3.1 with
$H=b\log n$ gives, for every admitted decoder simultaneously,
$G>H-q-2v-O(1)>c\log n$ outside probability $O(n^{-a-2})\le n^{-a}$.

(3 ⇒ 1), by contraposition. Suppose $\mathcal L\subseteq\mathrm{ACC}^0$. By Lemma 7.2, $\mathrm{IP}_\Phi$ has ACC⁰
circuits of some fixed depth $\Delta_0$, size exponent and modulus at every length. Set the selector to each basis
vector in parallel. This gives an ACC⁰ circuit that inverts $\Phi_n$ on **every** image at all lengths $n$ (using
$N=2n$). So 2 fails, and 3 fails as follows. Let the decoder's conditional circuit at $j=0$ be this inverter, so
$P(x\mid y)=0$. Use the literal marginal format, so $P(y)\le n$. Let the joint circuits print the formats at lengths
$j\ge n$ and a fixed pair at every $j<n$. Then $P(x,y)\ge n$ except at most at that one pair. Hence $G\le0$ on all
but at most one graph point, at every large length. Any depth at least $\max(\Delta_0,2)$ and a large enough size
exponent admit this decoder with $q=0$, so 3 fails.

*Second version (all large lengths).* The same proof applies with these changes.

(1′ ⇒ 2′), by contraposition. If 2′ fails, successful circuits exist at an unbounded sequence of lengths $n$, with
block parameter $h=h(n_2)$. Fix $K$ larger than the program-size exponent of $L$ after subdivision, and set
$m'=\lfloor h^{1/K}\rfloor$. For large $h$ the program for length $m'$ fits into dimension $h$, $n$ is polynomial in
$m'$, and these $m'$ are unbounded. The surplus coordinates are padding. Choosing one successful $n$ for each attained
$m'$ gives $L\in\text{io-}\mathrm{ACC}^0$.

(2′ ⇒ 3′). Identical, using all large lengths.

(3′ ⇒ 1′), by contraposition. If $\mathcal L\subseteq\text{io-}\mathrm{ACC}^0$, then $\mathrm{IP}_\Phi$ is computed
at infinitely many $N$. Each such $N$ gives an exact inverter at $n=\lfloor N/2\rfloor$, so infinitely many $n$
(choose either successful $N$ for each attained $n$). The same decoder then refutes 3′ at those lengths. $\square$

**Remarks.** (i) Neither the counting step nor the masking proves either separation. Theorem 3 identifies the gap
property with them. (ii) The modulus and depth are fixed per family and do not grow with $n$. (iii) Allowing
arbitrary gates with no bound on their number would destroy the witness (Remark (ii) after Lemma 3.1). (iv) A clocked
polynomial-time decoder runs the inverse outright (Section 1.3).

## 8. Prime-power moduli: proof of Theorem 2

Part (a) follows from Theorem 1 and Lemma 5.3, applied to the adjacent-XOR component of length $n_1=\lfloor n/3\rfloor$.
Part (c) follows from (b) and Lemma 3.1, as in Section 4. The rest of this section proves (b). It also proves
Proposition 8.3 (the trace permutation alone), because the two proofs share a dimension argument.

### 8.1 Polynomial approximation

Let $p$ be prime and $P=p^r$. Work over $\mathbb F_p$, extended where needed by a primitive root of unity $\omega$ of
order $\varrho$: take $\omega=-1$ when $\varrho=2$ and $p$ is odd, and $\omega\in\mathbb F_4$ with
$\omega^2+\omega+1=0$ when $\varrho=3$ and $p=2$.

- **NOT:** $1-x$.
- **MOD$_P$ zero test:** $\prod_{j=0}^{r-1}\bigl(1-e_{p^j}^{\,p-1}\bigr)$, where $e_k$ is the elementary symmetric
  polynomial of degree $k$ in the input wires. On 0/1 inputs of weight $w$, $e_{p^j}=\binom{w}{p^j}\equiv w_j\pmod p$,
  the $j$-th base-$p$ digit of $w$. This is Lucas's theorem; it can also be seen by comparing the coefficients of
  $T^{p^j}$ in $(1+T)^w=\prod_i(1+T^{p^i})^{w_i}$. So the product is exactly the indicator of $w\equiv0\pmod{p^r}$, with
  degree $\sum_j p^j(p-1)=P-1$. For $r=1$ this is $1-(\sum x_i)^{p-1}$.
- **OR**, with $\ell$ random linear forms $L_1,\ldots,L_\ell$ over $\mathbb F_p$: $1-\prod_{i=1}^\ell(1-L_i^{p-1})$.
  This is exact at the zero vector. On a nonzero 0/1 vector each $L_i$ is uniform, so the approximation fails with
  probability $p^{-\ell}$. AND follows by De Morgan.

The degree is $(p-1)\ell$ per OR or AND gate and $P-1$ per MOD gate. Composing through depth $D$, the degree is at
most $((P-1)\ell)^D$. This is the Razborov–Smolensky method [Raz87; Smo87] [verify: neither paper opened]. We spell
it out to fix the conventions on residues and depth.

### 8.2 One dimension count, and the trace permutation alone

**Lemma 8.2.** Let $k$ be large, and let $Q$ be a polynomial over the field above. Suppose $Q$ agrees with
$\omega^{x_1+\cdots+x_k}$ on a set $E\subseteq\{0,1\}^k$ of density at least $0.95$. Then
$\deg Q=\Omega(\sqrt k)$.

*Proof.* The functions $\prod_{i\in J}\omega^{x_i}$ for $J\subseteq[k]$ form a basis of all functions
$\{0,1\}^k\to\mathbb F$, as a tensor power of the basis $1,\omega^x$ of functions of one bit. On $E$:

- if $|J|\le k/2$, the function is a product of the affine factors $1+(\omega-1)x_i$, so it has degree at most $k/2$;
- if $|J|>k/2$, it equals $Q\cdot\prod_{i\notin J}\omega^{-x_i}$, which has degree at most $\deg Q+k/2$.

So after multilinearizing, every function on $E$ is the restriction of a multilinear polynomial of degree at most
$\lfloor k/2\rfloor+\deg Q$. Comparing dimensions,
$$0.95\cdot2^k\le|E|\le\sum_{j\le\lfloor k/2\rfloor+\deg Q}\binom kj.$$
The largest binomial coefficient is $O(2^k/\sqrt k)$, so $\deg Q=\Omega(\sqrt k)$. $\square$

**Proposition 8.3 (the trace permutation alone).** Fix a prime $p$ and a depth $\Delta$. Every AC⁰[$p$] circuit of
depth $\Delta$ and size at most $n^d$ inverts $F_n$ on at most a $2^{-H}$ fraction, where
$H=\Omega_{p,\Delta}(n^{1/(8(\Delta+20))})$ for $n$ above a threshold depending on $d$ and $p$.

*Proof.* If $\epsilon<2^{-h/32}$ we are done, since $h=\Theta(n^{1/4})$. Otherwise:

- for odd $p$, Lemma 6.3 gives an exact parity circuit on $k=h$ bits;
- for $p=2$, Lemma 6.4 gives exact MOD₃ indicators on $k=\lfloor h/3\rfloor-1$ bits.

In both cases the circuit has depth $D\le\Delta+20$ and size $T\le\mathrm{poly}(n)(n^d+1)/\epsilon$. Approximate it
as in Section 8.1 with $\ell=\lceil\log_p(20(T+1))\rceil$. Each gate errs with probability at most $1/(20(T+1))$ on
each input, so for some fixed choice of forms, all gates are correct on a set $E$ of density at least $0.95$.
Combine the outputs into $\omega^{\sum x_i}$: use $1-2b$ for a parity bit $b$ with $\omega=-1$, and
$I_0+\omega I_1+\omega^2I_2$ for the MOD₃ indicators. This gives degree at most $((p-1)\ell)^D$. By Lemma 8.2,
$\log(T+1)=\Omega_{p,D}(k^{1/(2D)})$. So $\log(1/\epsilon)\ge\Omega(h^{1/(2D)})-O_d(\log n)=\Omega(n^{1/(8D)})$
for large $n$. $\square$

### 8.3 A direct-product dimension count

**Lemma 8.4.** Consider $B$ disjoint intervals of $L$ coordinates each, inside a larger set of control coordinates.
Let $E$ be a subset of the control cube. Suppose that for each of $K$ selected intervals $I$ there is a polynomial
$\pi_I$ of degree at most $t$, possibly in **all** controls, with $\pi_I=\prod_{j\in I}\omega^{x_j}$ on $E$. If
$t\le c_0\sqrt L$ for a small enough absolute constant $c_0$, and $L$ and $K$ are large, then $E$ has density at most
$0.55^K$.

*Proof.* Use the basis $\prod_{j\in J}\omega^{x_j}$ over all controls. For each selected $I$ with $|J\cap I|>L/2$,
replace that part on $E$ by $\pi_I\cdot\prod_{j\in I\setminus J}\omega^{-x_j}$. Every remaining factor is affine in a
single bit. Before multiplying by the $\pi_I$, the degree within each selected interval is at most $\lfloor L/2\rfloor$.
The $\pi_I$ add total degree at most $Kt$. After multilinearizing, each monomial (a subset of the controls) has
degrees $d_i$ in the selected intervals satisfying
$$\sum_{i=1}^K\bigl(d_i-\lfloor L/2\rfloor\bigr)_+\le Kt.$$
These monomials span all functions on $E$. So $|E|/2^{\#\text{controls}}$ is at most the probability that a uniformly
random subset satisfies this constraint. For a uniform subset, the $d_i$ are independent $\mathrm{Bin}(L,1/2)$.

Fix $\gamma=0.01$. By the central binomial estimate, for large $L$,
$\Pr[d_i>\lfloor L/2\rfloor+\gamma\sqrt L]\ge\tfrac12-O(\gamma)-o(1)\ge0.49$. Take $c_0=\gamma/1000$. If more than
$K/1000$ intervals exceed the threshold, the total excess exceeds $(K/1000)\gamma\sqrt L=Kc_0\sqrt L\ge Kt$. Taking
a union over the exceptional sets of size at most $K/1000$, the probability is at most
$$(1000e)^{K/1000}\,(0.51)^{0.999K}<0.55^K,$$
where $e$ is Euler's number. Numerically, the left side is about $0.514^K$. $\square$

### 8.4 Approximating many required outputs at once

Fix $P=p^r$, $\Delta\ge1$ and $d$. Let $C$ be an AC⁰[$P$] circuit of depth $\Delta$ and size $S\le n^d$ that inverts
a component of $\Phi$ on $T=\Theta(n)$ controls with success $\delta$. Fix in advance a set of at most $4B$ required
output bits. Let $\ell=\lceil\log_2(2(S+1))\rceil$, and let $\ell_0$ be a constant with
$(1-2^{-\ell_0})^4\ge2^{-\alpha}$.

**Lemma 8.5.** There are fixed polynomials, one per required output, each of degree at most
$$D'=(P-1)\ell_0\bigl((P-1)\ell\bigr)^{\Delta-1}=O_{P,\Delta,d,\alpha}\bigl((\log n)^{\Delta-1}\bigr).$$
They agree with the **true inverse** at all required positions on a set of images of density at least
$\rho=\delta\cdot2^{-\alpha B}/2$.

*Proof.* Fix an image. Approximate all gates of depth below $\Delta$ with $\ell$ forms each, so that they are all
correct with probability at least $1/2$ by a union bound. Approximate each required gate at depth $\Delta$ with
$\ell_0$ forms, using independent randomness per distinct required gate. Such gates read only gates of lower depth;
free negations are disregarded. Conditioned on the lower gates being correct, the at most $4B$ required top gates are
all correct with probability at least $(1-2^{-\ell_0})^{4B}\ge2^{-\alpha B}$. Required outputs at lower depth are
already covered. On images where $C$ is correct, correctness relative to $C$ is correctness relative to the true
inverse. Averaging over images and randomness, and then fixing the randomness, gives density at least
$\delta\cdot2^{-\alpha B}/2$. MOD$_P$ gates have degree $P-1$ (Section 8.1). $\square$

Set
$$B=\Bigl\lfloor\frac{cT}{(\log T)^{2\Delta-2}}\Bigr\rfloor,\qquad L=\lfloor T/B\rfloor-1,\qquad\delta=2^{-\alpha B},$$
with $\alpha>0$ fixed small first and then $c>0$ small. Then $\rho=2^{-2\alpha B-1}$ and
$\sqrt L\asymp(\log T)^{\Delta-1}/\sqrt c$. Since $D'=O((\log T)^{\Delta-1})$ with a constant independent of $c$, a
small enough $c$ gives $3D'\le c_0\sqrt L$. Also $L$ is as large as needed, even when $\Delta=1$ (then
$L\approx1/c$). We show that success $\delta$ leads to a contradiction. So every such circuit has success below
$2^{-\alpha B}$, which is $2^{-\Omega(n/(\log n)^{2\Delta-2})}$.

### 8.5 Odd $p$: the adjacent-XOR component

The controls are the $T=n_1$ image bits of $A_{n_1}$. Group $g\in[B]$ has interval
$I_g=\{(g-1)(L+1)+2,\ldots,g(L+1)\}$. The required outputs are the inverse bits at positions $(g-1)(L+1)+1$ and
$g(L+1)$, which gives $2B$ bits. Since $x_i=y_1\oplus\cdots\oplus y_i$,
$$\prod_{j\in I_g}(-1)^{y_j}=(1-2x_{g(L+1)})(1-2x_{(g-1)(L+1)+1}).$$
On the set $E$ of Lemma 8.5 the right side is a polynomial of degree at most $2D'$. Since $p$ is odd, $\omega=-1$ is
available in $\mathbb F_p$. Lemma 8.4 with $K=B$ and $t=2D'$ gives density at most $0.55^B$. But
$\rho=2^{-2\alpha B-1}>0.55^B$ once $2\alpha\ln2<\ln(1/0.55)$. This is a contradiction.

### 8.6 $p=2$: the shear component and nonzero differences

The controls are the $T$ bits $b_i$ of $S_{n_3}$. Divide the first $B(L+1)$ steps into $B$ groups. Each group has a
separator step followed by an interval of $L$ steps. The required outputs are the two state bits right after each
separator and the two state bits at the end of each interval, $4B$ bits in all. Let $\pi$ be the polynomials of
Lemma 8.5, fixed once.

**Two correlated images.** Draw two uniform images that share every bit except the 2nd and 4th outputs of each
separator step. These bits are drawn freshly and independently in each image. Each image is marginally uniform.
Conditional on the shared bits, the two images are independent. Let $g(\cdot)$ be the conditional probability that
$\pi$ is correct at all required positions. By Jensen, both images are correct with probability at least
$\mathbb E[g]^2\ge\rho^2$.

**Good intervals.** Call group $g$ good if the two true states right after its separator differ. Condition on the
shared bits and on all earlier fresh bits. The fresh pair $(o_2,o_4)$ at the separator enters the state by a
triangular bijection (Lemma 5.2), so the two new states are independent and uniform. Hence the groups are good
independently, each with probability $3/4$. By Hoeffding's inequality [Hoe63] [verify], fewer than $2B/3$ groups are
good with probability at most $e^{-B/72}$, which is below $\rho^2/2=2^{-4\alpha B-3}$ for small $\alpha$ and large
$B$. This tail bound is unconditional: no independence is assumed after conditioning on correctness. So
$\Pr[\text{both correct}\wedge\ge2B/3\text{ good}]\ge\rho^2/2$.

**Selection.** Choose $K=\lfloor B/16\rfloor$ groups uniformly without replacement. When at least $2B/3$ groups are
good, all $K$ chosen are good with probability at least $(2/3-1/16)^K\ge0.60^K$, by sequential sampling. Now fix by
averaging the index set and every bit other than the shared controls: shared non-control bits and the fresh bits of
both images. On a set $E$ of controls of density at least $\rho^2\,0.60^K/2$, the polynomials are correct at all
required positions in both images, and all $K$ selected groups are good.

**The interval products.** For a selected group, let $\mathsf d$ and $\mathsf u$ be $\psi$ (Lemma 5.2) applied to the
difference of the two images' approximated states, at the start and the end of the interval. Each is a polynomial over
$\mathbb F_4$ of degree at most $D'$ in the controls. On $E$, Lemma 5.2 gives
$\mathsf u=\mathsf d\prod_{i\in I}\omega^{b_i}$ with $\mathsf d\neq0$. Since $\mathsf d^3=1$ for nonzero
$\mathsf d\in\mathbb F_4$, we get $\mathsf u\,\mathsf d^2=\prod_{i\in I}\omega^{b_i}$ on $E$, at degree at most $3D'$.
Lemma 8.4 with $t=3D'$ bounds the density by $0.55^K$. As $K/B\to1/16$, this contradicts
$\rho^2\,0.60^K/2=2^{-4\alpha B-3}\,0.60^K$ as soon as $4\alpha\ln2<\min(1/72,\ \ln(12/11)/16)$. For example,
$\alpha=10^{-3}$ works. This proves Theorem 2(b) for $P=2^r$. With Section 8.5, it covers every prime power. $\square$

**Remark (why the separators).** Without the separators, the proof would need a nonzero starting difference produced
by the circuit, or a permutation that depends on the interval length. The separators keep $\Phi$ independent of the
parameters chosen in the proof after the depth is fixed.

## 9. Related work

**Parity and AC⁰.** Håstad's correlation bound [Hås14] gives the exponent in Theorem 1. The adjacent-XOR permutation
as a one-way permutation against AC⁰ is attributed to Håstad [Hås87] in Vasudevan's thesis [Vas18, p. 18] (the thesis
was checked; [Hås87] was not). The fine-grained cryptography programme of Degwekar, Vaikuntanathan and Vasudevan
[DVV16; Vas18, ch. 4] builds primitives in AC⁰ secure against AC⁰ unconditionally, and primitives in NC⁰ secure
against NC¹ assuming $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{NC}^1$. Their worst-case-based primitives are
infinitely-often ([Vas18, Remark 13]: "we only know how to obtain primitives whose security holds for an infinite
number of values of λ"). The almost-everywhere version is asserted there "by the same techniques" from the
almost-everywhere assumption. Theorem 3 proves both versions for ACC⁰ and one explicit function, together with the
converses. The thesis notes that its generic Theorem 26 "does not provide constructions against AC⁰ because AC⁰
cannot compute arbitrary thresholds" (p. 128). Our search reduction with a local check avoids thresholds.

**Randomization of matrix products.** The masking $M_i=R_iA_iR_{i-1}^{-1}$ is the standard randomization of iterated
products (Kilian [Kil88] [verify]). Ishai and Kushilevitz [IK00] use unitriangular matrices over $\mathbb F_2$ to
obtain randomizing polynomials for branching programs; [Vas18, Construction 4.3.1] presents their sampler with an
upper unitriangular left factor. Applebaum, Ishai and Kushilevitz [AIK06] compile one-way functions in
$\oplus\mathrm L/\mathrm{poly}$ (in particular NC¹) into one-way functions with locality four. Our $F$ is a
locality-three **permutation** whose inverse computes an iterated unitriangular product. We did not find it stated,
but the search was not exhaustive. Chen and Ren [CR20] use a $\oplus$L-complete problem with random self-reductions
of this kind to prove ACC⁰ lower bounds, in the opposite direction [verify: §1.3.3].

**Prime-modulus lower bounds.** Razborov [Raz87] and Smolensky [Smo87] [verify] give the polynomial method. Lemma 8.4,
the total-excess direct-product count, also appears as the theorem `card_agree_phaseChar_direct_product_le` in the
public Lean library CslibFrontier [CSF]. Its documentation states the bound
`G.card ≤ {U | blockExcess U ≤ t * D}.card`. We checked the documentation and statement but did not rebuild the
library. It is unrefereed. Its companion theorem gives density $\exp(-9K/50)$, which alone would not beat the loss
$0.60^K$ of Section 8.6. That is why we give the full argument with base $0.55$. Direct-product and XOR lemmas for
low-degree polynomials exist (e.g. [VW08] [verify]). We did not check whether Theorem 2(b) follows from them.

**ACC⁰ lower bounds.** Williams proved $\mathrm{NEXP}\not\subseteq\mathrm{ACC}^0$ [Wil14], and Murray and Williams
extended it to $\mathrm{NQP}$ [MW18] (abstracts and venues checked, theorems not opened [verify]). These do not reach
$\oplus\mathrm L/\mathrm{poly}$, which lies in $\mathrm P/\mathrm{poly}$. Barrington's theorem [Bar89] [verify]
places NC¹ inside bounded-width branching programs, hence inside $\mathcal L$, so
$\mathrm{NC}^1\not\subseteq\mathrm{ACC}^0$ would imply item 1 of Theorem 3.

**Same-clock SoI and one-way functions.** For the unrestricted, clocked setting, and for the relation of the ratio to
ioOWFs via Hirahara–Ilango–Lu–Nanashima–Oliveira (STOC 2023), see the companion draft in this repository.

## 10. Open problems

1. **An unconditional ACC⁰ witness.** Is there a polynomial-time sampler whose gap against all ACC⁰ decoders, with
   $O(\log n)$ oracle gates, exceeds every $c\log n$ with non-negligible probability, without assuming a separation?
   Theorem 3 shows that $\Phi$ is such a witness iff $\oplus\mathrm L/\mathrm{poly}\not\subseteq\mathrm{ACC}^0$.
   Another witness would need a polynomial-time function (or sampler) whose average-case inversion is provably hard
   for ACC⁰.
2. **Sharper prime-power exponents.** The AC⁰ exponent $(\log n)^{\Delta+1}$ comes from Håstad's correlation bound. For
   AC⁰[$P$] we get $(\log n)^{2\Delta-2}$. Can the AC⁰[$P$] loss match the AC⁰ one, for this $\Phi$ or for another
   local permutation?
3. **Oracle-gate budget.** Lemma 3.1 charges one bit per arbitrary gate. Are there witnesses for which $q$ arbitrary
   gates cost much less than $q$ bits of gap, or classes where $q=\omega(\log n)$ is harmless for the ACC⁰ boundary?
4. **Prior art for Theorem 2(b)** against direct-product theorems for AC⁰[$p$] (Section 9).

## 11. Status of each result

| result | status |
|---|---|
| Lemma 3.1 (oracle gates) | proof complete; in-house automated reviews passed |
| Theorem 1 | proof complete; the inversion bound is known (Håstad's correlation bound, checked at source); the gap and oracle-gate reading passed in-house review |
| Lemmas 5.1–5.3, Proposition 5.4 | proofs complete; in-house reviewed; small instances checked by exhaustive computation |
| Lemmas 6.1–6.4 | proofs complete; in-house reviewed; mask bijections and products checked for $h=2,3$ |
| Theorem 2(a), (c) | proof complete; in-house reviewed |
| Theorem 2(b) | proof complete; in-house cross-model review and fresh reviews passed for the final version; prior-art risk noted in Section 9 |
| Theorem 3 (both versions) | proof complete; in-house cross-model review, fresh reviews and an independent wiring check passed; the two separations are open |
| Proposition 8.3 | proof complete; in-house reviewed; superseded quantitatively by Theorem 2 |
| Identification $\mathcal L=\oplus\mathrm L/\mathrm{poly}$ | standard; sketched; reference not opened [verify] |

All reviews were automated and in-house. There has been no external peer review and no formal verification. The
write-up itself has not had a separate review. Priority is unconfirmed, and the literature search was not exhaustive.

## References

- **[AIK06]** B. Applebaum, Y. Ishai, E. Kushilevitz. Cryptography in NC⁰. SIAM J. Comput. 36(4):845–888, 2006;
  FOCS 2004. (Bibliographic record checked; content not opened [verify].)
- **[Bar89]** D. A. Barrington. Bounded-width polynomial-size branching programs recognize exactly those languages in
  NC¹. J. Comput. Syst. Sci. 38(1):150–164, 1989. [verify]
- **[CR20]** L. Chen, H. Ren. Strong average-case circuit lower bounds from non-trivial derandomization. STOC 2020;
  ECCC TR20-010 (abstract checked). [verify: §1.3.3]
- **[CSF]** CslibFrontier (Lean library), module `CslibFrontier.Computability.Circuit.Boolean.Smolensky.DirectProduct`,
  https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Smolensky/DirectProduct.html
  (documentation checked 15 December 2026; unrefereed).
- **[Dam90]** C. Damm. Problems complete for ⊕L. Inf. Process. Lett. 36(5):247–250, 1990. [verify]
- **[DVV16]** A. Degwekar, V. Vaikuntanathan, P. N. Vasudevan. Fine-grained cryptography. CRYPTO 2016; full version
  IACR ePrint 2016/580. [verify: the ePrint copy was not accessible; content checked through [Vas18]]
- **[Hås87]** J. Håstad. One-way permutations in NC⁰. Inf. Process. Lett. 26(3):153–155, 1987. [verify: not opened;
  attribution as in [Vas18]]
- **[Hås14]** J. Håstad. On the correlation of parity and small-depth circuits. SIAM J. Comput. 43(5):1699–1708, 2014.
  Definition 2.4 and Corollary 3.2 checked at source.
- **[Hoe63]** W. Hoeffding. Probability inequalities for sums of bounded random variables. J. Amer. Statist. Assoc.
  58:13–30, 1963. [verify]
- **[IK00]** Y. Ishai, E. Kushilevitz. Randomizing polynomials: a new representation with applications to
  round-efficient secure computation. FOCS 2000, 294–304. (Construction as presented in [Vas18, Construction 4.3.1];
  original not opened [verify].)
- **[Kil88]** J. Kilian. Founding cryptography on oblivious transfer. STOC 1988. [verify]
- **[KW93]** M. Karchmer, A. Wigderson. On span programs. Structure in Complexity Theory 1993. [verify]
- **[MW18]** C. D. Murray, R. R. Williams. Circuit lower bounds for nondeterministic quasi-polytime: an easy witness
  lemma for NP and NQP. STOC 2018; ECCC TR17-188. [verify: theorem numbers]
- **[Raz87]** A. A. Razborov. Lower bounds on the size of bounded depth circuits over a complete basis with logical
  addition. Math. Notes 41(4):333–338, 1987. [verify]
- **[Smo87]** R. Smolensky. Algebraic methods in the theory of lower bounds for Boolean circuit complexity. STOC 1987,
  77–82. [verify]
- **[Vas18]** P. N. Vasudevan. Fine-Grained Cryptography. PhD thesis, MIT, 2018. Checked at source: §1 (p. 18 of the
  PDF: Håstad's permutation), p. 24 (⊕L/poly and branching programs), Remark 13 and Theorem 26 (p. 128),
  Construction 4.3.1.
- **[VW08]** E. Viola, A. Wigderson. Norms, XOR lemmas, and lower bounds for polynomials and protocols. Theory of
  Computing 4:137–168, 2008. [verify]
- **[Wil14]** R. Williams. Nonuniform ACC circuit lower bounds. J. ACM 61(1):2:1–2:32, 2014. [verify: theorem
  numbers]
