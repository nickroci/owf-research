# Same-clock symmetry of information and one-way functions: an exponent law, and relativization and algebrization barriers

[author]

Draft of 15 December 2026, version 2.

**Status.** Draft; in-house automated review only, no external peer review. Not machine-checked.
The underlying proofs passed in-house automated reviews (adversarial referee reports and independent
fresh reviews; Section 12 lists which result had which). This write-up was produced afterwards and has
not had a separate review. A read by an outside expert is needed before any result here is claimed.
Nothing here proves that one-way functions exist, or that they do not.

Citations marked [verify] were not confirmed at source.

**Changes from version 1.** Added the exponent law (Theorem 4, Section 6), the fine-grained
equivalence (Theorem 5, Section 7) and the algebrization barrier (Theorem 6, Section 8). Theorem 4
shows that Theorem 1 holds relative to every oracle, which settles the first open problem of version 1.
Corrected a constant in the proof of Theorem 1 (each branch of the universal sampler has mass at least
$1/(16M^2)$, not $1/(4M^2)$; nothing else changes). Results on direct products are renumbered
(Section 9).

## Abstract

Hirahara, Ilango, Lu, Nanashima and Oliveira (STOC 2023) proved that infinitely-often one-way functions
(ioOWFs) do not exist if and only if, for every polynomial-time samplable distribution $D$ and every
polynomial $q$, there is a polynomial $p$ such that symmetry of information (SoI) for probabilistic
time-bounded Kolmogorov complexity $\mathrm{pK}^t$ holds with error $\log t$ at every computable clock
$t\ge p$, on all but a $1/q$ fraction of pairs, at all large lengths. The same clock appears in all three
terms, and $p$ depends on $D$ and $q$. So the theorem says nothing about one *fixed* clock $t=n^d$.

Write $G_t(x,y)=\mathrm{pK}^t(x\mid y)+\mathrm{pK}^t(y)-\mathrm{pK}^t(x,y)$. For a sampler running in time
$n^e$ whose gap at clock $n^d$ exceeds $\alpha\log n$ with probability $n^{-a}$ infinitely often, call
$\min(d,\alpha)/(1+e+a)$ its *ratio*.

1. **Characterization (Theorem 1).** ioOWFs exist if and only if there are samplers whose ratios tend to
   infinity along unboundedly many clocks; that is, sampler and tail exponents sublinear in the clock
   exponent. The samplers need not be uniformly generated.
2. **Exponent law (Theorem 4).** In every oracle world $O$, the best ratio $R_O$ equals, up to absolute
   constant factors, the exponent $\lambda_O$ of the fastest high-success inverter for one explicit
   function $F$. Both are infinite exactly when ioOWFs exist. The law concerns exponents only and has no
   finite-length reading. It implies that Theorem 1 holds relative to every oracle.
3. **Fine-grained form (Theorem 5).** The same quantity equals, up to absolute factors, the best ratio
   (hardness exponent)/(1 + evaluation exponent) of a fine-grained one-way function, with one explicit
   product function attaining it.
4. **Barriers (Theorems 2, 3, 6).** For every $k\ge2$ there is a PSPACE-complete oracle $B_k$ with
   $R_{B_k}=\Theta(k)$ and no ioOWF. The same holds for a PSPACE-complete language whose canonical
   multilinear extensions over all finite fields and the integers are available to every algorithm, in
   the strongest assignment of access (Aaronson–Wigderson algebrization). So neither relativizing nor
   algebrizing techniques can show that any fixed positive ratio threshold implies ioOWFs, and neither
   can produce sublinear-exponent witnesses unconditionally. For one universal machine with a privileged
   rank mode, a further PSPACE-complete oracle makes same-clock SoI hold on all pairs at every clock
   $n^d$, $d\ge16$, in both models.
5. **Direct products (Section 9).** Batching does not amplify SoI gaps for $\mathrm{pKt}$ and
   $\mathrm{rKt}$: for every sampler running in time $2^{O(n)}$, $r$ independent copies have gap
   $O(n+\log(nr)+u)$ except with probability $2^{-u}$. This is a near-corollary of Hirahara–Lu–Nanashima
   (FOCS 2024), Theorem 4.6; we give a self-contained proof.

As far as we found, all statements are new. All techniques are standard (Section 1.3).

## 1. Introduction

### 1.1 Background

Symmetry of information says that for Kolmogorov complexity $K$, $K(x,y)=K(y)+K(x\mid y)\pm O(\log n)$
for all $n$-bit $x,y$. Longpré and Mocas (IPL 1993) and Longpré and Watanabe (Inf. Comput. 1995) showed
that time-bounded SoI rules out one-way functions. Longpré and Watanabe also showed that time-bounded
SoI holds if $\mathrm P=\mathrm{NP}$ (as summarised in [HILNO23, p. 4]; the original papers were not
checked here [verify]). Hirahara, Ilango, Lu, Nanashima and Oliveira [HILNO23] proved an exact
average-case converse for $\mathrm{pK}^t$. Their Theorem 1, Item 2, reads (author version, p. 5):

> For every polynomial-time samplable distribution family $\{D_n\}$, where each $D_n$ is over
> $\{0,1\}^n\times\{0,1\}^n$, and for every polynomial $q$, there exists a polynomial $p$ such that for
> every computable time bound $t$ with $t(n)\ge p(n)$ and for all large enough $n$,
> $\Pr_{(x,y)\sim D_n}[\mathrm{pK}^{t(n)}(x,y)\ge \mathrm{pK}^{t(n)}(x\mid y)+\mathrm{pK}^{t(n)}(y)-\log t(n)]\ge 1-1/q(n)$,

and this holds if and only if ioOWFs do not exist. The quantifier order is
$\forall D\,\forall q\,\exists p\,\forall t\ge p$, almost everywhere in $n$. The polynomial $p$ depends on
$D$ and $q$.

Hirahara, Lu and Oliveira [HLO24, Theorem 36] gave the analogous characterization for the Levin-type
measure $\mathrm{pKt}$: there are no ioOWFs if and only if, for every samplable $D$ and polynomial $q$,
there is a constant $c$ with $\mathrm{pKt}(x,y)\ge \mathrm{pKt}(x)+\mathrm{pKt}(y\mid x)-c\log n$ with
probability $1-1/q(n)$ at all $n$. Hu, Manor and Oliveira [HMO26, Theorem 4] proved, unconditionally,
that for $\kappa\in\{\mathrm{rKt},\mathrm{pKt}\}$ and every constant $C\ge1$ there are a
polynomial-time samplable $D$ and a constant $k$ with
$\Pr[\kappa(x\mid y)\ge\kappa(x,y)-\kappa(y)+C\log n]\ge n^{-k}$ for infinitely many $n$. Their footnote 4
stresses that $D$, and its running time, depend on $C$. Through [HLO24, Theorem 36], an error
$\omega(\log n)$ with a single sampler would give OWFs.

Two natural ways to remove the dependence of the sampler on the error coefficient are (a) to fix the
clock, so that the sampler must beat one fixed polynomial time bound, and (b) to amplify a $C\log n$ gap
by taking independent copies. This paper determines what each can give, and measures route (a)
quantitatively.

### 1.2 Results

Throughout, $G_t$ is the same-clock gap defined in the abstract and in Section 2.

**Theorem 1 (characterization; Section 3).** The following are equivalent.

1. Infinitely-often one-way functions exist.
2. There are a polynomial-time sampler $D$ and an integer $d_0$ such that for every integer $d\ge d_0$
   and every real $C\ge 1$, $\Pr_{(x,y)\sim D_n}[G_{n^d}(x,y)>C\log n]\ge 1-1/n$ for infinitely many $n$.
3. There are an infinite set $\mathcal D\subseteq\mathbb N$ and, for each $d\in\mathcal D$, reals
   $e_d,a_d\ge0$, $\alpha_d>0$ and a sampler $D^{(d)}$ running in time $O_d(n^{e_d})$, such that
   $$\frac{1+e_d+a_d}{\min(d,\alpha_d)}\longrightarrow 0\qquad(d\to\infty,\ d\in\mathcal D),$$
   and for each $d\in\mathcal D$, $\Pr_{D^{(d)}_n}[G_{n^d}>\alpha_d\log n]\ge n^{-a_d}$ for infinitely many $n$.

In item 3 nothing about the family $(D^{(d)})$ needs to be computable from $d$. In item 2 the infinite
set of lengths may depend on $d$ and $C$. The equivalence holds relative to every oracle (Section 6.6).

**Theorem 2 (linear-ratio worlds; Section 4).** For every integer $k\ge 2$ there is a language
$B_k\in\mathrm{PSPACE}$ that is PSPACE-complete and has the following property, for every universal
oracle machine with quasi-linear simulation overhead and either oracle-tape convention (Section 2.4).
For every integer $d\ge 16$ there is a $B_k$-oracle sampler $D^{(d)}$ running in time
$O_d(n^{\max(2,\lceil d/k\rceil)+2})$ such that for infinitely many $n$
$$\Pr_{(X,Y)\sim D^{(d)}_n}\bigl[G^{B_k}_{n^d}(X,Y)\ge n/3\bigr]\ge 1-2^{-n/9}.$$
Since $\mathrm P^{B_k}=\mathrm{NP}^{B_k}=\mathrm{PSPACE}$, no ioOWF exists relative to $B_k$.

**Corollary 2.1 (relativization barrier).** For every $\rho>0$, the statement "item 3 of Theorem 1 with
$(1+e_d+a_d)/\min(d,\alpha_d)\le\rho$ for all $d\in\mathcal D$ implies ioOWFs" fails relative to a PSPACE
oracle. In the terminology of Hirahara, Lu and Ren [HLR23], it is not PSPACE-relativizing.

**Theorem 3 (a symmetric world; Section 5).** There is an efficient universal oracle machine $U^\star$
with a privileged rank mode (Section 5.1), using a persistent oracle query tape, and a PSPACE-complete
language $A$ such that, for every integer $d\ge16$, relative to $A$ and $U^\star$,
$G^A_{n^d}(x,y)\le 6\log n+O_d(\log\log n)\le\log n^d$ for all $x,y\in\{0,1\}^n$ and all sufficiently
large $n$. Theorem 2 also holds for $U^\star$.

For a fixed $d\ge16$ let $\mathsf{T}_d$ be the statement: for every $C\ge1$ some polynomial-time sampler
has $\Pr[G_{n^d}\ge C\log n]\ge n^{-a}$ for some $a$ and infinitely many $n$. Relative to $B_2$,
$\mathsf T_d$ holds with one sampler independent of $C$. Relative to $A$ (with $U^\star$) it fails already
at $C=7$. Neither world has ioOWFs. By Theorem 1, ioOWFs imply $\mathsf T_d$ for every large $d$. So for
$U^\star$, neither $\mathsf T_d$ nor its negation follows from "no ioOWF", or even from
$\mathrm P=\mathrm{PSPACE}$, by a PSPACE-relativizing argument. For every efficient universal machine,
"$\mathsf T_d$ implies ioOWF" is not PSPACE-relativizing (Theorem 2).

**Theorem 4 (exponent law; Section 6).** Let $R_O$ be the supremum of the ratios
$\min(d,\alpha)/(1+e+a)$ over all $O$-oracle samplers and clocks (floored at $1$; Section 6.1), and let
$\lambda_O$ be the least exponent $\lambda$ such that some randomized $O$-oracle algorithm inverts one
explicit function $F$ (Section 6.2) in time $O(M^{\lambda})$ with failure probability at most $M^{-10}$ at
all large scales $M$. There are absolute constants $0<c\le C$ such that for **every** oracle $O$
$$c\,\lambda_O\le R_O\le C\,\lambda_O ,$$
and $R_O=\infty\iff\lambda_O=\infty\iff$ an ioOWF exists relative to $O$. Moreover
$R_{B_k}=\Theta(k)$ and $\lambda_{B_k}=\Theta(k)$.

So in a world without ioOWFs, every sampler with gap above $\alpha\log n$ at clock $n^d$ satisfies
$1+e+a\ge\min(d,\alpha)/(C\lambda_O)$. The constants bound exponents only; the length from which the
bounds hold depends on the machines involved, at least exponentially in the sampler's code length, and
the theorem has no reading at a fixed finite length (Section 6.6).

**Theorem 5 (fine-grained one-way functions; Section 7).** Let $\Gamma_O$ be the supremum, over
length-preserving $O$-functions $f$ computable in time $O(n^e)$ and integers $q$ such that every
$O(n^q)$-time inverter has success below $n^{-q}$ at infinitely many lengths, of $q/(1+e)$ (floored at
$1$). Then $\Gamma_O$, its restriction $\Gamma_O(P)$ to one explicit product function $P$, $R_O$ and
$\lambda_O$ agree up to absolute constant factors in every oracle world.

**Theorem 6 (algebrization; Section 8).** Theorems 2 and 3 hold when every algorithm may also query
the canonical multilinear extensions of the oracle over every finite field and over the integers, in the
sense of Aaronson and Wigderson [AW09, Definitions 2.2, 2.3 and 6.1]. In the positive world the sampler
uses Boolean queries only, while the conditional and marginal descriptions may use extension queries;
every function computable with extension queries is inverted, on every image, by a polynomial-time
algorithm using Boolean queries only; and $R=\Theta(k)=\lambda$ with either access.

**What these results do and do not show.**

- They do not show that one-way functions exist, or that they do not. Theorem 1 says exactly which
  fixed-clock evidence would be equivalent to ioOWFs. Theorem 4 turns the evidence into a number, the
  ratio $R_\emptyset$ of the unrelativized world, whose value we do not know.
- **Neither relativizing nor algebrizing techniques reach a sublinear ratio.** A proof that witnesses
  with ratios tending to infinity exist (sampler and tail exponents $o(d)$) would prove ioOWFs; it cannot
  relativize or algebrize, because relative to TQBF, to $B_k$, and to the algebrizing pair of Theorem 6
  the ratio is bounded. Conversely, no relativizing or algebrizing proof can show that some fixed linear
  ratio $\rho$ already implies ioOWFs: $B_k$ and its algebrizing variant with $k>\rho$ have ratio about $k$
  and no ioOWF. Theorem 6 places the access assignment in the strongest form: a Boolean sampler, extension
  access for the descriptions, and Boolean-only inverters that break every function computed with
  extension access.
- Theorem 4 bounds exponents, not running times or lengths. Its onset depends on the sampler and the
  inverter and cannot be made polynomial in their code lengths by relativizing reductions of the kind
  Trevisan [Tre10] studied (Section 6.6).
- Theorem 3, and the negative half of Theorem 6, depend on one universal machine with a privileged
  rank mode. Whether a symmetric world exists for a standard single-mode machine is open.
- Section 9 concerns direct products only; it does not decide whether small batches can amplify gaps in
  the unrelativized world.

### 1.3 What is new and what is not

- **Theorem 1.** New result, known technique. The direction 3 $\Rightarrow$ 1 is a quantifier refinement
  of [HILNO23, Theorem 1], using their cancellation [HILNO23, Lemma 23, Eqs. (19)–(21)], a universal
  clocked sampler in the style of Levin and of Impagliazzo–Levin, and padding. The direction
  1 $\Rightarrow$ 2 follows the inversion argument of [HILNO23, Prop. 22] and the fibre-size coding of
  [HLO24, Lemma 39].
- **Theorems 2 and 3.** New results, known technique: $(t+1)$-wise independent polynomial tables, a
  planted-input coupling and a lexicographically least choice per stage (Theorem 2); the fibre ranking of
  Longpré–Mocas and Longpré–Watanabe in a self-referential oracle defined by increasing query length
  (Theorem 3). Section 10 compares them with the nearest relatives, [GHL+25, Theorem 5.12] and
  [GHLLO26b, Theorem 3].
- **Theorem 4.** New result, known technique. The upper bound inverts a hashed copy of a universal
  sampler; inverting a hash-augmented sampler to estimate probabilities goes back to Impagliazzo and
  Levin [IL90] (used in [HILNO23, Theorem 15]). The marginal half of the coding step re-derives the
  unconditional efficient coding theorem of Lu, Oliveira and Zimand [LOZ22] ([HILNO23, Theorem 7]) for one
  fixed sampler; we include it because it holds relative to every oracle with an explicit exponent. The
  lower bound is the guess-and-run inverter of [HILNO23, Prop. 22]. The infinite case uses Yao's
  weak-to-strong amplification. What is new is the statement with absolute constants and an explicit
  function, and $R_{B_k}=\Theta(k)$. The clause "$R_O=\infty$ iff ioOWF" restates Theorem 1 within one
  world.
- **Theorem 5.** New result, known technique (the same ingredients).
- **Theorem 6.** New result, known technique: the communication transfer of [AW09, Theorems 4.11 and 6.3],
  a conditional even-moment estimate for limited independence, and the Hellinger cut-and-paste inequality
  for protocols in the style of Bar-Yossef, Jayram, Kumar and Sivakumar [BJKS04]. We claim no priority for
  these ingredients.
- **Theorem 7** (Section 9) is a near-corollary of [HLN24, Theorem 4.6 and Lemmas 4.7–4.8] run with an
  exponential-time empirical predictor (Remark 9.3). The batch statement itself is not in [HLN24],
  [HLO24], [HMO26] or [HILNO23]. **Proposition 9** is a direct application of [HLO24, Theorem 36];
  **Proposition 10** uses standard oracle arguments.

**Reach.** Theorems 1, 4 and 5 are precision results: they say exactly how far a fixed-clock construction
is from ioOWFs. Theorems 2, 3 and 6 and Proposition 10 are barriers. Section 11 says what would move past
them.

## 2. Definitions and conventions

Logarithms are to base 2. A pair $(x,y)$ of $n$-bit strings is identified with the $2n$-bit
concatenation $xy$.

### 2.1 Machines and complexity measures

Fix a universal machine $U$ with separate read-only tapes for the program, a public random tape and a
condition, plus work tapes (and, in Section 2.4, an oracle query tape). "Efficient" means that $U$
simulates $T$ steps of any fixed machine in $O(T\log T)$ steps after a constant-length prefix
(Hennie–Stearns [verify]).

**$\mathrm{pK}^t$** [HILNO23, Eq. (6)], following [GKLO22]. For strings $x,y$ and $t\in\mathbb N$,
$$\mathrm{pK}^t(x\mid y)=\min\Bigl\{k:\Pr_{w\sim\{0,1\}^t}\bigl[\exists p\in\{0,1\}^k:\ U(p,w,y)\text{ outputs }x\text{ within }t\text{ steps}\bigr]\ge 2/3\Bigr\}.$$
$\mathrm{pK}^t(x)=\mathrm{pK}^t(x\mid\varepsilon)$. Only halting outputs count. The program length is
exactly $k$.

**Same-clock gap.** For $x,y\in\{0,1\}^n$ and $t\in\mathbb N$,
$$G_t(x,y)=\mathrm{pK}^t(x\mid y)+\mathrm{pK}^t(y)-\mathrm{pK}^t(x,y).$$
The same $t$ is used in all three terms; in particular the $2n$-bit pair is charged $t$, not $(2n)^d$,
when $t=n^d$. This matches [HILNO23, Theorem 1, Item 2].

**$\mathrm{pKt}$** [HLO24, Def. 24; HMO26, §2.2]. $\mathrm{pKt}(x\mid y)$ is the least $k$ such that,
with probability at least $2/3$ over $w\sim\{0,1\}^{2^k}$, some program $p$ and time $t$ with
$|p|+\lceil\log t\rceil\le k$ make $U(p,w,y)$ output $x$ within $t$ steps. (The prose of [HLO24, Def. 24]
reads "$|p|+t\le k$", which conflicts with its displayed formula and with [HMO26, §2.2]; we use
$|p|+\lceil\log t\rceil$.)

**$\mathrm{rKt}$** [Oli19; HMO26, §2.2].
$\mathrm{rKt}(x\mid y)=\min\{|p|+\lceil\log t\rceil:\Pr_{w\sim\{0,1\}^t}[U(p,w,y)\text{ outputs }x\text{ within }t\text{ steps}]\ge2/3\}$.
Here the random bits are private to one program.

For $P\in\{\mathrm{pKt},\mathrm{rKt}\}$ write $g_P(x,y)=P(x\mid y)+P(y)-P(x,y)$.

### 2.2 Samplers and one-way functions

A **sampler** is a randomized algorithm $D$ that on input $1^n$ outputs a pair in
$\{0,1\}^n\times\{0,1\}^n$; $D_n$ is the output law. It runs in time $T(n)$ if it halts within $T(n)$ steps
on every coin sequence. It is polynomial-time if $T$ is a polynomial. Write $D_n(x\mid y)$ and $D^Y_n$
for the conditional and the marginal on the second field.

A polynomial-time computable family $f=\{f_m:\{0,1\}^m\to\{0,1\}^{\ell(m)}\}$, $\ell$ a polynomial, is an
**infinitely-often one-way function** if for every probabilistic polynomial-time $I$ and every constant
$c$ there are infinitely many $m$ with $\Pr_{x\sim\{0,1\}^m,I}[f_m(I(1^m,f_m(x)))=f_m(x)]\le m^{-c}$
[HILNO23, §2; HLO24, Def. 10]. The infinite set may depend on $I$ and $c$.

"Infinitely often" (io) means for infinitely many lengths; "almost everywhere" means for all sufficiently
large lengths. The gap hypotheses in this paper are io; inverters in Sections 6–7 are required to work
almost everywhere.

### 2.3 Counting

**Lemma 2.1.** Fix any oracle, $t$, condition $y$ and $i$.
(a) At most $\tfrac32\cdot2^i$ strings $z$ have $\mathrm{pK}^t(z\mid y)=i$, and fewer than $3\cdot2^i$
have $\mathrm{pK}^t(z\mid y)\le i$.
(b) Fewer than $3\cdot2^i$ strings have $\mathrm{pKt}(z\mid y)=i$.
(c) At most $(i+1)2^i$ strings have $\mathrm{rKt}(z\mid y)=i$.

*Proof.* (a) For a fixed tape $w$, the $2^i$ programs of length exactly $i$ output at most $2^i$ strings. A
string of complexity $i$ is output on at least $2/3$ of tapes, so double counting gives at most
$\tfrac32 2^i$ such strings; summing over $j\le i$ gives fewer than $3\cdot2^i$. (b) For a fixed tape,
programs of length at most $i$ output fewer than $2^{i+1}$ strings (the output of a halting program does
not depend on $t$); average as in (a). (c) For fixed $p$ and $t$ at most one string has probability
$\ge2/3$; the pairs with $|p|=j$, $\lceil\log t\rceil\le i-j$ number $2^j\cdot2^{i-j}$, and $j$ ranges over
$0,\dots,i$. $\square$

**Lemma 2.2 (counting tail).** Let $\mu$ be a distribution and $P$ a measure with at most $\beta\,2^i$
strings of $P$-value $i$ for each $i\le\Lambda$, and $P(z)\le\Lambda$ on the support of $\mu$. Then
$\Pr_{z\sim\mu}[P(z)<-\log\mu(z)-v]\le\beta(\Lambda+1)2^{-v}$.

*Proof.* A string with $P(z)=i$ in the event has $\mu(z)<2^{-i-v}$; sum over at most $\beta2^i$ such strings
for each $i\le\Lambda$. $\square$

### 2.4 Oracles

Relative to an oracle $O$, $U$, samplers and inverters have a bit oracle with a query tape written one
cell per step. Two conventions occur: a *clearing* tape is erased after each query; a *persistent* tape
keeps its contents and head position after a query. In both, a query of length $L$ cannot be formed in
fewer than $L$ steps from a blank tape, so a computation of $t$ steps never asks a query longer than $t$.
This is the only fact the lower bounds in Sections 4, 8 and 9 use. When a machine runs several
computations in sequence on a persistent tape, it records the furthest cell visited and erases the
visited interval between computations, in linear extra time.

A statement is **PSPACE-relativizing** [HLR23] if it holds relative to every oracle in PSPACE. All oracles
of Sections 4, 5 and 8 are in PSPACE and contain TQBF under a tag, so they are PSPACE-complete and
$\mathrm P^O=\mathrm{NP}^O=\mathrm{PSPACE}$. Then no ioOWF exists relative to $O$: a deterministic
polynomial-time $O$-machine finds a preimage bit by bit using an $\mathrm{NP}^O=\mathrm P^O$ predicate, at
every length.

## 3. Proof of Theorem 1

### 3.1 Item 1 implies item 2

Let $f$ be an ioOWF with $\ell(m)\le m^{c_\ell}$. Fix an integer $b\ge c_\ell+1$, so that
$m+\ell(m)\le m^b$ for $m\ge2$. Define $D$: on $1^n$, if $n=m^b$ for an integer $m\ge2$, draw
$x\sim\{0,1\}^m$ and output $X=x0^{n-m}$, $Y=f_m(x)0^{n-\ell(m)}$; otherwise output $(0^n,0^n)$. $D$ runs in
polynomial time, independent of $d$ and $C$.

Below $n=m^b$, $t=n^d$. There are $d_0$ and $c$ such that for $d\ge d_0$ and large $n$: (i) a program
consisting of a self-delimiting code of $m$ and the literal $x$ computes $f_m(x)$, pads, and prints
$(X,Y)$ within $t$ steps, so $\mathrm{pK}^t(X,Y)\le m+c\log n$; (ii) every $n$-bit string is printed
literally within $t$ steps, so $\mathrm{pK}^t(z)\le 2n$ for all $z\in\{0,1\}^n$.

**Marginal bound.** For $y$ in the support, let $S_y$ be the number of $x\in\{0,1\}^m$ with
$f_m(x)0^{n-\ell(m)}=y$, so $\Pr[Y=y]=S_y2^{-m}$. Lemmas 2.1(a) and 2.2 with $\beta=2$, $\Lambda=2n$,
$v=5\log n$ give
$$\Pr\bigl[\mathrm{pK}^t(Y)<m-\log S_Y-5\log n\bigr]\le 2(2n+1)n^{-5}=O(n^{-4}).$$

**Good inputs.** Call $x$ *$C$-good* if $\mathrm{pK}^t(X\mid Y)\le\log S_Y+(C+c+5)\log n$. If
$G_t(X,Y)\le C\log n$ and the marginal bound holds, then
$\mathrm{pK}^t(X\mid Y)\le \mathrm{pK}^t(X,Y)-\mathrm{pK}^t(Y)+C\log n\le\log S_Y+(C+c+5)\log n$. Hence
$\Pr[G_t\le C\log n]\le\Pr[x\text{ is }C\text{-good}]+O(n^{-4})$.

**Inverter.** Fix $d\ge d_0$ and $C$. On input $(1^m,v)$ the algorithm $I$ sets $n=m^b$, $t=n^d$,
$y=v0^{n-\ell(m)}$; draws $\lambda\in\{0,\dots,2n\}$ with probability at least $1/(4n+2)$ for each value
(using $\lceil\log(2n+1)\rceil+1$ coins and failing on overflow), a program $p\in\{0,1\}^\lambda$ and a tape
$w\in\{0,1\}^t$ uniformly; runs $U(p,w,y)$ for $t$ steps; and if the output has the form $x'0^{n-m}$ with
$f_m(x')=v$, outputs $x'$. It runs in polynomial time (for fixed $d,C$).

For a $C$-good $x$ in the fibre of $v$, let $\kappa=\mathrm{pK}^t(X\mid Y)\le2n$ (for large $n$, as
$S_Y\le2^m$). With probability at least $2/3$ over $w$ some $\kappa$-bit program prints $X$; so
$$\Pr[I\text{ outputs }x]\ge\frac1{4n+2}\cdot\frac23\cdot2^{-\kappa}\ge\frac{1}{\pi(n)S_Y},\qquad \pi(n)=(4n+2)\tfrac32 n^{C+c+5}.$$
These events are disjoint for distinct $x$. Given $v=f_m(x)$, $x$ is uniform on its fibre of size $S_Y$,
so $\Pr_x[I\text{ inverts}]\ge \mathbb E_v[\#\{\text{good }x\in f^{-1}(v)\}/(\pi(n) S_v)]=\Pr_x[x\text{ good}]/\pi(n)$.

By io one-wayness applied to $I$ with exponent $c'=b(C+c+10)$, there are infinitely many $m$ with
$\Pr[I\text{ inverts}]\le m^{-c'}$, hence $\Pr[x\text{ good}]\le\pi(n)n^{-(C+c+10)}\le n^{-2}$ for large such
$m$. At these $n$, $\Pr[G_{n^d}>C\log n]\ge1-n^{-2}-O(n^{-4})\ge1-1/n$. $\square$

### 3.2 Item 2 implies item 3

Take $\mathcal D=\{d\ge d_0\}$, $D^{(d)}=D$, $e_d=e$ (the degree of $D$), $a_d=1$, $\alpha_d=d$. Then
$(1+e+1)/d\to0$ and $1-1/n\ge n^{-1}$. $\square$

### 3.3 Item 3 implies item 1

This section gives a proof from [HILNO23]. Section 6.6 gives a second proof that holds relative to every
oracle. Assume no ioOWF exists. We use two facts.

- [HILNO23, Theorem 1, Items 1 $\Leftrightarrow$ 3] (conditional coding). For every polynomial-time
  samplable $E=\{E_M\}$ over $\{0,1\}^M\times\{0,1\}^M$ and every polynomial $q$ there is a polynomial $p$
  such that for all large $M$,
  $\Pr_{(u,v)\sim E_M}[\mathrm{pK}^{p(M)}(u\mid v)\le-\log E_M(u\mid v)+\log p(M)]\ge1-1/q(M)$.
- [HILNO23, Theorem 7], the efficient coding theorem of Lu, Oliveira and Zimand [LOZ22], unconditional.
  For every polynomial-time samplable family $\{F_M\}$ there is a polynomial $s$ with
  $\mathrm{pK}^{s(M)}(v)\le-\log F_M(v)+\log s(M)$ for every $v$ in the support of $F_M$.

**One universal clocked sampler.** Fix a directly parsable enumeration of randomized machines. On $1^M$,
$E$ draws two fields of $\lceil\log M\rceil+1$ bits each, read as integers $i,n$; if either exceeds $M$ (or
is $0$), it outputs $(0^M,0^M)$. So each pair $(i,n)\in[1,M]^2$ has probability at least $1/(16M^2)$. It
runs machine $i$ on $1^n$ for at most $M$ simulated steps; if it halts with two $n$-bit fields $(x,y)$, it
outputs $(u,v)=(x0^{M-n},y0^{M-n})$, else $(0^M,0^M)$. $E$ is polynomial-time samplable. Apply the first
fact to $E$ with $q(M)=M^6$, giving $p$, and the second to $F=E^Y$, giving $s$. Summing, for all large
$M$, outside an event of $E_M$-probability at most $M^{-6}$,
$$\mathrm{pK}^{p(M)}(u\mid v)+\mathrm{pK}^{s(M)}(v)\le-\log E_M(u,v)+\log p(M)+\log s(M),\tag{3.1}$$
since $E_M(u\mid v)E^Y_M(v)=E_M(u,v)$. Different branches of $E$ may produce the same $(u,v)$; this only
increases $E_M(u,v)$, and no comparison between $E_M(u\mid v)$ and a branch's own conditional is needed.
Everything in (3.1) is fixed by $E$ alone, before any $d$ is chosen.

**Padding transfer.** There is an integer $L_0$, depending only on $U$, $p$ and $s$, such that for
$n\le M$ and $t\ge M^{L_0}$:
$$\mathrm{pK}^{t}(x\mid y)\le\mathrm{pK}^{p(M)}(x0^{M-n}\mid y0^{M-n})+\gamma\log M,\qquad \mathrm{pK}^{t}(y)\le\mathrm{pK}^{s(M)}(y0^{M-n})+\gamma\log M,$$
with an absolute constant $\gamma$. *Proof.* Let $\kappa=\mathrm{pK}^{p(M)}(u\mid v)$. The new program is
$h\,p'$ where $h$ is a fixed routine followed by self-delimiting codes of $n$ and $M$ ($O(\log M)$ bits), and
$p'$ is the remainder. Given condition $y$ and tape $w'$ of length $t$, it writes $v=y0^{M-n}$, simulates
$U(p',w'[1..p(M)],v)$ for $p(M)$ steps, and outputs the first $n$ bits of the output if the output has
length $M$. This takes at most $M^{L_0}$ steps. The prefix $w'[1..p(M)]$ is uniform, so on at least $2/3$ of
the $w'$ some $\kappa$-bit $p'$ works, and then $hp'$ (of the fixed length $|h|+\kappa$) prints $x$. The
marginal case is the same without condition. $\square$

**Contradiction.** Fix $d\in\mathcal D$, put $b=\lceil e_d+a_d\rceil+2$ and consider lengths $n$ with
$M=n^b$. For large $n$, the code index of $D^{(d)}$ is at most $M$ and its running time is at most $M$; so
the branch $(i,n)$ of $E$ produces $(x0^{M-n},y0^{M-n})$ with $(x,y)\sim D^{(d)}_n=:J$, and
$E_M(u,v)\ge J(x,y)/(16M^2)$. The exceptional event of (3.1) has $J$-probability at most
$16M^2\cdot M^{-6}=16M^{-4}$. Assume $d\ge L_0b$, so $n^d\ge M^{L_0}$. By (3.1) and the transfer, outside that
event
$$\mathrm{pK}^{n^d}(x\mid y)+\mathrm{pK}^{n^d}(y)\le-\log J(x,y)+K_1\log M,$$
where $K_1=\deg p+\deg s+2+2\gamma+O(1)$ does not depend on $d$. For the joint term, every $2n$-bit pair is
printed literally within $n^d$ steps for large $n$ (any $d\ge2$ suffices), so $\mathrm{pK}^{n^d}(x,y)\le3n$;
Lemmas 2.1(a) and 2.2 with $v=5\log M$ give
$\Pr_J[\mathrm{pK}^{n^d}(x,y)<-\log J(x,y)-5\log M]\le2(3n+1)M^{-5}$. So, with $K=K_1+5$,
$$\Pr_J\bigl[G_{n^d}(x,y)>Kb\log n\bigr]\le16M^{-4}+2(3n+1)M^{-5}=O(n^{-4b})<n^{-a_d}$$
for all large $n$ (as $4b>a_d$). Since $b\le 3(1+e_d+a_d)$ and $(1+e_d+a_d)/\min(d,\alpha_d)\to0$, there is
$d\in\mathcal D$ with $d>L_0 b$ and $\alpha_d>Kb$. For this $d$,
$\{G>\alpha_d\log n\}\subseteq\{G>Kb\log n\}$ has probability below $n^{-a_d}$ at every large $n$,
contradicting item 3. $\square$

**Remark.** The order is: no ioOWF; then $E$, $p$, $s$, $L_0$, $K$; then $d$; then $n$. The constants $K$
and $L_0$ depend on the world (through the degrees of $p$ and $s$) but not on $d$. That is all the proof by
contradiction needs, and it is why Theorem 1 has no explicit threshold ratio. Theorem 4 identifies the
world-dependent quantity, and Theorem 2 shows that a world-independent threshold is impossible for
PSPACE-relativizing arguments. Item 3 is satisfiable exactly when ioOWFs exist; it holds, for instance,
relative to a random permutation oracle (Section 6.6).

## 4. Linear-ratio worlds: proof of Theorem 2

Fix $k\ge2$. The construction does not depend on the universal machine beyond the stated overhead.

### 4.1 Stages and the language

Let $\nu_2(i)$ be the 2-adic valuation. Put $d_i=16+\nu_2(i)$, $n_1=16$, $n_{i+1}=n_i^{d_i+1}$. Every $d\ge16$
equals $d_i$ for infinitely many $i$ (those $i$ with $\nu_2(i)=d-16$). At stage $i$ write $n=n_i$, $d=d_i$,
$t=n^d$ and
$$L=n^{\max(2,\lceil d/k\rceil)}.$$
The language $B=B_k$ consists of:
- tag $00$: true quantified Boolean formulas (any length);
- tag $10$ at length exactly $L_i$: the bits of a function $f_i:\{0,1\}^n\to\{0,1\}^n$, the query being a
  canonical encoding of (input $z$, bit index $j$) padded to length $L$ (possible as $L\ge n^2$);
- nothing else.

Lengths are well separated: $L_{i+1}\ge n_{i+1}^2=n^{2d+2}>t$, so no computation of $t$ steps reaches a later
table, and $L_i<L_{i+1}$. Also $t\le L^k$, since $k\lceil d/k\rceil\ge d$.

**Choice of $f_i$.** Fix the field $\mathbb F_{2^n}$ by the lexicographically first irreducible polynomial of
degree $n$, with a fixed bit representation. A candidate $f$ is a polynomial over $\mathbb F_{2^n}$ of degree at
most $t$, given by its $t+1$ coefficients. Let $B_f$ denote $B$ with the earlier stages and TQBF fixed and
$f$ at stage $i$; up to length $t$ it is determined. Put $b=\lfloor3n/4\rfloor$, and call $x\in\{0,1\}^n$ *bad
for $f$* if $\mathrm{pK}^{t,B_f}(x\mid f(x))<b$ or $\mathrm{pK}^{t,B_f}(f(x))<b$. Let $f_i$ be the candidate
with the fewest bad inputs, ties broken lexicographically.

### 4.2 Lower bounds for a random candidate

Let $f$ be a uniformly random candidate. Its values at any $t+1$ distinct points are independent and uniform
(interpolation).

**Lemma 4.1 (planted input).** Fix a program and a public tape, so that $U^{B_f}$ with condition $y$ is a
deterministic oracle algorithm $\mathcal A$ making at most $t$ queries. Then
$\Pr_{f,x}[\mathcal A^{B_f}(f(x))\text{ outputs }x]\le(t+1)2^{-n}$.

*Proof.* Queries outside the stage-$i$ table are answered by fixed data independent of $f$ and $x$. Grant
$\mathcal A$ the whole value $f(z)$ at its first bit query to a new point $z$; this only helps. Sample the
experiment as follows: draw $x$ and $y$ independently and uniformly, set $f(x)=y$, and answer each query at a
new point $z\ne x$ with a fresh uniform value. This has the right law, because at most $t+1$ points (the
planted one and at most $t$ queried ones) are involved. Couple it with the *unplanted* process, which answers
every new point, including $x$, with fresh uniform values. The two processes agree until $\mathcal A$ queries
$x$. The unplanted transcript is independent of $x$. Success in the planted process requires $x$ to be a
queried point or the final output, that is, $x$ lies in a list of at most $t+1$ points determined by the
unplanted transcript up to that time. So the probability is at most $(t+1)2^{-n}$. $\square$

**Conditional bound.** Union over the fewer than $2^b$ programs of length less than $b$ and averaging over
tapes give $\mathbb E_{f,x}\Pr_w[\exists p,|p|<b,\ \text{success}]\le2^b(t+1)2^{-n}$. By Markov's inequality at
level $2/3$,
$$\Pr_{f,x}\bigl[\mathrm{pK}^{t,B_f}(x\mid f(x))<b\bigr]\le\tfrac32(t+1)2^{b-n}.$$

**Marginal bound.** Let $S_f=\{y:\mathrm{pK}^{t,B_f}(y)<b\}$; by Lemma 2.1(a), $|S_f|<3\cdot2^b$ for every $f$
(this set may depend on $f$). Let $Q_f$ be the law of $f(x)$ for uniform $x$. By Cauchy–Schwarz,
$Q_f(S_f)\le\sqrt{|S_f|\sum_yQ_f(y)^2}$. Pairwise independence gives
$\mathbb E_f\sum_yQ_f(y)^2=\Pr[x=x']+\Pr[x\ne x']2^{-n}\le2^{1-n}$. By Jensen,
$$\mathbb E_fQ_f(S_f)\le\sqrt{3\cdot2^b\cdot2^{1-n}}=\sqrt{6\cdot2^{b-n}}.$$

So the expected fraction of bad inputs is at most $\tfrac32(t+1)2^{-n/4}+\sqrt6\,2^{-n/8}\le2^{-n/9}$ for all
large stage lengths with $d_i=d$ fixed. The chosen $f_i$ has at most this fraction. (It does not matter that a
program could "compute" $f_i$ through TQBF: $f_i$ minimises exactly the quantity whose mean was bounded.)

### 4.3 The joint upper bound and the sampler

A program holding a self-delimiting code of $n$ (with $d$ and $k$ fixed in the routine) and the literal $x$
computes the stage parameters, asks the $n$ queries for the bits of $f_i(x)$ and prints $(x,f_i(x))$. With
either tape convention this costs $O_d(nL\,\mathrm{polylog}\,n)$ steps, below $t=n^d$ for large $n$ because
$d\ge16$ and $k\ge2$, including simulation overhead (and a constant slowdown such as the factor 100 of
Section 5). So $\mathrm{pK}^{t,B}(x,f_i(x))\le n+O_d(\log n)$. For $x$ not bad,
$$G^{B}_{t}(x,f_i(x))\ge 2b-n-O_d(\log n)\ge n/3$$
for large $n$.

The sampler $D^{(d)}$, on $1^n$, checks whether $n=n_i$ with $d_i=d$ by iterating the recurrence with
arithmetic capped above $n$; if so it draws $x$ and outputs $(x,f_i(x))$ using $n$ queries, and otherwise
outputs $(0^n,0^n)$. Its time is $O_d(nL\,\mathrm{polylog}\,n)\subseteq O_d(n^{\max(2,\lceil d/k\rceil)+2})$,
and at each stage length with $d_i=d$ (large enough) it satisfies the bound of Theorem 2.

### 4.4 $B_k$ is in PSPACE

Given a query $q$: for tag $00$ evaluate the formula in polynomial space. For tag $10$, decide whether
$|q|=L_i$ for some $i$ by iterating the recurrence with capped arithmetic. If so, find $f_i$: enumerate
candidates ($n(t+1)$ bits), and for each count its bad inputs exactly by enumerating inputs, tapes ($t$ bits)
and programs, simulating $t$ steps; answer queries to the current table by evaluating the candidate, queries
to TQBF directly, and queries to earlier tables recursively (they have strictly smaller length). Keep the
best candidate so far. On a query of length $N$, every relevant stage has $n\le N$ and $t\le N^k$, each frame
uses space bounded by a fixed polynomial in $N$ and $t$, and there are fewer than $N$ nested frames. So the
space is $O_k(N^{C_0k})$ for an absolute constant $C_0$. Thus $B_k\in\mathrm{PSPACE}$, and it is
PSPACE-complete via tag $00$. This completes the proof of Theorem 2. $\square$

**Proof of Corollary 2.1.** Given $\rho>0$ choose $k$ with $1/k<\rho$. Relative to $B_k$ take
$\mathcal D=\{d\ge d_\rho\}$ with $d_\rho\ge2k$, $e_d=\lceil d/k\rceil+2$, $a_d=1$, $\alpha_d=d$. Since
$n/3>d\log n$ for large $n$, the hypothesis holds with $(1+e_d+a_d)/d\le 1/k+5/d\le\rho$ for $d\ge d_\rho$
large. No ioOWF exists relative to $B_k\in\mathrm{PSPACE}$. $\square$

**Consistency with [HILNO23].** Relative to $B_k$ there is no ioOWF, yet for each fixed $d$ the sampler
$D^{(d)}$ violates same-clock SoI at $n^d$. This does not contradict a relativized [HILNO23, Theorem 1,
Item 2], whose polynomial $p$ may depend on the sampler: here it must exceed $n^d$. Indeed, inverting the
stage table needs about $t+1$ evaluations of a degree-$t$ polynomial, which takes at least $t$ steps.

## 5. A symmetric world: proof of Theorem 3

### 5.1 The machine $U^\star$

$U^\star$ uses a persistent query tape (Section 2.4) and two disjoint program formats.

1. **Ordinary mode** runs a standard efficient universal simulation slowed by a factor of 100. In $t$ steps
   it asks only queries of length at most $t/100$.
2. **Rank mode** is hardwired, not simulated. A rank program declares an output size $m$, an integer
   exponent $e\ge16$, an operation $\mathrm{op}\in\{\mathrm{marg},\mathrm{cond}\}$, integers $k\le3m$ and
   $h\le m$, and a rank. $m$ and $e$ are self-delimiting ($\log z+O(\log\log(z+2)+1)$ bits each), $k$ and
   $h$ have fixed widths determined by $m$, and the remainder of the program is the rank (at most $3m+3$
   bits). Every query has length exactly $\ell=\lfloor m^e/4\rfloor$ and consists of tag $01$, these data
   (with the rank's length), the $m$-bit condition if $\mathrm{op}=\mathrm{cond}$, padding, and an output
   index at the end. The routine writes the query once, then varies only the index suffix to collect $m$
   answer bits, and outputs exactly those $m$ bits. It aborts without output on malformed data.

For fixed $e$ and large $m$, rank mode finishes in $\ell+O_e((\ell/m)\log m+m\,\mathrm{polylog}\,m)<m^e$ steps.
The header costs $3\log m+O_e(\log\log m)$ bits beyond the rank.

**The privileged mode is necessary for this construction.** If the rank routine were simulated with the same
constant slowdown $c$ as every other program, decoders and the programs they rank could both reach query
length $t/c$, so the service could not be hidden from ranked programs by query length, under either tape
convention. The persistent tape is also needed: with a clearing tape, collecting $m$ bits would cost
$m\ell>t$ steps. Whether a symmetric world exists for a standard single-mode machine is open (Section 11).

### 5.2 The language $A$

Tag $00$ holds TQBF. Tag $01$ is a rank service defined by recursion on query length; all other entries are
$0$. For a well-formed tag-$01$ query of length $\ell$ about $(m,e)$ (with $4\ell\le m^e<4\ell+4$), let
$A_{<\ell}$ answer $A$ below length $\ell$ and $0$ at length $\ge\ell$, and set
$$S_k=\{(x,y)\in(\{0,1\}^m)^2:\ \mathrm{pK}^{m^e,A_{<\ell}}(x,y)\le k\},\quad S_k(y)=\{x:(x,y)\in S_k\},\quad T_{k,h}=\{y:2^h\le|S_k(y)|<2^{h+1}\}.$$
Operation $\mathrm{marg}$ returns the bits of the member of $T_{k,h}$ of the given lexicographic rank;
$\mathrm{cond}$ returns the bits of the member of $S_k(y)$ of the given rank. (Out-of-range ranks return $0$.)

**$A\in\mathrm{PSPACE}$.** To answer a tag-$01$ query, enumerate candidate pairs, lengths $j\le k$, tapes of
length $m^e\le4\ell+4$ and programs; count the tapes on which some $j$-bit program prints the pair within $m^e$
steps, answering subqueries of length $<\ell$ recursively, depth first, and those of length $\ge\ell$ by $0$.
Fibre sizes and ranks are computed by further counting. There are at most $\ell+1$ nested frames, each of
space polynomial in $\ell$. TQBF makes $A$ PSPACE-complete.

### 5.3 Truncation is exact at the clock $n^d$

Fix $d\ge16$, let $t=n^d$ and $\ell=\lfloor t/4\rfloor$ (the service length for $(m,e)=(n,d)$). We claim that
for every $2n$-bit target, the set of (program, tape) pairs that print it within $t$ steps is the same relative
to $A$ and to $A_{<\ell}$. Ordinary programs ask only queries of length $\le t/100<\ell$. A rank program
printing a $2n$-bit string must declare $m'=2n$. If its exponent is $e'\ge d$, its first query has length
$\lfloor(2n)^{e'}/4\rfloor>t$, so it cannot finish within $t$ steps in either world. If $e'\le d-1$, all its
queries have length $\lfloor(2n)^{d-1}/4\rfloor<\ell$ once $n>2^{d-1}$. Rank programs with $m'\neq2n$ do not
print $2n$-bit strings. Hence $S_k$ computed by the service for $(n,d)$ is the true set
$\{(x,y):\mathrm{pK}^{t,A}(x,y)\le k\}$.

### 5.4 The gap bound

Let $x,y\in\{0,1\}^n$, $k=\mathrm{pK}^{t,A}(x,y)$; ordinary literal printing gives $k\le3n$ for large $n$. Let
$h=\lfloor\log|S_k(y)|\rfloor$ (note $x\in S_k(y)$), so $y\in T_{k,h}$. By Lemma 2.1(a), $|S_k|<3\cdot2^k$,
hence $|T_{k,h}|2^h\le|S_k|$ gives $|T_{k,h}|<3\cdot2^{k-h}$. The rank of $y$ in $T_{k,h}$ has at most $k-h+2$
bits and the rank of $x$ in $S_k(y)$ at most $h+1$ bits. The two rank programs (with $m=n$, $e=d$) are
deterministic and finish within $t$. Therefore
$$\mathrm{pK}^{t,A}(y)\le k-h+2+3\log n+O_d(\log\log n),\qquad \mathrm{pK}^{t,A}(x\mid y)\le h+1+3\log n+O_d(\log\log n),$$
and $G^A_t(x,y)\le6\log n+O_d(\log\log n)+3\le d\log n=\log t$ for large $n$. $\square$

Theorem 2's construction (for any $k$) uses only ordinary mode, so it holds for $U^\star$ as well; in $B_k$,
rank programs read only zeros. The two worlds therefore use the same machine.

## 6. The exponent law: proof of Theorem 4

Throughout this section fix an arbitrary language $O$ (possibly empty). The universal machine, samplers,
inverters and the function $F$ below all have $O$-access with the same tape convention, and $U$ is efficient
(Section 2.1). Nothing else about $U$ is used; in particular no rank mode. All exponents refer to worst-case
running times.

### 6.1 The ratio of a world

Call $(d,\alpha,e,a,D)$ **admissible** if $d\ge16$ is an integer, $\alpha>0$, $e,a\ge0$, $D$ is a uniform
$O$-oracle sampler running in time $O(n^e)$, and for infinitely many $n$
$$\Pr_{D_n}[G_{n^d}>\alpha\log n]\ge n^{-a}.$$
Define
$$R_O=\sup\Bigl(\{1\}\cup\Bigl\{\frac{\min(d,\alpha)}{1+e+a}:(d,\alpha,e,a,D)\text{ admissible}\Bigr\}\Bigr).$$
This is a supremum over single tuples, each at one clock; it is not a limit over $d$. Since a sampler writes
$2n$ bits, $e\ge1$, so a clock $d$ contributes ratios at most $d/2$; $R_O=\infty$ forces admissible tuples at
unboundedly many clocks.

### 6.2 One explicit inversion problem

**The seed sampler $E$.** At scale $M$ let $s=2M$. A seed $z\in\{0,1\}^s$ is parsed as two fields of
$\lceil\log M\rceil+1$ bits, read as integers $i,n$ (a dummy output if either is $0$ or exceeds $M$), then $M$
coins, then ignored bits. $E(z)$ runs machine $i$ of a directly parsable enumeration on $1^n$ for at most $M$
simulated steps, using one coin per step, and outputs $(U,V)=(x0^{M-n},y0^{M-n})$ if the result is two
$n$-bit fields $(x,y)$, else $(0^M,0^M)$. Each $(i,n)\in[1,M]^2$ has seed mass at least $1/(16M^2)$. Define two
*modes*:
$$(U_0,V_0)=(U,V),\qquad (U_1,V_1)=(V,0^M).$$

**The function $F$.** At input length $m=M^3$, $F$ parses from its input disjoint fields: a seed $z$
($s$ bits), a mode bit $j$, a binary $(s+8)\times s$ matrix $\mathsf A$ and vector $\mathsf b\in\{0,1\}^{s+8}$
(defining the affine hash $H(z)=\mathsf Az+\mathsf b$ over $\mathbb F_2$), and a field $w$ of
$\lceil\log(s+9)\rceil$ bits read as $h\in[0,s+8]$ (overflow read as $0$). Remaining input bits are ignored. It
outputs
$$F(\text{input})=\bigl(j,\ w,\ \mathsf A,\ \mathsf b,\ V_j(z),\ H(z)_{1..h}\bigr),$$
padded with zeros to $m$ bits. At lengths that are not cubes of large enough $M$, $F$ is the identity. $F$ is
one polynomial-time $O$-oracle algorithm, independent of $O$'s answers, of every sampler and of every clock;
let $e_0$ be an absolute exponent for its running time (for instance $e_0=2$ in terms of $m$). For distinct
seeds the hash values, and every prefix of them, are pairwise independent and uniform over the choice of
$(\mathsf A,\mathsf b)$.

**The inversion exponent.** Let $\lambda_O$ be the least integer $\lambda\ge1$ for which some randomized
$O$-oracle algorithm, on input length $M^3$, runs in time $O(M^\lambda)$ and outputs a preimage of $F$ with
failure probability at most $M^{-10}$ (over a uniform input and its coins) for **all sufficiently large** $M$.
Put $\lambda_O=\infty$ if there is none. (Measuring in $M$ rather than the input length $m=M^3$ only rescales by
a factor $3$.)

### 6.3 A coding lemma from one inversion

**Lemma 6.1 (seed-hash coding).** Suppose $\lambda=\lambda_O<\infty$, witnessed by an inverter $I$. There is an
absolute constant $L$ such that for each mode $j$, for all large $M$, except on a set of pairs of mass $O(M^{-9})$
under the law of $(U_j,V_j)(z)$ for a uniform seed $z$,
$$\mathrm{pK}^{M^{\lambda+L}}(u\mid v)\le-\log\Pr_z[U_j=u\mid V_j=v]+O(\log M),$$
where the $O(\log M)$ coefficient is absolute. The code size and time constant of $I$ affect only how large $M$
must be.

*Proof.* Fix $j$ and a pair $(u,v)$ in the support. Let $S$ be the number of seeds with $V_j(z)=v$ and $W$ the
number with $(U_j,V_j)(z)=(u,v)$; so $\Pr[U_j=u\mid V_j=v]=W/S$. Put
$$h=\lceil\log S\rceil+8\ (\le s+8),\qquad k=\max(0,\lfloor\log W\rfloor-8).$$
These depend on $(u,v)$ only and will be written into the description; nobody has to compute them.

*Failure of $I$ on the relevant inputs.* Let $\delta(u,v)$ be the probability that $I$ fails on
$F(z,j,w_h,\mathsf A,\mathsf b,\ldots)$, where $z$ is uniform in the $W$-element fibre, $w_h$ encodes $h$,
$(\mathsf A,\mathsf b)$ and the ignored bits are uniform, and the probability includes $I$'s coins. A uniform
input of $F$ has mode $j$ and a given $w$ with probability $2^{-1-|w|}$, and the overall failure of $I$ is at
most $M^{-10}$. Since failure probabilities are non-negative, restricting to mode $j$ and to the value $w$
determined by each seed gives
$$\mathbb E_{(u,v)}\delta(u,v)\le 2\cdot2^{\lceil\log(s+9)\rceil}M^{-10}=O(M^{-9}).$$
By Markov's inequality, $\delta\le1/64$ except on pair mass $O(M^{-9})$. Fix such a pair.

*What the public tape provides.* The public tape supplies $(\mathsf A,\mathsf b)$, a uniform $p\in\{0,1\}^k$ and
coins for $I$. Call a seed in the $W$-fibre a *hit* if $H(z)_{1..k}=p$, and let $Z$ be the number of hits, with
mean $D_*=W2^{-k}$. If $k=0$ then $Z=W=D_*$. Otherwise $D_*\ge256$, the hit indicators are pairwise independent,
so $\mathrm{Var}Z\le D_*$ and $\Pr[Z<D_*/2]\le4/D_*\le1/64$. Call a seed *bad* if it shares its $h$-bit hash
prefix with another of the $S$ seeds (probability at most $S2^{-h}\le1/256$ over $(\mathsf A,\mathsf b)$), or if
$I$ fails on its $F$-value with these coins. Use the same coins for every seed. Since $p$ is independent of
$(\mathsf A,\mathsf b)$ and the coins, the expected number of bad hits is at most $D_*(1/256+\delta)$, and by
Markov at least $D_*/2$ hits are bad with probability at most $2(1/256+1/64)$. So with probability at least
$1-1/64-10/256>2/3$ there is a good hit $z^*$.

*What the description provides.* The description consists of a header (self-delimiting $M$, $j$, $h$, $k$:
$O(\log M)$ bits) and the $h-k$ hash bits $H(z^*)_{k+1..h}$ of a good hit. The decoder, given $v$ and the tape,
writes the $F$-output $(j,w_h,\mathsf A,\mathsf b,v,\,p\,H(z^*)_{k+1..h})$, runs $I$ once with the tape's
coins, evaluates $U_j$ on the seed field of the returned preimage and outputs it. Any valid preimage has the
same $j$, $w$, $(\mathsf A,\mathsf b)$, $V_j$-value $v$ and $h$-bit hash prefix as $z^*$; as $z^*$ is the only
one of the $S$ seeds with this prefix, its seed field is $z^*$ (ignored input bits need not agree). So the
decoder prints $u$. The suffix may depend on the tape, but its length $h-k$ is fixed for the target, so the
description length is the same for every good tape, as the definition of $\mathrm{pK}$ requires. The payload
is at most $h-k\le\log(S/W)+18$.

*Time.* Writing the $M^3$-bit instance, evaluating $E$ and $H$, running $I$ under quasi-linear simulation and
resetting the query tape fit in $M^{\lambda+L}$ steps for an absolute $L$. No probability estimation and no
enumeration of fibres is needed. $\square$

**Mode 1 needs no inverter.** In mode 1, $V_1\equiv0^M$, so $S=2^s$ and $h=s+8$; any solution $z'$ of the linear
system $H(z')_{1..h}=$ given bits is a valid preimage, and Gaussian elimination finds one in $\mathrm{poly}(M)$
time. Mode 1 of Lemma 6.1 is therefore the unconditional efficient coding theorem
$\mathrm{pK}^{\mathrm{poly}(M)}(v)\le-\log E^Y_M(v)+O(\log M)$ of Lu, Oliveira and Zimand [LOZ22] ([HILNO23,
Theorem 7]) for the fixed sampler $E$, re-derived so that it holds relative to every oracle with an absolute
exponent. The exponent $\lambda_O$ enters only through mode 0, conditional coding, which is the contrast
[HILNO23, p. 6] draws between coding and conditional coding.

### 6.4 Upper bound: $R_O\le C\lambda_O$

Assume $\lambda=\lambda_O<\infty$ and fix an admissible tuple $(d,\alpha,e,a,D)$. Put
$B=\lceil e+a+2\rceil\le3(1+e+a)$ and $M=n^B$. For large $n$, $D$'s code index is at most $M$ and $D$ halts within
$M$ steps, so the branch $(i_D,n)$ of $E$ outputs $(u,v)=(x0^{M-n},y0^{M-n})$ with $(x,y)\sim D_n=:J$, and
$E_M(u,v)\ge J(x,y)/(16M^2)$.

Suppose $d>(\lambda+L')B$, where $L'\ge L$ is an absolute constant that also covers padding the condition,
reading a self-delimiting $n$ and keeping the first $n$ output bits. Then both descriptions of Lemma 6.1 can
be run within the clock $n^d$ on a prefix of the public tape (mode 0 with condition $y$ padded; mode 1 with
zeros supplied internally). Outside the union of the two exceptional sets, which has mass $O(M^{-9})$ under $E$
and hence $O(M^{-7})$ on this branch,
$$\mathrm{pK}^{n^d}(x\mid y)+\mathrm{pK}^{n^d}(y)\le-\log E_M(u\mid v)-\log E^Y_M(v)+O(\log M)\le-\log J(x,y)+O(\log M).$$
As in Section 3.3 the marginal cancels in the mixture before restricting to the branch. The joint lower bound
of Section 3.3 fails with probability at most $2(3n+1)M^{-5}$. So the gap is at most $KB\log n$, for an absolute
$K$, outside probability $O(M^{-4})<n^{-a}$ at all large $n$. Admissibility therefore forces
$d\le(\lambda+L')B$ or $\alpha\le KB$, that is $\min(d,\alpha)\le(\lambda+L'+K)\cdot3(1+e+a)$. Taking
$C=3(1+L'+K)$ gives $R_O\le C\lambda_O$.

The quantifier order is $O$, then $I$, then the tuple, then $n$; no constant depends on anything chosen later.
The sampler's own code lies inside the seed and is paid for by $-\log J$, so $K$ does not depend on $D$; this is
why the universal mixture is used.

### 6.5 Lower bound: $R_O\ge c\lambda_O$

Let $D_F$ be the sampler that draws a uniform $x\in\{0,1\}^n$ and outputs $(x,F_n(x))$; it runs in time
$O(n^{e_0})$. Take an absolute $d_0\ge16$ such that for $d\ge d_0$ and large $n$ the literal joint description
(print $x$, compute $F$) and the verification below fit in $n^d$ steps. Fix $d\ge d_0$, $t=n^d$, and consider
large cubes $n=M^3$. Then $\mathrm{pK}^t(x,y)\le n+\log n$. With $S_y=|F_n^{-1}(y)|$, Lemmas 2.1 and 2.2 give
$\mathrm{pK}^t(y)\ge n-\log S_y-8\log n$ except with probability $O(n^{-7})$.

Suppose $(d,d,e_0,5,D_F)$ is **not** admissible, so eventually $\Pr[G_t>d\log n]<n^{-5}$. Then outside mass
$O(n^{-5})$, $\mathrm{pK}^t(x\mid y)\le\log S_y+(d+9)\log n$. Since $x$ given $y$ is uniform on its fibre, by
Markov at least half of the fibre satisfies this bound except on image mass $O(n^{-5})$. For such $y$, the
guess-and-run trial of Section 3.1 (a length in $[0,2n]$ with probability at least $1/(4n+2)$, a uniform program
of that length, a fresh tape, $t$ steps, verification) returns some qualifying preimage with probability at
least $\Omega(n^{-(d+10)})$; these events are disjoint over $x$. Repeating $n^{d+13}$ times gives average
failure $O(n^{-5})+\exp(-\Omega(n^3))<M^{-10}$, with total time $O(n^{2d+14})=O(M^{6d+42})$ including
simulation and tape resets. Hence $\lambda_O\le6d+42$.

Contrapositively, if $\lambda_O>6d+42$ then $(d,d,e_0,5,D_F)$ is admissible and $R_O\ge d/(e_0+6)$. For finite
$\lambda_O\ge\max(85,12d_0)$ take $d=\lfloor\lambda_O/12\rfloor$; for smaller $\lambda_O$ use $R_O\ge1$; for
$\lambda_O=\infty$ every $d\ge d_0$ is admissible and $R_O=\infty$. This gives $R_O\ge c\lambda_O$ with an
absolute $c>0$. In particular the single sampler $D_F$ attains $R_O$ up to absolute factors in every world.

A rough count of the constants (in-house, unreviewed) gives $C$ below $100$ and $c$ about $1/200$, so the lower
bound is the floor $1$ until $\lambda_O$ is in the hundreds.

### 6.6 The infinite case, consequences and limits

**$\lambda_O=\infty\iff R_O=\infty\iff$ ioOWF relative to $O$.** The first equivalence is Sections 6.4–6.5. If an
ioOWF exists, the proof of Section 3.1 (which uses only evaluation, counting and verified trials, with the same
oracle throughout) gives admissible tuples with ratio $d/(e+2)$ for every large $d$, so $R_O=\infty$.

Conversely suppose no ioOWF exists. Let $P$ be the function that, at lengths $M^{15}$, applies $F$ independently
to $r=M^{12}$ blocks of $M^3$ bits, and is the identity elsewhere. Negating io one-wayness for $P$ gives one
probabilistic polynomial-time inverter and a constant $c_1$ with success at least $\epsilon=M^{-c_1}$ at all large
$M$. For one image $y$ of $F$, let $q(y)$ be the success probability when $y$ is inserted at a uniform position
among $r-1$ honest independent images; call $y$ bad if $q(y)<\epsilon/(2r)$, and let $\delta$ be the bad mass.
Success with some bad coordinate has probability at most $r\,\mathbb E[\mathbf 1_{\mathrm{bad}}(y)q(y)]\le\epsilon/2$,
so $(1-\delta)^r\ge\epsilon/2$ and $\delta\le\ln(2/\epsilon)/r=O(\log M/M^{12})$. On a good image one trial
succeeds with probability at least $\epsilon/(4r)$; verifying the component and repeating $M^{c_1+14}$ times gives
failure below $M^{-10}$ at all large $M$. So $\lambda_O<\infty$. This is Yao's weak-to-strong argument [Yao82]
(see [Gol08, Theorem 7.5] [verify]) inside one oracle world.

**Theorem 1 relativizes.** Item 3 of Theorem 1 provides admissible tuples with ratios tending to infinity, so
$R_O=\infty$ and hence ioOWFs exist relative to $O$. With Section 3.1, which relativizes, Theorem 1 holds
relative to every oracle. (This replaces the use of [HILNO23] in Section 3.3, whose relativization we did not
check.) For example, relative to a random permutation oracle, which has an ioOWF with probability 1, item 3 is
inhabited.

**The parameters of $B_k$.** $R_{B_k}\ge k$: the samplers of Theorem 2 give admissible tuples
$(d,d,\max(2,\lceil d/k\rceil)+2,1,D^{(d)})$, whose ratios tend to $k$ as $d\to\infty$ with $k$ fixed.
$\lambda_{B_k}=O(k)$: deciding whether some completion of a given input prefix maps to a given image of $F$ at
scale $M$ takes deterministic space $\mathcal S=M^{O(k)}$ with an absolute constant in the exponent (enumerate
completions; $F$'s queries have length $\mathrm{poly}(M)$ with an absolute exponent and are answered in the space
of Section 4.4). The configuration-reachability reduction (midpoint guessing, one recursive occurrence per level,
$O(\mathcal S)$ levels) writes an equivalent quantified Boolean formula in time polynomial in $\mathcal S$ with an
absolute degree. Asking tag $00$ for successive prefix bits finds a preimage with certainty in time $M^{O(k)}$.
Theorem 4 then gives $R_{B_k}=\Theta(k)=\lambda_{B_k}$. Relative to TQBF itself the same argument gives
$\lambda_{\mathrm{TQBF}}=O(1)$, so $R_{\mathrm{TQBF}}$ is bounded by an absolute constant.

**Consequence (9).** In a world $O$ without ioOWFs, every admissible tuple satisfies
$$1+e+a\ \ge\ \frac{\min(d,\alpha)}{C\lambda_O}.\tag{9}$$
The bound is on the sum $e+a$; it does not bound $e$ alone if the tail exponent may grow. By the parameters of
$B_k$, the dependence on $O$ cannot be removed.

**No finite-length reading.** The constants $c,C$ bound exponents only. The length from which the bounds hold
depends on the inverter and on the sampler; the branch of $E$ that runs $D$ exists only once $M$ exceeds $D$'s code
index, which is exponential in its code length. So Theorem 4 says nothing at any fixed finite length. This
resembles the program-enumeration bottleneck in Levin's universal constructions; Trevisan [Tre10] shows that a
fully polynomial uniform reduction from an arbitrary one-way function to a fixed one is impossible relative to an
oracle (ECCC abstract), so we do not expect the onset to be made polynomial in code length by relativizing means.

**A consequence for the unrelativized world.** Any unconditional admissible tuple with ratio $\rho$ in the
ordinary world gives $\lambda_\emptyset\ge\rho/C$: no randomized algorithm inverts the explicit, nearly linear-time
function $F$ with failure $M^{-10}$ in time $O(M^{\lceil\rho/C\rceil-1})$. For large $\rho$ this is a superlinear
average-case lower bound for an NP search problem, which no current technique gives. Conversely, any conjectured
fine-grained inversion exponent for $F$ becomes a conjectured value of $R_\emptyset$.

## 7. Fine-grained one-way functions: proof of Theorem 5

Fix $O$. Consider length-preserving deterministic $O$-oracle functions $f$ computable in time $O(n^e)$ with
$e\ge1$. Call an integer $q\ge1$ **hard for $f$** if every randomized $O$-oracle algorithm running in time
$O(n^q)$ inverts $f$ (outputs any preimage, on a uniform input) with probability below $n^{-q}$ at infinitely many
lengths; the lengths may depend on the algorithm. Put
$$\Gamma_O=\sup\bigl(\{1\}\cup\{q/(1+e):\ q\text{ hard for such an }f\}\bigr),$$
and let $\Gamma_O(P)$ be the same supremum for the single product function $P$ of Section 6.6, with one fixed
absolute evaluation exponent $e_P$.

**Theorem 5 (restated).** With absolute comparison constants, $\Gamma_O(P)\asymp\Gamma_O\asymp R_O\asymp\lambda_O$.

*Proof.* $\Gamma_O(P)\le\Gamma_O$ trivially.

*$\Gamma_O=O(R_O)$.* Let $q$ be hard for $f$. If $q<100(1+e)$, the floor $R_O\ge1$ suffices. Otherwise put
$d=\lfloor q/4\rfloor$, so $d>e+2$ and the literal joint description of $(x,f(x))$ fits the clock $n^d$. Use the
sampler $D_f$ of $(x,f(x))$, of time $O(n^e)$. If $(d,d,e,5,D_f)$ were not admissible, the argument of Section 6.5
(with $f$ in place of $F$) would give an inverter of time $O(n^{2d+14})$ succeeding with probability $1-O(n^{-5})$
at all large $n$. As $2d+14\le q$, this contradicts hardness. So $R_O\ge d/(e+6)\ge q/(48(1+e))$.

*$\lambda_O=O(\Gamma_O(P))$.* If $q$ is not hard for $P$, some algorithm of time $O(\ell^q)$ inverts $P$ with
probability at least $\ell^{-q}$ at all large lengths $\ell=M^{15}$. Apply the amplification of Section 6.6 with
$\epsilon=M^{-15q}$. One trial costs $O(M^{15q+C_2})$ for an absolute $C_2$ (generating the other images, resetting
the tape, verifying), and $M^{15q+14}$ trials give failure below $M^{-10}$. So $\lambda_O\le30q+14+C_2$.
Contrapositively, if $\lambda_O$ is large and finite, $q=\lfloor\lambda_O/60\rfloor$ is hard for $P$, so
$\Gamma_O(P)\ge q/(1+e_P)$; if $\lambda_O=\infty$, every $q$ is hard for $P$; for bounded $\lambda_O$ use the floor.

Combining with Theorem 4 closes the chain. $\square$

**Common hard lengths.** The definition allows the hard lengths to depend on the algorithm. When $e\le q$ this can
be strengthened: for fixed $f$ and $q$ there is one infinite set of lengths along which every time-$O(n^q)$
algorithm eventually has success below $n^{-q}$. For each finite list of algorithms, running all members and
verifying their answers with $f$ is again a time-$O(n^q)$ algorithm whose success dominates each member's, so it has
infinitely many hard lengths; enumerating the countable class and choosing a strictly increasing length for each
initial segment gives the set. This does not improve the success exponent.

**Reading.** Theorem 5 says that the best same-clock SoI ratio of a world equals, up to absolute factors, the best
ratio between hardness exponent and evaluation exponent of a fine-grained one-way function in that world, and that
one explicit product function is optimal for both. At finite $\lambda_O$ it gives neither negligible success at the
stated time nor a characterization of any single prescribed clock.

## 8. Algebrization: proof of Theorem 6

### 8.1 Extension access

We follow Aaronson and Wigderson [AW09]. For an oracle $O=(O_m)$ with $O_m:\{0,1\}^m\to\{0,1\}$, an extension over
a finite field $\mathbb F$ is a polynomial $\widetilde O_{m,\mathbb F}:\mathbb F^m\to\mathbb F$ agreeing with $O_m$ on
the Boolean cube, with multidegree bounded by one constant for all $m,\mathbb F$ [AW09, Definition 2.2]; an extension
over the integers is defined similarly, with an additional polynomial bound on the size of values [AW09,
Definition 6.1]. A class inclusion $\mathcal C\subseteq\mathcal D$ algebrizes if $\mathcal C^{O}\subseteq\mathcal D^{\widetilde O}$
for all $O,\widetilde O$, and a separation $\mathcal C\not\subseteq\mathcal D$ algebrizes if
$\mathcal C^{\widetilde O}\not\subseteq\mathcal D^{O}$ for all $O,\widetilde O$ [AW09, Definition 2.3]. Our statements
are not class inclusions, so we fix the convention explicitly and use the strongest assignment available.

We use the **canonical** extension: the unique multilinear extension of each slice $O_m$, over every finite field
and over the integers, simultaneously. It has multidegree $1$ and satisfies both definitions.

**Two-channel machine.** Programs, samplers and inverters may use *Boolean access* (raw bits, denoted $0$) or *full
access* (raw bits plus extension queries, denoted $+$). A full-access query names a finite field or the integers, an
arity $m$, a point (an explicit list of $m$ fixed-width field coordinates, or $m$ signed binary integers in
sign-magnitude with at least one bit each) and the index of the requested answer bit (sign or magnitude bit for
integers; indices past the length and malformed requests give $0$). Field names are canonical (characteristic and
degree, with a fixed irreducible polynomial) and padded to at least $\lceil\log|\mathbb F|\rceil$ bits. As before,
every query cell costs one step, so a computation of $t$ steps queries arities at most $t$; in $U^\star$'s ordinary
mode at most $t/100$. Raw-only computations and rank mode are identical under both kinds of access. We write
$P^i_t$ for $\mathrm{pK}^t$ with access $i\in\{0,+\}$ and, for $n$-bit $x,y$,
$$G^{i,j}_t(x,y)=P^i_t(x\mid y)+P^i_t(y)-P^j_t(x,y).$$
Every Boolean program is a full-access program, so $P^+\le P^0$, and
$G^{+,0}_t\le G^{0,0}_t,\,G^{+,+}_t\le G^{0,+}_t$. A lower bound on $G^{+,0}$ (extension-assisted descriptions
against a Boolean joint printer) bounds all four from below; an upper bound on $G^{0,+}$ bounds all four from above.

**Theorem 6 (precise form).**
(a) For each $k\ge2$ there is a PSPACE-complete language $B'_k$ such that, with canonical extensions, for every
$d\ge16$ a **Boolean** sampler running in time $O_d(n^{\max(2,\lceil d/k\rceil)+2})$ has
$\Pr[G^{+,0}_{n^d}\ge n/3]\ge1-2^{-\Omega(n)}$ for infinitely many $n$.
(b) For $U^\star$ there is a PSPACE-complete language $A'$ such that, with canonical extensions,
$G^{0,+}_{n^d}(x,y)\le6\log n+O_d(\log\log n)$ for all $n$-bit pairs at all large $n$, for every $d\ge16$.
(c) In both worlds, polynomial time with either access equals PSPACE, and every function computable in polynomial
time with full access is inverted on every image, given the input length, by a deterministic polynomial-time
algorithm with Boolean access.
(d) For $B'_k$ and $i\in\{0,+\}$, the parameters of Section 6 computed with access $i$ throughout satisfy
$R_i=\Theta(k)=\lambda_i$.

So under every assignment of access to sampler, descriptions, joint printer, function and inverter, (a) and (c)
give a world with linear-ratio samplers and no ioOWF, and (b) gives a world in which no fixed-clock witnesses
exist for $U^\star$. The statements of Corollary 2.1 and of the "$\mathsf T_d$" discussion therefore fail to
algebrize in this sense, and by (d) and Theorem 4 (with access $i$) no sublinear family exists in these worlds.

### 8.2 A conditional moment estimate

**Lemma 8.1.** Let $N\ge1$, $0<p<1$, $c$ a positive integer, and let $a_1,\ldots,a_N$ be $2c$-wise independent
Bernoulli($p$) bits. Let $\mathcal E$ be an event of probability at least $2^{-2c}$ and $r_i=\Pr[a_i=1\mid\mathcal E]$.
Then
$$\Delta=\sum_i\frac{(r_i-p)^2}{r_i+p}\le16c^2.$$

*Proof.* Put $w_i=(r_i-p)/(r_i+p)\in[-1,1]$ and $Z=\sum_iw_i(a_i-p)$. Then $\mathbb E[Z\mid\mathcal E]=\Delta$ and
$\sum_iw_i^2p(1-p)\le\Delta$. Expand $\mathbb E Z^{2c}$ (unconditionally) over index tuples and group the tuples by
the partition of the $2c$ positions into classes of equal index. By $2c$-wise independence the expectation factors
over classes; a singleton class contributes $\mathbb E[a_i-p]=0$; a class of size $s\ge2$ contributes at most
$|w_i|^sp(1-p)\le w_i^2p(1-p)$ in absolute value. So a partition with $j\le c$ classes contributes at most
$\Delta^j$ (dropping distinctness only enlarges the sum), and there are at most $(2c)^{2c}$ partitions. By Jensen,
$2^{-2c}\Delta^{2c}\le\Pr[\mathcal E]\,\mathbb E[Z\mid\mathcal E]^{2c}\le\mathbb E Z^{2c}\le(2c)^{2c}\max(1,\Delta^c)$, so
$\Delta\le16c^2$. $\square$

### 8.3 Guessing a row by communication

**Lemma 8.2.** Let $N=2^n$ with $n$ even, and let $c\ge n$ be an integer. Alice and Bob hold independent columns of
$N$ entries, each entry a uniform $n/2$-bit string, the entries within a column $2c$-wise independent. Let $f(i)$ be
the concatenation of the two entries in row $i$. Both receive $y=f(X)$ for a uniform row $X$. Every deterministic
protocol (public coins fixed) exchanging at most $c$ bits, whose output $\widehat X$ is determined by the transcript
and $y$, satisfies $\Pr[\widehat X=X]=O(c^2/\sqrt N)$.

*Proof.* Fix $y$. In the *null* experiment the columns are drawn without conditioning; let $P$ be the transcript
law. Let $a_i$ ($b_i$) indicate that Alice's (Bob's) entry in row $i$ equals her (his) half of $y$; these are
$2c$-wise independent Bernoulli($p$), $p=N^{-1/2}$. Write $P^i_A,P^i_B,P^i_*$ for the transcript laws conditioned on
$a_i=1$, on $b_i=1$, and on both. In the true experiment, given $y$, $X$ is uniform (every row is uniform), and given
$X=i$ the transcript law is $P^i_*$.

Use $h^2(P,Q)=\frac12\sum_z(\sqrt{P(z)}-\sqrt{Q(z)})^2$ and $r_i(z)=\Pr[a_i=1\mid z]$. Then
$h^2(P^i_A,P)=\frac1{2p}\mathbb E_{z\sim P}(\sqrt{r_i(z)}-\sqrt p)^2$ and $(\sqrt r-\sqrt p)^2\le(r-p)^2/(r+p)$. For
leaves $z$ of probability at least $2^{-2c}$, Lemma 8.1 bounds $\sum_i$ by $16c^2$. For other leaves the sum is at most
$\sum_i(r_i+p)\le2N$, and these leaves have total probability at most $2^c\cdot2^{-2c}\le N^{-1}$ since $c\ge n$. So
$\sum_ih^2(P^i_A,P)\le(16c^2+2)/(2p)$, and likewise for Bob.

Each leaf is a rectangle in the two independent columns, so $P^i_*(z)P(z)=P^i_A(z)P^i_B(z)$ pointwise. Hence
$h^2(P^i_*,P)=1-\sum_z\sqrt{P^i_AP^i_B}=h^2(P^i_A,P^i_B)\le2h^2(P^i_A,P)+2h^2(P^i_B,P)$ by the triangle inequality for
$h$. For the event $\mathcal E_i=\{\widehat X=i\}$, $P^i_*(\mathcal E_i)\le2P(\mathcal E_i)+4h^2(P^i_*,P)$ (square
$\sqrt{P_*}\le\sqrt P+|\sqrt{P_*}-\sqrt P|$ at each leaf). The $\mathcal E_i$ are disjoint, so
$$\Pr[\widehat X=X]=\frac1N\sum_iP^i_*(\mathcal E_i)\le\frac2N+\frac{16}{N}\cdot\frac{16c^2+2}{2p}=O(c^2/\sqrt N).\qquad\square$$

### 8.4 The positive world $B'_k$

Use the stages, tags and sampler of Section 4 (every stage length $n$ is even), with stage arity
$m=n^{\max(2,\lceil d/k\rceil)}$ in place of $L$. Put $c=100(t+1)^3$. A trial table is given by two independent
uniform polynomials $g_A,g_B$ of degree at most $2c-1$ over $\mathbb F_{2^n}$ (for large $n$, $2c\le2^n$), and
$f(z)$ is the first $n/2$ coordinates of $g_A(z)$ followed by the first $n/2$ coordinates of $g_B(z)$. Within each
half, rows are $2c$-wise independent and uniform; full rows are pairwise independent and uniform. All other entries
are as in Section 4, and every slice has canonical extensions. There are no masks.

**Lemma 8.3.** Fix a program and public tape with full access running at most $t$ steps. Over a uniform trial table
and uniform $X$, the probability that it prints $X$ on condition $f(X)$ is $O(c^2\,2^{-n/2})$.

*Proof.* Alice holds $g_A$ and Bob holds $g_B$; both know the fixed earlier stages and all fixed entries. They
simulate the computation publicly. A raw query to the current table concerns one output bit, owned by one party, who
sends it (one bit). Queries to other arities are answered from fixed data; no later stage is reachable. An extension
query at the current arity $m$ and point $z$ has value $\sum_{w\in\{0,1\}^m}S(w)\prod_{j:w_j=1}z_j\prod_{j:w_j=0}(1-z_j)$,
where $S$ is the slice; the part from fixed entries is known, and each remaining $S(w)$ belongs to exactly one party.
Each party sends its partial sum: over a field at most $\lceil\log|\mathbb F|\rceil\le t$ bits; over the integers,
since $m\le t$, $|z_j|\le2^t$ and there are at most $2^m$ terms, at most $4(t+1)^2$ bits. Message lengths are padded
deterministically. At most $t$ queries cost fewer than $8t(t+1)^2<c$ bits in total, with arbitrary switching between
fields, integers and raw bits, and the output is determined by the transcript. Lemma 8.2 applies. $\square$

**Choice and gap.** Let $b_x=\lfloor7n/16\rfloor$ and $b_y=\lfloor15n/16\rfloor$. Summing Lemma 8.3 over programs of
length below $b_x$ and charging the $2/3$ tape success,
$\Pr[P^+_t(X\mid f(X))<b_x]=O(c^2\,2^{-n/16})$. Pairwise independence of full rows gives, as in Section 4.2,
$\mathbb E\,Q_f(\{y:P^+_t(y)<b_y\})\le\sqrt{6\cdot2^{b_y-n}}$. Choose the lexicographically first trial minimizing the
fraction of rows failing either bound; along the stages of each fixed $d$ this fraction is $2^{-\Omega(n)}$. The
Boolean joint description of Section 4.3 gives
$$G^{+,0}_t\ge b_x+b_y-n-O_d(\log n)\ge3n/8-O_d(\log n)\ge n/3$$
off the exceptional rows, for large stage lengths. The sampler is the Boolean sampler of Section 4.3.

**PSPACE.** A trial is $4cn$ coefficient bits. The search of Section 4.4 applies; extension answers at the current
arity are computed by streaming the interpolation sum over the cube (integer values with a polynomial-size
accumulator), and answers at earlier stages recursively after recovering their selection. Queries of length $N$ are
decided in space $O_k(N^{C'k})$ for an absolute $C'$. This proves (a).

### 8.5 The negative world $A'$

Keep Section 5's tags with canonical extensions on every arity, and let the rank service at length
$\ell=\lfloor m^e/4\rfloor$ rank pairs by **full-access** joint cost $P^+_{m^e}$, computed with all slices of arity at
least $\ell$ set to zero. Full-access ordinary programs reach only arities at most $t/100<\ell$, so the truncation
argument of Section 5.3 holds verbatim (rank programs are Boolean). With $r=P^+_t(x,y)\le3n$ and
$S=\{(u,v):P^+_t(u,v)\le r\}$, Lemma 2.1(a) and the Boolean rank programs of Section 5.4 give
$P^0_t(y)\le r-h+2+3\log n+O_d(\log\log n)$ and $P^0_t(x\mid y)\le h+1+3\log n+O_d(\log\log n)$, hence the bound on
$G^{0,+}$. Computing an extension at an arity below $\ell$ streams the cube of that arity and evaluates raw bits
there recursively, so $A'\in\mathrm{PSPACE}$. This proves (b), again only for $U^\star$.

### 8.6 Inversion and rates

Every answer of either interface is computable in PSPACE, and tag $00$ provides TQBF through Boolean access. For a
function computed in polynomial time with full access, deciding whether an input prefix extends to a preimage of a
given image is in PSPACE; asking tag $00$ prefix by prefix inverts every image with Boolean access. This proves (c).
For (d), $R_i\ge k$ follows from (a) and the ordering of the gaps, and $\lambda_i=O(k)$ from the space bound in
Section 8.4 and the reduction of Section 6.6. The proof of Theorem 4 uses only that all machines share one access
model and quasi-linear simulation, so it applies to each interface $i$ and gives $R_i=\Theta(k)=\lambda_i$. $\square$

**Not included.** A strengthening of (a) to gap $n-O_{d,a}(\log n)$ except on mass $n^{-a}$, using one party per
output bit, is under in-house review and is not claimed here. A version of (a) with randomized vanishing masks (rather
than canonical extensions) over fields of odd characteristic also exists in our notes; the canonical version above
supersedes it.

## 9. Why direct products do not help

Let $P\in\{\mathrm{pKt},\mathrm{rKt}\}$ and $g=g_P$. A **batch** of size $r$ from $D$ is $r$ independent samples
$(x_i,y_i)\sim D_n$, written $X^r=x_1\cdots x_r$, $Y^r=y_1\cdots y_r$, with $N=nr$. For a threshold $C\log n$ let $H$
count the samples with $g(x_i,y_i)\ge C\log n$. *Direct-product amplification* would assert constants $c,\delta>0$,
$K\ge0$ with
$$\Pr\bigl[g(X^r,Y^r)\ge cH\log n-K\log N\bigr]\ge\delta \tag{DP}$$
along the lengths where the single-copy violation probability is at least $n^{-a}$, for $r=\lceil n^{a+1}\rceil$. If it
held, a witness of [HMO26, Theorem 4] would give $\Omega(n\log n)$ gaps for a single batch sampler, independent of $C$.

### 9.1 An unconditional batch ceiling

**Theorem 7.** Let $D$ be a sampler running in time $2^{O(n)}$ and $P\in\{\mathrm{pKt},\mathrm{rKt}\}$. There is a
constant $A_D$ (depending on $D$ and $U$) such that for all integers $n,r,u\ge1$, with $N=nr$,
$$\Pr_{D_n^{\otimes r}}\bigl[g(X^r,Y^r)>A_D\,(n+\log(2N)+u)\bigr]\le2^{-u}.$$
The proof uses only sampling and counting, so it holds relative to every oracle.

*Proof.* Write $p(x,y)=D_n(x,y)$, $q(y)=\sum_xp(x,y)$, $F=n+\log(2N)+u$, and
$$\Lambda=2^{2n},\quad\tau=\frac{2^{-2n-u-2}}{r},\quad\eta=\frac1{10r},\quad\Delta=\frac{\tau\eta}{10\Lambda},\quad G=2\Lambda,\quad\varepsilon=\frac{\Delta}{4G}.$$

*Typical batches.* The batch is typical if every observed pair has $p(x_i,y_i)\ge\tau$. Cells of mass below $\tau$ have
total mass below $\Lambda\tau$, so a batch is atypical with probability at most $r\Lambda\tau=2^{-u-2}$. In a typical
batch also $q(y_i)\ge\tau$.

*A reproducible table.* For an offset $j\in\{0,\dots,G-1\}$ consider the grid $\{j\Delta/G+z\Delta:z\in\mathbb Z\}$. A
value $p$ *forbids* $j$ if it lies within $\varepsilon$ of a grid point. The forbidden window has width
$2\varepsilon=\Delta/(2G)$, less than the spacing $\Delta/G$ between offsets, so each of the $\Lambda$ cell values forbids
at most one offset; as $G>\Lambda$ some offset $j$ is allowed by all cells. Fix such $j$. Let $b(x,y)$ be $p(x,y)$ rounded
down to this grid and clipped at $0$; let $b_y=\sum_xb(x,y)$ and $Z=\sum b$. Each mass drops by at most $\Delta$, so
$1-\Lambda\Delta\le Z\le1$, and for typical observations
$$b(x_i,y_i)\ge p(x_i,y_i)-\Delta\ge(1-\eta)p(x_i,y_i),\qquad q(y_i)\ge b_{y_i}\ge q(y_i)-2^n\Delta\ge(1-\eta)q(y_i).$$
The decoder runs $D_n$ $M=\lceil100(n+1)/\varepsilon^2\rceil$ times on disjoint segments of its random bits and forms
empirical masses. By Hoeffding's inequality and a union bound, with probability at least
$1-2\Lambda e^{-2M\varepsilon^2}>2/3$ every empirical mass is within $\varepsilon$ of the true one; then, since each true
mass is more than $\varepsilon$ from every grid point, rounding the empirical masses gives exactly $b$. This is the
shared-rounding method of [HLN24, §2.1, Lemmas 4.7–4.8], which they credit to Goldberg–Sipser and
Trevisan–Vadhan–Zuckerman; here one shift serves the whole single-copy table.

*One code per batch.* Fix a typical batch. Model $Y^r$ by the product of $b_y/Z$ and $X^r$ given $Y^r$ by the product of
$b(x,y)/b_y$. The model masses of the target are at least $(1-\eta)^r\ge0.9$ times $Q(Y^r)=\prod q(y_i)$ and
$J(X^r,Y^r)/Q(Y^r)$, where $J=\prod p(x_i,y_i)$. Encode each with one arithmetic code: subdivide $[0,1)$ in lexicographic
order by the model probabilities of successive symbols; a target interval of length $w$ contains a dyadic rational with
denominator $2^{\lceil-\log w\rceil+1}$, whose numerator is sent. Decoding uses exact comparisons with half-open
intervals. All grid weights are integer multiples of $\Delta/G$, a quantity with $O(F)$ bits, so interval endpoints at
step $i$ have $O(iF)$ bits.

*Costs.* $\log M=12n+2u+4\log r+O(\log(2n))=O(F)$. Sampling ($M$ runs, each in $2^{O(n)}$ steps), rounding ($\Lambda$
cells) and decoding ($r2^n$ symbol comparisons on $O(rF)$-bit numbers) take time $t=2^{O_D(F)}$, so
$\lceil\log t\rceil=O_D(F)$. The program holds $j$ ($2n+1$ bits), self-delimiting $n,r,u$ and the code width
($O(\log(2N)+\log(2u))$ bits) and the numerator (at most $-\log Q(Y^r)+3$, respectively $-\log(J/Q)+3$, bits). Its
random bits come from the public tape (pKt, which has $2^k\ge t$ bits) or its private string (rKt). Hence, for typical
batches,
$$P(Y^r)\le-\log Q(Y^r)+O_D(F),\qquad P(X^r\mid Y^r)\le-\log\frac{J(X^r,Y^r)}{Q(Y^r)}+O_D(F).$$

*Joint lower bound.* Literal printing gives $P(X^r,Y^r)\le c_*N$ for a constant $c_*$. By Lemma 2.1(b,c) at most
$(c_*N+1)2^i$ strings have $P$-value $i\le c_*N$. Lemma 2.2 with $v=u+\lceil\log(4(c_*N+1)^2)\rceil$ gives
$P(X^r,Y^r)\ge-\log J-v$ except with probability $2^{-u-2}$.

Outside both exceptional events (total probability at most $2^{-u}$), the information terms cancel and
$g(X^r,Y^r)\le O_D(F)+v=O_D(F)$. The decoder's own failure probability is absorbed by the $2/3$ in the definitions of
$P$. $\square$

**Corollary 8.** Let $D$ be polynomial-time and suppose $\Pr[g(x,y)\ge C\log n]\ge n^{-a}$ at a length $n$. At
$r=\lceil n^{a+1}\rceil$, for every $c>0$ and $K\ge0$, the probability in (DP) is at most $e^{-n/8}+2^{-n}$ for all large
such $n$. More generally (DP) fails along any polynomial schedule with $r\Pr[g\ge C\log n]=\omega(n/\log n)$.

*Proof.* $H$ is a sum of independent indicators with mean at least $n$, so $\Pr[H<n/2]\le e^{-n/8}$. On $H\ge n/2$ the
target exceeds $(c/2)n\log n-O(\log n)$, which is eventually larger than the bound $A_D(3n+\log 2N)$ of Theorem 7 at
$u=n$. $\square$

So (DP) as formulated fails unconditionally for every witness of [HMO26, Theorem 4], for both measures. Theorem 7 leaves
open batches with $1\ll\mathbb E H\lesssim n/\log n$; the next two results address them.

### 9.2 Small batches: the conditional ceiling and two oracle worlds

**Proposition 9 (pKt).** Suppose no ioOWF exists. Let $D$ be a polynomial-time sampler and $r(n)$ a polynomial-time
computable polynomial schedule with $N(n)=nr(n)$ strictly increasing. For every $\theta>0$ there is $L$ such that for all
large $n$, $\Pr[g_{\mathrm{pKt}}(X^r,Y^r)>L\log N]\le N^{-\theta}$.

*Proof.* Let $E$ on $1^N$ output $(Y^r,X^r)$ from $D_n^{\otimes r}$ if $N=N(n)$, and $(0^N,0^N)$ otherwise. By
[HLO24, Theorem 36] (the almost-everywhere version, equivalent to the absence of ioOWFs) with $q(N)=N^\theta$ there is
$c$ with $\mathrm{pKt}(Y^r,X^r)\ge\mathrm{pKt}(Y^r)+\mathrm{pKt}(X^r\mid Y^r)-c\log N$ with probability $1-N^{-\theta}$ for
all $N$. Swapping the two $N$-bit halves of a pKt description costs $O(\log N)$ (a fixed interpreter buffers and copies,
encodes the original level $O(N)$ in $O(\log N)$ bits and masks tape reads beyond the original tape length), so
$\mathrm{pKt}(X^r,Y^r)\ge\mathrm{pKt}(Y^r,X^r)-O(\log N)$. $\square$

**Corollary 9.1.** If for some polynomial-time sampler, schedule as above, and constants $C,c,\delta,K$, (DP) holds with
$\mathbb E H\to\infty$ along infinitely many $n$, then ioOWFs exist. (Indeed $H\ge\mathbb EH/2$ with probability tending to
$1$ and $\log N=O(\log n)$, so the target $cH\log n-K\log N$ eventually exceeds $L\log N$.) Batching therefore offers no
route to ioOWFs that is easier than exhibiting a sampler with super-logarithmic same-sampler gaps.

**Relation to the proof of [HMO26, Theorem 4].** That proof is by contradiction: from average-case SoI it derives
$\mathrm{PSPACE}\subseteq\mathrm{BPP}$ [HMO26, Lemma 12 and Remark 1], and then a contradiction. It does not exhibit one
named sampler. Theorem 7 applies to whichever sampler witnesses the theorem. In any world where the final step's
hypothesis $\mathrm{PSPACE}\subseteq\mathrm{BPP}$ holds, $\mathrm{NP}\subseteq\mathrm{BPP}$, so no ioOWF exists and
Proposition 9 caps every sampler. (This observation has had in-house review only.)

**Proposition 10 (oracle worlds, pKt and rKt).**
(a) Relative to TQBF, for every polynomial-time oracle sampler and polynomial schedule with $\mathbb EH\to\infty$, the
probability in (DP) tends to $0$.
(b) Let $\pi=(\pi_n)$ be independent uniform permutations of $\{0,1\}^n$, accessed by forward bit queries. For almost
every $\pi$, the sampler $X$ uniform, $Y=\pi_n(X)$, with $r=\lfloor\sqrt n\rfloor$, satisfies: the one-copy gap exceeds
$C\log n$ with probability tending to $1$ for every $C$, and the batch gap exceeds $n/4-O(\log N)$ with probability
tending to $1$. So (DP) holds with every $c,K$ and $\delta$ near 1.
Hence the existence of a sampler with small-batch amplification is not settled by relativizing arguments.

*Proof.* (a) Relative to $O=$ TQBF, $\mathrm P^O=\mathrm{PSPACE}$. For a polynomial-time $O$-sampler using $\rho(n)$ coins,
the number of coin strings producing a given output prefix (or, for $X$, a given $Y$ and $X$-prefix) is computable in
polynomial space by enumeration with oracle calls answered in PSPACE, hence in $\mathrm P^O$. Arithmetic coding with these
exact bit-by-bit probabilities (denominators are powers of $2^{\rho(n)}$, so all numbers have polynomially many bits)
gives deterministic polynomial-time decoders, and $P^O(Y^r)\le-\log Q(Y^r)+O(\log N)$,
$P^O(X^r\mid Y^r)\le-\log(J/Q)+O(\log N)$, with $n,r$ and the code width encoded in $O(\log N)$ bits. The joint counting
of Theorem 7 with $v=4\log N+O(1)$ gives $g\le O(\log N)$ except with probability $N^{-2}$. Since $H\ge\mathbb EH/2$ with
probability tending to 1 and $\log N=O(\log n)$, the target in (DP) eventually exceeds $O(\log N)$.

(b) Fix a program and tape (for rKt also its private bits), so the computation is a deterministic algorithm with at most
$T$ queries to $\pi_n$; queries to other lengths are independent of $\pi_n$ and can be fixed. Given $y$, each query at a
new point reveals a uniform value among the unrevealed ones, so it hits $y$ with probability at most $1/(2^n-T)$; if no
query hits, the preimage is uniform among at least $2^n-T$ unqueried points. So the probability of outputting the preimage
of a uniform target is at most $(T+1)/(2^n-T)\le2(T+1)2^{-n}$ for $T\le2^{n-1}$. Let $\kappa=\lfloor n/4\rfloor$ and
$T=2^\kappa$ (a Levin cost $\le\kappa$ allows at most $2^\kappa$ steps). Outputting $X^r$ requires outputting $x_1$. A union
bound over the at most $(\kappa+1)2^\kappa$ program/time pairs of cost $\le\kappa$ and Markov's inequality at level $2/3$
over tapes or private bits give $\Pr_{\pi,\text{batch}}[P(X^r\mid Y^r)\le\kappa]=O(n2^{-n/2})$, and the same for one copy.
The marginal $Y^r$ is uniform on $\{0,1\}^N$ for every $\pi$, so by Lemmas 2.1 and 2.2, $P(Y^r)\ge N-6\log N$ except with
probability $O(N^{-4})$. The joint pair is printed from the literal $X^r$ with $rn$ queries, so
$P(X^r,Y^r)\le N+O(\log N)$. Hence the batch gap is at least $n/4-O(\log N)$ and the one-copy gap at least
$n/4-O(\log n)$, outside events whose expected probabilities (over $\pi$) have summable square roots; by Markov's
inequality and Borel–Cantelli, for almost every $\pi$ the exceptional probabilities tend to $0$. Since
$H\le r=\lfloor\sqrt n\rfloor$, the target $cH\log n-K\log N$ is $o(n)$. $\square$

**Remark 9.1 (fixed polynomial time).** Theorem 7 with $P$ replaced by $\mathrm{pK}^t$ at a common clock $t$ is true when
$t\ge2^{c_D(n+u+\log 2r)}$ (the decoders then fit, and counting at a fixed clock still applies), but it is false relative
to a random permutation oracle at polynomial clocks. Take $r=n$, $N=n^2$, $t=N^d$ with $d$ large enough for joint
printing. Targets are distinct except with probability $r^2/2^n$. For a fixed program and tape, append the $r$ guessed
inputs to the queries and pad to $t+r$ distinct points; the revealed values form a uniform sequence without replacement,
independent of the targets, so all $r$ targets appear with probability at most $((t+r)/(2^n-r))^r$. A union bound over
fewer than $2^{\kappa+1}$ programs with $\kappa=\lfloor N/2\rfloor$ and Markov over tapes bound the probability of
$\mathrm{pK}^t(X^r\mid Y^r)\le\kappa$ by $r^22^{-n}+3\cdot2^\kappa(2(t+r)2^{-n})^r$, which is summable. With the uniform
marginal and literal joint printing, the gap is at least $N/2-O(\log N)$ with probability tending to 1 for almost every
$\pi$, exceeding $O(n)$. As Theorem 7 relativizes, the fixed-clock analogue of Theorem 7 has no relativizing proof.

**Remark 9.2 (fixed clock, witness exponent free).** In the same-clock $\mathrm{pK}^{t}$ model, if for some large $d$ the
class of witnesses with $\Pr[G_{n^d}\ge C\log n]\ge n^{-a}$ is nonempty, then some member fails (DP) at $t=N^d$, provided the
witness exponent $a$ may be chosen large. The proof splits on ioOWF existence, using [HILNO23, Theorem 1 Item 2 and
Theorem 7] in one case and a decoder-threshold sampler in the other. We omit it here; it does not cover a prescribed $a$,
which remains open.

**Remark 9.3 (relation to [HLN24]).** Theorem 7 is a near-corollary of [HLN24, Theorem 4.6]. That theorem bounds
$\mathrm{rK}^{p(n)}$ of a suffix by its conditional self-information plus $O(\log n\ell(n)q(n))$ for distributions that
are *next-bits-predictable* (their Definition 4.1) by a randomized algorithm running in time polynomial in the family
index $n$, with an additional charge for "light" next bits. Reindex the batch family by an integer index
$\mathcal B\ge 2/\tau$ with $\log\mathcal B=O(F)$ encoding $(n,r,u)$, and output a prefix-free tag of $\mathcal B$ followed by
$Y^r$ (respectively $Y^rX^r$) restricted to typical batches. Then every actual next-bit probability exceeds
$1/\mathcal B$, so there are no light bits at $q(\mathcal B)=\mathcal B+1$, and empirical frequencies give a predictor
running in time polynomial in $\mathcal B$ (that is, $2^{O(F)}$). Applying the theorem to the two laws and converting
$\mathrm{rK}^{p(\mathcal B)}$ to $\mathrm{rKt}$ (and $\mathrm{rKt}$ to $\mathrm{pKt}$) costs $O(\log\mathcal B)=O(F)$, which
recovers both upper bounds in Theorem 7. This is a sketch; the self-contained proof above does not depend on it. We
attribute the method to [HLN24], not the batch statement.

## 10. Related work

**Average-case SoI and OWFs.** [HILNO23, Theorem 1] characterizes the absence of ioOWFs by almost-everywhere same-clock
average-case SoI for $\mathrm{pK}^t$ (Item 2), and by average-case conditional coding (Item 3); Appendix A of that paper
treats the io/ae variants. Theorem 1 is a quantifier refinement of it, and Theorems 4 and 5 make it quantitative in each
oracle world. [HLO24, Theorem 36] gives the Levin-type ($\mathrm{pKt}$) characterization; [HLN24, Theorem 1.2] gives a
private-coin ($\mathrm{rK}$) conditional-coding characterization. Liu and Pass [LP20] characterized OWFs by the mild
average-case hardness of time-bounded Kolmogorov complexity [verify: theorem numbers not checked]. The unconditional
efficient coding theorem for $\mathrm{pK}^t$ is due to Lu, Oliveira and Zimand [LOZ22] (used via [HILNO23, Theorem 7]);
mode 1 of Lemma 6.1 re-derives it for one sampler. Estimating probabilities of a samplable distribution by inverting a
hashed copy of its sampler goes back to Impagliazzo and Levin [IL90] ([HILNO23, Theorem 15]). Levin's universal one-way
function, and Trevisan's analysis of its program-enumeration cost [Tre10], are the closest precedents for the universal
function $F$ and for the onset caveat of Theorem 4. We found no exponent-level statement like Theorems 4 and 5 in
[HILNO23], [HLO24], [HLN24], [HMO26], [GHL+25] or [GHLLO26b]; the search was not exhaustive (we did not check the
fine-grained cryptography literature, e.g. Merkle-puzzle-type or fine-grained one-way function constructions, for an
analogue of Theorem 5).

**Unconditional SoI failure.** [HMO26, Theorem 4] proves that for $\mathrm{rKt}$ and $\mathrm{pKt}$, for every $C$, some
samplable $D$ (depending on $C$) violates SoI by $C\log n$ with inverse-polynomial probability infinitely often;
[HMO26, Corollary 3] gives worst-case failure with polylogarithmic error for $\mathrm{pKt}$. Section 9 shows that
independent repetition cannot turn these into larger gaps for the Levin measures, and Theorem 1 shows what a fixed-clock
analogue would have to achieve.

**Oracle worlds for SoI.** Relativized failures of SoI were known for polynomial-time (distinguishing) complexity [LR05,
Lee06] (as summarised in [GHLLO26b, §1]; not checked at source [verify]). The nearest relatives of Theorem 2 are two
oracle theorems by Goldberg, Hu, Lu, Lyu and Oliveira, both preprints:

- [GHL+25, Theorem 5.12] (ECCC TR25-215, revision 1, 9 Feb 2026): there are an oracle $O$ with
  $\mathrm{PH}^O\subseteq\mathrm P^O$ and $\varepsilon>0$ such that **for all large $n$ there exist $x,y\in\{0,1\}^n$ such
  that for every** $\mu\in\{\mathrm{rKt},\mathrm{pKt},\mathrm{nKt},\mathrm{rnKt},\mathrm{pnKt}\}$,
  $\mu^O(x,y)<\mu^O(x)+\mu^O(y\mid x)-\varepsilon n$.
- [GHLLO26b, Theorem 3 = Theorem 66] (author version of 13 Oct 2026): the same conclusion with the measure quantified
  **before** the strings: for every $\mu$ in the same list, for all large $n$ there exist $x,y$.

Both give linear SoI failure in a world without OWFs, as Theorem 2 does, and their guarantee holds at all large lengths.
The differences: their measures are worst-case Levin-type measures ($\mu$ charges $\log t$), their strings are shown to
exist rather than sampled, and their oracle collapses PH to P. Theorem 2 concerns the same-clock measure $\mathrm{pK}^{n^d}$
at each fixed $d$, on average over a polynomial-time sampler, with a PSPACE-complete oracle and an explicit sampler-time
exponent for any chosen $k$. That tunable ratio, with Theorem 4, is what makes Theorem 2 a tight barrier for the threshold
in Theorem 1. Neither paper states a fixed-clock characterization like Theorem 1, an exponent law, or an algebrizing
version (checked at source for the two theorems cited).

**Bounded relativization and algebrization.** Hirahara, Lu and Ren [HLR23] define $\mathcal C$-relativizing statements
and observe that many non-relativizing results, such as $\mathrm{IP}=\mathrm{PSPACE}$, are PSPACE-relativizing (ECCC
abstract). [HLO24, Theorem 4] describes its own PSPACE oracle as "an even stronger PSPACE-relativization barrier in the
sense of [HLR23]". Theorems 2 and 3 are barriers of the same kind. Aaronson and Wigderson [AW09] introduced algebrization
(Definitions 2.2, 2.3, 6.1) and the communication transfer principle (Theorem 4.11 for finite fields, Theorem 6.3 for the
integers) that Lemma 8.3 adapts to a general slice and to mixed field and integer queries. The Hellinger cut-and-paste
argument for protocols is in Bar-Yossef, Jayram, Kumar and Sivakumar [BJKS04] [verify: lemma numbers]; a related
Bernoulli intersection estimate appears in Bauer, Farshim and Mazaheri [BFM18] [verify]. Chiesa, Forbes and Spooner
discuss random low-degree extensions for hiding assignments [CFS17] [verify]; our canonical construction does not use
random extensions.

**Time slack in P = NP $\Rightarrow$ SoI.** Longpré and Watanabe's theorem has time slack between the two sides [HILNO23,
p. 6 contrasts it with the same-clock form]. Theorem 2 shows that "$\mathrm P=\mathrm{PSPACE}$ implies same-clock
average-case SoI at a fixed clock $n^d$" fails relative to $B_k$, so such slack (or a sampler-dependent clock) is necessary
for PSPACE-relativizing arguments, at every fixed $d\ge16$; by Theorem 6 also for algebrizing ones.

**Coding with shared rounding.** The reproducible-rounding step of Theorem 7 is from [HLN24, §2.1 and Lemmas 4.7–4.8],
who credit Goldberg–Sipser and Trevisan–Vadhan–Zuckerman.

## 11. Open problems and what would move past the barriers

1. **The per-clock profile.** Let $R_O(d)$ be the supremum of ratios at clock $n^d$. The sampler $D_F$ gives
   $R_O(d)\ge d/(e_0+6)$ for $d_0\le d<(\lambda_O-42)/6$, and always $R_O(d)\le\min(d/2,C\lambda_O)$. Is
   $\limsup_dR_O(d)\asymp\lambda_O$ in every world? It is in the worlds $B_k$.
2. **The value of $R_\emptyset$.** By Theorems 4 and 5 this is a question about the fine-grained average-case inversion
   exponent of one explicit function. Bounding it from below beyond an absolute constant would give a superlinear
   average-case lower bound for an NP search problem; bounding it from above (a finite value) is equivalent to the
   absence of ioOWFs. Both need non-relativizing and non-algebrizing methods.
3. **A symmetric world for standard machines.** Theorem 3 and Theorem 6(b) need a privileged rank mode. Is there an oracle
   relative to which same-clock SoI holds for a single-mode universal machine with constant slowdown, under either tape
   convention? Without the truncation of Section 5.3, a rank service must answer questions about programs that query it,
   which invites a Berry-type self-reference.
4. **The unrelativized fixed-clock question $\mathsf T_d$.** By Theorems 2, 3 and 6 a resolution needs techniques that
   neither PSPACE-relativize nor algebrize (for $U^\star$, in either direction).
5. **Small batches.** By Proposition 10 and Corollary 9.1, small-batch amplification for a single sampler is not settled by
   relativizing arguments and would imply ioOWFs. Its unrelativized status is open, as is the fixed-clock version with a
   prescribed witness exponent.

What would move toward OWFs: a construction whose sampler and tail exponents grow sublinearly in the clock exponent while
the same-clock gap stays above the clock coefficient (Theorem 1, item 3), or equivalently (Theorem 5) fine-grained one-way
functions with unbounded hardness-to-evaluation ratio. By Theorems 2 and 6 its proof must use a property that fails for
some PSPACE oracle, even with algebraic access.

## 12. Status of each result

| result | status |
|---|---|
| Theorem 1 | proof complete in this text; in-house automated reviews (adversarial referee and two fresh reviews) of the underlying argument passed; holds relative to every oracle via Theorem 4 |
| Theorem 2, Corollary 2.1 | proof complete; in-house reviews passed; holds for every universal machine with quasi-linear overhead and either tape convention |
| Theorem 3 | proof complete; in-house reviews passed; specific to the machine $U^\star$ with a privileged rank mode and a persistent query tape |
| Theorem 4 | proof complete; in-house adversarial referee (verdict sound, minor repairs, all applied here) and fresh review passed; exponents only, no finite-length reading |
| Theorem 5 | proof complete; in-house reviews (one adversarial cross-model review and a fresh review) passed; it has not had the same adversarial referee as Theorem 4 |
| Theorem 6 | proof complete; in-house adversarial and fresh reviews passed for the canonical construction; part (b) specific to $U^\star$; the near-maximal-gap strengthening is under review and not included |
| Theorem 7, Corollary 8 | proof complete; in-house reviews passed |
| Proposition 9, Corollary 9.1 | short derivation from [HLO24, Theorem 36]; in-house reviewed |
| Proposition 10, Remark 9.1 | proofs given; in-house reviewed; constants in the permutation bounds corrected in version 1 to $(T+1)/(2^n-T)$ and $((t+r)/(2^n-r))^r$ |
| Remark 9.2 | stated without proof; in-house reviewed in a longer form |
| Remark 9.3 | sketch |
| Relation to HMO26's proof | observation, in-house review only |
| Rough constants in Section 6.5 | in-house estimate, unreviewed |

All reviews were automated and in-house. There has been no external peer review and no formal verification. Priority is
unconfirmed; our literature search covered the papers cited in Section 10 and was not exhaustive.

## References

- **[AW09]** S. Aaronson, A. Wigderson. Algebrization: a new barrier in complexity theory. ACM Trans. Comput. Theory
  1(1), 2009 [verify: article number]. Author version: Definitions 2.1–2.3 (pp. 8–9), Theorem 4.11, Definition 6.1 and
  Theorem 6.3 (pp. 28–29).
- **[BFM18]** B. Bauer, P. Farshim, S. Mazaheri. Combiners for backdoored random oracles. CRYPTO 2018. [verify]
- **[BJKS04]** Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar. An information statistics approach to data stream and
  communication complexity. J. Comput. Syst. Sci. 68(4), 2004. [verify]
- **[CFS17]** A. Chiesa, M. A. Forbes, N. Spooner. A zero knowledge sumcheck and its applications. arXiv:1704.02086.
  [verify]
- **[GHL+25]** H. Goldberg, J. Hu, Z. Lu, J. Lyu, I. C. Oliveira. Synergies between complexity theory and nondeterministic
  Kolmogorov complexity. ECCC TR25-215, revision 1, 9 February 2026. Theorem 5.12 and Lemmas 5.13–5.17. Preprint.
- **[GHLLO26b]** H. Goldberg, J. Hu, Z. Lu, J. Lyu, I. C. Oliveira. Asymmetry and complexity of nondeterministic
  computations. Author version, 13 October 2026. Theorem 3 (restated as Theorem 66). Preprint.
- **[GKLO22]** H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira. Probabilistic Kolmogorov complexity with applications to
  average-case complexity. CCC 2022, 16:1–16:60.
- **[Gol08]** O. Goldreich. Computational Complexity: A Conceptual Perspective. Cambridge University Press, 2008.
  Theorem 7.5. [verify]
- **[HILNO23]** S. Hirahara, R. Ilango, Z. Lu, M. Nanashima, I. C. Oliveira. A duality between one-way functions and
  average-case symmetry of information. STOC 2023, 1039–1050. Author version of 22 March 2023: Theorem 1 (pp. 5–6), Eq. (6)
  and Theorem 7 (pp. 17–18), Lemma 14 and Theorem 15 (p. 20), Proposition 22, Lemma 23 (pp. 26–27).
- **[HLN24]** S. Hirahara, Z. Lu, M. Nanashima. Optimal coding for randomized Kolmogorov complexity and its applications.
  FOCS 2024, 369–378. arXiv:2409.12744v1: §2.1, Definitions 4.1–4.3, Theorem 4.6, Lemmas 4.7–4.8, Theorem 1.2.
- **[HLO24]** S. Hirahara, Z. Lu, I. C. Oliveira. One-way functions and pKt complexity. TCC 2024, 253–286. Author version:
  Definitions 10, 12, 24; Theorems 4, 16, 17, 36; Lemma 39.
- **[HLR23]** S. Hirahara, Z. Lu, H. Ren. Bounded relativization. CCC 2023, 6:1–6:45; ECCC TR23-070.
- **[HMO26]** J. Hu, Y. Manor, I. C. Oliveira. Failure of symmetry of information for randomized computations. STOC 2026,
  1592–1603. https://doi.org/10.1145/3798129.3800867. Theorem numbering from the author version of 16 February 2026:
  Theorem 4 and footnote 4 (p. 5), §2.2, §6, Lemma 12, Remark 1.
- **[IL90]** R. Impagliazzo, L. A. Levin. No better ways to generate hard NP instances than picking uniformly at random.
  STOC 1990, 812–821.
- **[Lee06]** T. Lee. Kolmogorov complexity and formula lower bounds. PhD thesis, University of Amsterdam, 2006. [verify]
- **[LM93]** L. Longpré, S. Mocas. Symmetry of information and one-way functions. Inf. Process. Lett. 46(2):95–100, 1993.
  [verify: content]
- **[LOZ22]** Z. Lu, I. C. Oliveira, M. Zimand. Optimal coding theorems in time-bounded Kolmogorov complexity. ICALP 2022,
  92:1–92:14.
- **[LP20]** Y. Liu, R. Pass. On one-way functions and Kolmogorov complexity. FOCS 2020, 1243–1254.
- **[LR05]** T. Lee, A. Romashchenko. Resource bounded symmetry of information revisited. Theor. Comput. Sci.
  345(2–3):386–405, 2005. [verify: content]
- **[LW95]** L. Longpré, O. Watanabe. On symmetry of information and polynomial time invertibility. Inf. Comput.
  121(1):14–22, 1995. [verify: content]
- **[Oli19]** I. C. Oliveira. Randomness and intractability in Kolmogorov complexity. ICALP 2019, 32:1–32:14.
- **[Tre10]** L. Trevisan. The program-enumeration bottleneck in average-case complexity theory. ECCC TR10-034, 2010
  (abstract checked).
- **[Yao82]** A. C. Yao. Theory and applications of trapdoor functions. FOCS 1982.
