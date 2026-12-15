# Same-clock symmetry of information and one-way functions: a sublinear-exponent characterization and a PSPACE-relativization barrier


Draft of 15 December 2026.

**Status.** Draft; in-house automated review only, no external peer review. Not machine-checked.
The underlying proofs passed in-house automated reviews (an adversarial referee report and independent
fresh reviews); this write-up was produced afterwards and has not had a separate review. A read by an
outside expert is needed before any result here is claimed. Section 9 gives the status of each result.
Nothing here proves that one-way functions exist, or that they do not.

Citations marked [verify] were not confirmed at source.

## Abstract

Hirahara, Ilango, Lu, Nanashima and Oliveira (STOC 2023) proved that infinitely-often one-way functions
(ioOWFs) do not exist if and only if, for every polynomial-time samplable distribution $D$ and every
polynomial $q$, there is a polynomial $p$ such that symmetry of information (SoI) for probabilistic
time-bounded Kolmogorov complexity $\mathrm{pK}^t$ holds with error $\log t$ at every computable clock
$t \ge p$, on all but a $1/q$ fraction of pairs, at all large lengths. The same clock $t$ appears in all
three terms. Because $p$ depends on $D$, the theorem says nothing about a *fixed* clock $t = n^d$:
a sampler whose running time grows with $d$ may violate SoI at clock $n^d$ without contradicting it.

We determine how much growth is allowed. Write $G_t(x,y)=\mathrm{pK}^t(x\mid y)+\mathrm{pK}^t(y)-\mathrm{pK}^t(x,y)$.

1. **Characterization (Theorem 1).** ioOWFs exist if and only if there are unboundedly many integers $d$
   with samplers $D^{(d)}$ running in time $O_d(n^{e_d})$ such that
   $\Pr[G_{n^d} > \alpha_d \log n] \ge n^{-a_d}$ for infinitely many $n$, where
   $(1+e_d+a_d)/\min(d,\alpha_d) \to 0$. The samplers need not be uniformly generated. Equivalently, one
   polynomial-time sampler violates same-clock SoI by $C\log n$ with probability $1-1/n$ infinitely often,
   for every large $d$ and every $C$.
2. **Barrier (Theorem 2).** The vanishing ratio cannot be replaced by any positive constant by an
   argument that holds relative to every PSPACE oracle. For every $\rho>0$ there is a PSPACE-complete
   language $B$ (so $\mathrm P^B=\mathrm{NP}^B$ and there is no ioOWF relative to $B$) relative to which,
   for every large $d$, a sampler of time $n^{\rho d}$ has $G^B_{n^d}\ge n/3$ with probability
   $1-2^{-\Omega(n)}$ infinitely often. This holds for every universal machine with quasi-linear
   simulation overhead.
3. **Opposite world (Theorem 3).** For one universal oracle machine with a privileged "rank" mode, there
   is a PSPACE-complete $A$ relative to which $G^A_{n^d}\le \log t$ for **all** pairs at all large
   lengths, for every $d\ge 16$. So the fixed-clock question is not settled by PSPACE-relativizing
   arguments for that machine.
4. **Direct products (Section 6).** Batching does not amplify SoI gaps for Levin-type measures: for every
   sampler running in time $2^{O(n)}$ and $P\in\{\mathrm{pKt},\mathrm{rKt}\}$, the gap of $r$ independent
   copies is $O(n+\log(nr)+u)$ except with probability $2^{-u}$. This is a near-corollary of
   Hirahara–Lu–Nanashima (FOCS 2024), Theorem 4.6; we give a self-contained proof.

All statements are, as far as we found, new; all techniques are standard (Section 1.3).

## 1. Introduction

### 1.1 Background

Symmetry of information says that for Kolmogorov complexity $K$, $K(x,y)=K(y)+K(x\mid y)\pm O(\log n)$
for all $n$-bit $x,y$. Longpré and Mocas (IPL 1993) and Longpré and Watanabe (Inf. Comput. 1995)
showed that time-bounded SoI rules out one-way functions, and Longpré and Watanabe showed that
time-bounded SoI holds if $\mathrm P=\mathrm{NP}$ (as summarised in [HILNO23, p. 4]; the original papers
were not checked here [verify]). Hirahara, Ilango, Lu, Nanashima and Oliveira [HILNO23] proved an
exact average-case converse for $\mathrm{pK}^t$. Their Theorem 1, Item 2, reads (author version, p. 5):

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
that for $\kappa\in\{\mathrm{rKt},\mathrm{pKt}\}$ and every constant $C\ge1$ there is a
polynomial-time samplable $D$ and a constant $k$ with
$\Pr[\kappa(x\mid y)\ge\kappa(x,y)-\kappa(y)+C\log n]\ge n^{-k}$ for infinitely many $n$; their
footnote 4 stresses that $D$ (and its running time) depends on $C$. Through [HLO24, Theorem 36], an
error $\omega(\log n)$ with a single sampler would give OWFs.

Two natural ways to remove the dependence of the sampler on the error coefficient are (a) to fix the
clock, so that the sampler must beat one fixed polynomial time bound, and (b) to amplify a
$C\log n$ gap by taking independent copies. This paper settles what each can give.

### 1.2 Results

Throughout, $G_t$ is the same-clock gap defined in the abstract and Section 2.

**Theorem 1 (characterization; Section 3).** The following are equivalent.

1. Infinitely-often one-way functions exist.
2. There are a polynomial-time sampler $D$ and an integer $d_0$ such that for every integer $d\ge d_0$
   and every real $C\ge 1$, $\Pr_{(x,y)\sim D_n}[G_{n^d}(x,y)>C\log n]\ge 1-1/n$ for infinitely many $n$.
3. There are an infinite set $\mathcal D\subseteq\mathbb N$ and, for each $d\in\mathcal D$, reals
   $e_d,a_d\ge0$, $\alpha_d>0$ and a sampler $D^{(d)}$ running in time $O_d(n^{e_d})$, such that
   $$\frac{1+e_d+a_d}{\min(d,\alpha_d)}\longrightarrow 0\qquad(d\to\infty,\ d\in\mathcal D),$$
   and for each $d\in\mathcal D$, $\Pr_{D^{(d)}_n}[G_{n^d}>\alpha_d\log n]\ge n^{-a_d}$ for infinitely many $n$.

In item 3 nothing about the family $(D^{(d)})$ needs to be computable from $d$. In item 2 the infinite
set of lengths may depend on $d$ and $C$.

**Theorem 2 (linear-ratio worlds; Section 4).** For every integer $k\ge 2$ there is a language
$B_k\in\mathrm{PSPACE}$ that is PSPACE-complete and has the following property, for every universal
oracle machine with quasi-linear simulation overhead and either oracle-tape convention (Section 2.4).
For every integer $d\ge 16$ there is a $B_k$-oracle sampler $D^{(d)}$ running in time
$O_d(n^{\max(2,\lceil d/k\rceil)+2})$ such that for infinitely many $n$
$$\Pr_{(X,Y)\sim D^{(d)}_n}\bigl[G^{B_k}_{n^d}(X,Y)\ge n/3\bigr]\ge 1-2^{-n/9}.$$
Since $\mathrm P^{B_k}=\mathrm{NP}^{B_k}=\mathrm{PSPACE}$, no ioOWF exists relative to $B_k$.

**Corollary 2.1 (barrier).** For every $\rho>0$, the statement "item 3 of Theorem 1 with
$(1+e_d+a_d)/\min(d,\alpha_d)\le\rho$ for all $d\in\mathcal D$ implies ioOWFs" fails relative to a
PSPACE oracle. In the terminology of Hirahara, Lu and Ren [HLR23], it is not PSPACE-relativizing.

So the criterion of Theorem 1 is tight for PSPACE-relativizing arguments: the ratio must tend to zero,
and no positive constant suffices.

**Theorem 3 (a symmetric world; Section 5).** There is an efficient universal oracle machine $U^\star$
with a privileged rank mode (Section 5.1), using a persistent oracle query tape, and a PSPACE-complete
language $A$ such that, for every integer $d\ge16$, relative to $A$ and $U^\star$,
$G^A_{n^d}(x,y)\le 6\log n+O_d(\log\log n)\le\log n^d$ for all $x,y\in\{0,1\}^n$ and all sufficiently
large $n$. Theorem 2 also holds for $U^\star$.

For a fixed $d\ge16$ let $\mathsf{T}_d$ be the statement: for every $C\ge1$ some polynomial-time sampler
has $\Pr[G_{n^d}\ge C\log n]\ge n^{-a}$ for some $a$ and infinitely many $n$. Relative to $B_2$,
$\mathsf T_d$ holds with one sampler independent of $C$; relative to $A$ (with $U^\star$) it fails
already at $C=7$; neither world has ioOWFs. By Theorem 1, ioOWFs imply $\mathsf T_d$ for every large
$d$. So for $U^\star$, neither $\mathsf T_d$ nor its negation follows from "no ioOWF", or even from
$\mathrm P=\mathrm{PSPACE}$, by a PSPACE-relativizing argument. For every efficient universal machine,
"$\mathsf T_d$ implies ioOWF" is not PSPACE-relativizing (Theorem 2).

**Direct products (Section 6).** Theorem 6 bounds the SoI gap of a batch of $r$ independent samples,
for $\mathrm{pKt}$ and $\mathrm{rKt}$ and every sampler, by $O(n+\log(nr)+u)$ except with probability
$2^{-u}$. So the natural direct-product amplification ("a batch with $H$ threshold violations has gap
$\Omega(H\log n)$") fails for every witness of [HMO26, Theorem 4] at batch size $r=n^{a+1}$.
Proposition 8 shows that if no ioOWF exists, every sampler has a logarithmic $\mathrm{pKt}$ batch
ceiling at every polynomial batch size; hence small-batch amplification for any single sampler would
already give ioOWFs. Proposition 9 shows that small-batch amplification holds relative to a random
permutation and fails relative to TQBF.

### 1.3 What is new and what is not

- **Theorem 1.** New result, known technique. The direction 3 $\Rightarrow$ 1 is a quantifier
  refinement of [HILNO23, Theorem 1]; the method is theirs (the cancellation of [HILNO23, Lemma 23,
  Eqs. (19)–(21)]) together with a universal clocked sampler in the style of Levin and
  Impagliazzo–Levin, and padding. The direction 1 $\Rightarrow$ 2 follows the inversion argument of
  [HILNO23, Prop. 22] and the fibre-size coding of [HLO24, Lemma 39]. What is new is the statement:
  which growth of sampler and tail exponents, relative to the clock exponent, is equivalent to ioOWF.
- **Theorems 2 and 3.** New results, known technique. Theorem 2 uses $(t+1)$-wise independent
  polynomial tables, a planted-input coupling and a lexicographically least choice per stage; Theorem
  3 uses the fibre-ranking idea of Longpré–Mocas and Longpré–Watanabe in a self-referential oracle
  defined by increasing query length. We did not find either oracle statement in [HILNO23], [HLO24],
  [HMO26], [GHL+25] or [GHLLO26b]. Section 7 compares them with the nearest relatives, the oracles
  of [GHL+25, Theorem 5.12] and [GHLLO26b, Theorem 3].
- **Theorem 6.** New result, known technique; it is a near-corollary of [HLN24, Theorem 4.6 and
  Lemmas 4.7–4.8] run with an exponential-time empirical predictor (Remark 6.3). The batch statement
  itself is not in [HLN24], [HLO24], [HMO26] or [HILNO23].
- **Proposition 8** is a direct application of [HLO24, Theorem 36]. **Proposition 9** uses standard
  oracle arguments.

**Reach.** Theorem 1 is a precision result: it does not make ioOWFs easier or harder to prove; it
states exactly which fixed-clock evidence would be equivalent to them. Theorems 2 and 3 and
Proposition 9 are barriers. Section 8 says what would move past them.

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
The same $t$ is used in all three terms; in particular the $2n$-bit pair is charged $t$, not $(2n)^d$
when $t=n^d$. This matches [HILNO23, Theorem 1, Item 2].

**$\mathrm{pKt}$** [HLO24, Def. 24; HMO26, §2.2]. $\mathrm{pKt}(x\mid y)$ is the least $k$ such that,
with probability at least $2/3$ over $w\sim\{0,1\}^{2^k}$, some program $p$ and time $t$ with
$|p|+\lceil\log t\rceil\le k$ make $U(p,w,y)$ output $x$ within $t$ steps. (The prose of [HLO24,
Def. 24] reads "$|p|+t\le k$", which conflicts with its displayed formula and with [HMO26, §2.2]; we
use $|p|+\lceil\log t\rceil$.)

**$\mathrm{rKt}$** [Oli19; HMO26, §2.2]. $\mathrm{rKt}(x\mid y)=\min\{|p|+\lceil\log t\rceil:\Pr_{w\sim\{0,1\}^t}[U(p,w,y)\text{ outputs }x\text{ within }t\text{ steps}]\ge2/3\}$.
Here the random bits are private to one program.

For $P\in\{\mathrm{pKt},\mathrm{rKt}\}$ write $g_P(x,y)=P(x\mid y)+P(y)-P(x,y)$.

### 2.2 Samplers and one-way functions

A **sampler** is a randomized algorithm $D$ that on input $1^n$ outputs a pair in
$\{0,1\}^n\times\{0,1\}^n$; $D_n$ is the output law. It runs in time $T(n)$ if it halts within $T(n)$
steps on every coin sequence. It is polynomial-time if $T$ is a polynomial. Write $D_n(x\mid y)$ and
$D^Y_n$ for the conditional and the marginal on the second field.

A polynomial-time computable family $f=\{f_m:\{0,1\}^m\to\{0,1\}^{\ell(m)}\}$, $\ell$ a polynomial, is
an **infinitely-often one-way function** if for every probabilistic polynomial-time $I$ and every
constant $c$ there are infinitely many $m$ with
$\Pr_{x\sim\{0,1\}^m,I}[f_m(I(1^m,f_m(x)))=f_m(x)]\le m^{-c}$ [HILNO23, §2; HLO24, Def. 10]. The
infinite set may depend on $I$ and $c$.

"Infinitely often" (io) means for infinitely many lengths; "almost everywhere" means for all
sufficiently large lengths. The hypotheses of Theorem 1 are io; the characterizations of
[HILNO23] and [HLO24] used in the proofs are almost-everywhere consequences of "no ioOWF".

### 2.3 Counting

**Lemma 2.1.** Fix any oracle, $t$, condition $y$ and $i$.
(a) At most $\tfrac32\cdot2^i$ strings $z$ have $\mathrm{pK}^t(z\mid y)=i$, and fewer than
$3\cdot2^i$ have $\mathrm{pK}^t(z\mid y)\le i$.
(b) Fewer than $3\cdot2^i$ strings have $\mathrm{pKt}(z\mid y)=i$.
(c) At most $(i+1)2^i$ strings have $\mathrm{rKt}(z\mid y)=i$.

*Proof.* (a) For a fixed tape $w$, the $2^i$ programs of length exactly $i$ output at most $2^i$ strings.
A string of complexity $i$ is output on at least $2/3$ of tapes, so double counting gives at most
$\tfrac32 2^i$ such strings; summing over $j\le i$ gives fewer than $3\cdot2^i$. (b) For a fixed tape,
programs of length at most $i$ output fewer than $2^{i+1}$ strings (the output of a halting program
does not depend on $t$); average as in (a). (c) For fixed $p$ and $t$ at most one string has probability
$\ge2/3$; the pairs with $|p|=j$, $\lceil\log t\rceil\le i-j$ number $2^j\cdot2^{i-j}$, and $j$ ranges
over $0,\dots,i$. $\square$

**Lemma 2.2 (counting tail).** Let $\mu$ be a distribution and $P$ a measure with at most
$\beta\,2^i$ strings of $P$-value $i$ for each $i\le\Lambda$, and $P(z)\le\Lambda$ on the support of
$\mu$. Then $\Pr_{z\sim\mu}[P(z)<-\log\mu(z)-v]\le\beta(\Lambda+1)2^{-v}$.

*Proof.* A string with $P(z)=i$ in the event has $\mu(z)<2^{-i-v}$; sum over at most $\beta2^i$ such
strings for each $i\le\Lambda$. $\square$

### 2.4 Oracles

Relative to an oracle $O$, $U$ and samplers have a bit oracle with a query tape written one cell per
step. Two conventions occur: a *clearing* tape is erased after each query; a *persistent* tape keeps
its contents and head position after a query. In both, a query of length $L$ cannot be formed within
fewer than $L$ steps from a blank tape, so a computation of $t$ steps never asks a query longer than
$t$. This is the only fact the lower bounds in Sections 4 and 6 use.

A statement is **PSPACE-relativizing** [HLR23] if it holds relative to every oracle in PSPACE. All
oracles of Sections 4 and 5 are in PSPACE and contain TQBF under a tag, so they are PSPACE-complete
and $\mathrm P^O=\mathrm{NP}^O=\mathrm{PSPACE}$. Then no ioOWF exists relative to $O$: a deterministic
polynomial-time $O$-machine finds a preimage bit by bit using an $\mathrm{NP}^O=\mathrm P^O$ predicate,
at every length.

## 3. Proof of Theorem 1

### 3.1 Item 1 implies item 2

Let $f$ be an ioOWF with $\ell(m)\le m^{c_\ell}$. Fix an integer $b\ge c_\ell+1$, so that
$m+\ell(m)\le m^b$ for $m\ge2$. Define $D$: on $1^n$, if $n=m^b$ for an integer $m\ge2$, draw
$x\sim\{0,1\}^m$ and output $X=x0^{n-m}$, $Y=f_m(x)0^{n-\ell(m)}$; otherwise output $(0^n,0^n)$.
$D$ runs in polynomial time, independent of $d$ and $C$.

Below $n=m^b$, $t=n^d$. There are $d_0$ and $c$ such that for $d\ge d_0$ and large $n$:
(i) a program consisting of a self-delimiting code of $m$ and the literal $x$ computes $f_m(x)$,
pads, and prints $(X,Y)$ within $t$ steps, so $\mathrm{pK}^t(X,Y)\le m+c\log n$; (ii) every $n$-bit
string is printed literally within $t$ steps, so $\mathrm{pK}^t(z)\le 2n$ for all $z\in\{0,1\}^n$.

**Marginal bound.** For $y$ in the support, let $S_y$ be the number of $x\in\{0,1\}^m$ with
$f_m(x)0^{n-\ell(m)}=y$, so $\Pr[Y=y]=S_y2^{-m}$. Lemmas 2.1(a) and 2.2 with $\beta=2$, $\Lambda=2n$,
$v=5\log n$ give
$$\Pr\bigl[\mathrm{pK}^t(Y)<m-\log S_Y-5\log n\bigr]\le 2(2n+1)n^{-5}=O(n^{-4}).$$

**Good inputs.** Call $x$ *$C$-good* if $\mathrm{pK}^t(X\mid Y)\le\log S_Y+(C+c+5)\log n$. If
$G_t(X,Y)\le C\log n$ and the marginal bound holds, then
$\mathrm{pK}^t(X\mid Y)\le \mathrm{pK}^t(X,Y)-\mathrm{pK}^t(Y)+C\log n\le\log S_Y+(C+c+5)\log n$.
Hence $\Pr[G_t\le C\log n]\le\Pr[x\text{ is }C\text{-good}]+O(n^{-4})$.

**Inverter.** Fix $d\ge d_0$ and $C$. On input $(1^m,v)$ the algorithm $I$ sets $n=m^b$, $t=n^d$,
$y=v0^{n-\ell(m)}$; draws $\lambda\in\{0,\dots,2n\}$ with probability at least $1/(4n+2)$ for each value
(using $\lceil\log(2n+1)\rceil+1$ coins and failing on overflow), a program $p\in\{0,1\}^\lambda$ and a tape
$w\in\{0,1\}^t$ uniformly; runs $U(p,w,y)$ for $t$ steps; and if the output has the form $x'0^{n-m}$ with
$f_m(x')=v$, outputs $x'$. It runs in polynomial time (for fixed $d,C$).

For a $C$-good $x$ in the fibre of $v$, let $\kappa=\mathrm{pK}^t(X\mid Y)\le2n$ (for large $n$, as
$S_Y\le2^m$). With probability at least $2/3$ over $w$ some $\kappa$-bit program prints $X$; so
$$\Pr[I\text{ outputs }x]\ge\frac1{4n+2}\cdot\frac23\cdot2^{-\kappa}\ge\frac{1}{\pi(n)S_Y},\qquad \pi(n)=(4n+2)\tfrac32 n^{C+c+5}.$$
These events are disjoint for distinct $x$. Given $v=f_m(x)$, $x$ is uniform on its fibre of size
$S_Y$, so $\Pr_x[I\text{ inverts}]\ge \mathbb E_v[\#\{\text{good }x\in f^{-1}(v)\}/(\pi(n) S_v)]=\Pr_x[x\text{ good}]/\pi(n)$.

By io one-wayness applied to $I$ with exponent $c'=b(C+c+10)$, there are infinitely many $m$ with
$\Pr[I\text{ inverts}]\le m^{-c'}$, hence $\Pr[x\text{ good}]\le\pi(n)n^{-(C+c+10)}\le n^{-2}$ for large
such $m$. At these $n$, $\Pr[G_{n^d}>C\log n]\ge1-n^{-2}-O(n^{-4})\ge1-1/n$. $\square$

### 3.2 Item 2 implies item 3

Take $\mathcal D=\{d\ge d_0\}$, $D^{(d)}=D$, $e_d=e$ (the degree of $D$), $a_d=1$, $\alpha_d=d$. Then
$(1+e+1)/d\to0$ and $1-1/n\ge n^{-1}$. $\square$

### 3.3 Item 3 implies item 1

Assume no ioOWF exists. We use two facts.

- [HILNO23, Theorem 1, Items 1 $\Leftrightarrow$ 3] (conditional coding). For every polynomial-time
  samplable $E=\{E_M\}$ over $\{0,1\}^M\times\{0,1\}^M$ and every polynomial $q$ there is a polynomial
  $p$ such that for all large $M$,
  $\Pr_{(u,v)\sim E_M}[\mathrm{pK}^{p(M)}(u\mid v)\le-\log E_M(u\mid v)+\log p(M)]\ge1-1/q(M)$.
- [HILNO23, Theorem 7], the efficient coding theorem of Lu, Oliveira and Zimand [LOZ22],
  unconditional. For every polynomial-time samplable family $\{F_M\}$ there is a polynomial $s$ with
  $\mathrm{pK}^{s(M)}(v)\le-\log F_M(v)+\log s(M)$ for every $v$ in the support of $F_M$.

**One universal clocked sampler.** Fix a directly parsable enumeration of randomized machines. On
$1^M$, $E$ draws $i\in[1,M]$ and $n\in[1,M]$, each pair with probability at least $1/(4M^2)$ (drawing
$\lceil\log M\rceil+1$ bits for each and outputting $(0^M,0^M)$ on overflow); runs machine $i$ on $1^n$
for at most $M$ simulated steps; if it halts with two $n$-bit fields $(x,y)$, outputs
$(u,v)=(x0^{M-n},y0^{M-n})$, else $(0^M,0^M)$. $E$ is polynomial-time samplable. Apply the first fact
to $E$ with $q(M)=M^6$, giving $p$, and the second to $F=E^Y$, giving $s$. Summing, for all large $M$,
outside an event of $E_M$-probability at most $M^{-6}$,
$$\mathrm{pK}^{p(M)}(u\mid v)+\mathrm{pK}^{s(M)}(v)\le-\log E_M(u,v)+\log p(M)+\log s(M),\tag{3.1}$$
since $E_M(u\mid v)E^Y_M(v)=E_M(u,v)$. Different branches of $E$ may produce the same $(u,v)$; this only
increases $E_M(u,v)$, and no comparison between $E_M(u\mid v)$ and a branch's own conditional is needed.
Everything in (3.1) is fixed by $E$ alone, before any $d$ is chosen.

**Padding transfer.** There is an integer $L_0$, depending only on $U$, $p$ and $s$, such that for
$n\le M$ and $t\ge M^{L_0}$:
$$\mathrm{pK}^{t}(x\mid y)\le\mathrm{pK}^{p(M)}(x0^{M-n}\mid y0^{M-n})+\gamma\log M,\qquad \mathrm{pK}^{t}(y)\le\mathrm{pK}^{s(M)}(y0^{M-n})+\gamma\log M,$$
with an absolute constant $\gamma$. *Proof.* Let $\kappa=\mathrm{pK}^{p(M)}(u\mid v)$. The new program is
$h\,p'$ where $h$ is a fixed routine followed by self-delimiting codes of $n$ and $M$ ($O(\log M)$ bits),
and $p'$ is the remainder. Given condition $y$ and tape $w'$ of length $t$, it writes $v=y0^{M-n}$,
simulates $U(p',w'[1..p(M)],v)$ for $p(M)$ steps, and outputs the first $n$ bits of the output if the
output has length $M$. This takes at most $M^{L_0}$ steps. The prefix $w'[1..p(M)]$ is uniform, so on at
least $2/3$ of the $w'$ some $\kappa$-bit $p'$ works, and then $hp'$ (of the fixed length
$|h|+\kappa$) prints $x$. The marginal case is the same without condition. $\square$

**Contradiction.** Fix $d\in\mathcal D$, put $b=\lceil e_d+a_d\rceil+2$ and consider lengths $n$ with
$M=n^b$. For large $n$, the code index of $D^{(d)}$ is at most $M$ and its running time is at most
$M$; so the branch $(i,n)$ of $E$ produces $(x0^{M-n},y0^{M-n})$ with $(x,y)\sim D^{(d)}_n=:J$, and
$E_M(u,v)\ge J(x,y)/(4M^2)$. The exceptional event of (3.1) has $J$-probability at most
$4M^2\cdot M^{-6}=4M^{-4}$. Assume $d\ge L_0b$, so $n^d\ge M^{L_0}$. By (3.1) and the transfer,
outside that event
$$\mathrm{pK}^{n^d}(x\mid y)+\mathrm{pK}^{n^d}(y)\le-\log J(x,y)+K_1\log M,$$
where $K_1=\deg p+\deg s+2+2\gamma+O(1)$ does not depend on $d$. For the joint term, every $2n$-bit
pair is printed literally within $n^d$ steps for large $n$ (any $d\ge2$ suffices), so
$\mathrm{pK}^{n^d}(x,y)\le3n$; Lemmas 2.1(a) and 2.2 with $v=5\log M$ give
$\Pr_J[\mathrm{pK}^{n^d}(x,y)<-\log J(x,y)-5\log M]\le2(3n+1)M^{-5}$. So, with $K=K_1+5$,
$$\Pr_J\bigl[G_{n^d}(x,y)>Kb\log n\bigr]\le4M^{-4}+2(3n+1)M^{-5}=O(n^{-4b})<n^{-a_d}$$
for all large $n$ (as $4b>a_d$). Since $b\le 3(1+e_d+a_d)$ and $(1+e_d+a_d)/\min(d,\alpha_d)\to0$,
there is $d\in\mathcal D$ with $d>L_0 b$ and $\alpha_d>Kb$. For this $d$, $\{G>\alpha_d\log n\}\subseteq\{G>Kb\log n\}$
has probability below $n^{-a_d}$ at every large $n$, contradicting item 3. $\square$

**Remarks.** (1) The order is: no ioOWF; then $E$, $p$, $s$, $L_0$, $K$; then $d$; then $n$. The
constants $K$ and $L_0$ depend on the world (through the degrees of $p$ and $s$), but not on $d$; this
is all the proof by contradiction needs, and it is why the theorem has no explicit threshold ratio.
Theorem 2 shows that, for PSPACE-relativizing arguments, no explicit threshold is possible.
(2) The proof uses only [HILNO23, Theorem 1 Item 3 and Theorem 7] beyond counting. We have not checked
whether those relativize, so we do not claim that Theorem 1 is PSPACE-relativizing.
(3) Vacuity check. Item 3 is satisfiable exactly when ioOWFs exist; it is not satisfiable in the
worlds of Theorems 2 and 3, and both items 2 and 3 are satisfied, for instance, in any world with an
ioOWF by Section 3.1.

## 4. Linear-ratio worlds: proof of Theorem 2

Fix $k\ge2$. The construction does not depend on the universal machine beyond the stated overhead.

### 4.1 Stages and the language

Let $\nu_2(i)$ be the 2-adic valuation. Put $d_i=16+\nu_2(i)$, $n_1=16$, $n_{i+1}=n_i^{d_i+1}$. Every
$d\ge16$ equals $d_i$ for infinitely many $i$ (those $i$ with $\nu_2(i)=d-16$). At stage $i$ write
$n=n_i$, $d=d_i$, $t=n^d$ and
$$L=n^{\max(2,\lceil d/k\rceil)}.$$
The language $B=B_k$ consists of:
- tag $00$: true quantified Boolean formulas (any length);
- tag $10$ at length exactly $L_i$: the bits of a function $f_i:\{0,1\}^n\to\{0,1\}^n$, the query
  being a canonical encoding of (input $z$, bit index $j$) padded to length $L$ (possible as $L\ge n^2$);
- nothing else.

Lengths are well separated: $L_{i+1}\ge n_{i+1}^2=n^{2d+2}>t$, so no computation of $t$ steps reaches a
later table, and $L_i<L_{i+1}$. Also $t\le L^k$, since $k\lceil d/k\rceil\ge d$.

**Choice of $f_i$.** Fix the field $\mathbb F_{2^n}$ by the lexicographically first irreducible
polynomial of degree $n$, with a fixed bit representation. A candidate $f$ is a polynomial over
$\mathbb F_{2^n}$ of degree at most $t$, given by its $t+1$ coefficients. Let $B_f$ denote $B$ with the
earlier stages and TQBF fixed and $f$ at stage $i$; up to length $t$ it is determined. Put
$b=\lfloor3n/4\rfloor$, and call $x\in\{0,1\}^n$ *bad for $f$* if
$\mathrm{pK}^{t,B_f}(x\mid f(x))<b$ or $\mathrm{pK}^{t,B_f}(f(x))<b$. Let $f_i$ be the candidate with
the fewest bad inputs, ties broken lexicographically.

### 4.2 Lower bounds for a random candidate

Let $f$ be a uniformly random candidate. Its values at any $t+1$ distinct points are independent and
uniform (interpolation).

**Lemma 4.1 (planted input).** Fix a program and a public tape, so that $U^{B_f}$ with condition $y$ is
a deterministic oracle algorithm $\mathcal A$ making at most $t$ queries. Then
$\Pr_{f,x}[\mathcal A^{B_f}(f(x))\text{ outputs }x]\le(t+1)2^{-n}$.

*Proof.* Queries outside the stage-$i$ table are answered by fixed data independent of $f$ and $x$. Grant
$\mathcal A$ the whole value $f(z)$ at its first bit query to a new point $z$; this only helps. Sample
the experiment as follows: draw $x$ and $y$ independently and uniformly, set $f(x)=y$, and answer each
query at a new point $z\ne x$ with a fresh uniform value. This has the right law, because at most $t+1$
points (the planted one and at most $t$ queried ones) are involved. Couple it with the *unplanted*
process, which answers every new point, including $x$, with fresh uniform values. The two processes
agree until $\mathcal A$ queries $x$. The unplanted transcript is independent of $x$. Success in the
planted process requires $x$ to be a queried point or the final output, that is, $x$ lies in a list of
at most $t+1$ points determined by the unplanted transcript up to that time. So the probability is at
most $(t+1)2^{-n}$. $\square$

**Conditional bound.** Union over the fewer than $2^b$ programs of length less than $b$ and
averaging over tapes give $\mathbb E_{f,x}\Pr_w[\exists p,|p|<b,\ \text{success}]\le2^b(t+1)2^{-n}$.
By Markov's inequality at level $2/3$,
$$\Pr_{f,x}\bigl[\mathrm{pK}^{t,B_f}(x\mid f(x))<b\bigr]\le\tfrac32(t+1)2^{b-n}.$$

**Marginal bound.** Let $S_f=\{y:\mathrm{pK}^{t,B_f}(y)<b\}$; by Lemma 2.1(a), $|S_f|<3\cdot2^b$ for
every $f$ (this set may depend on $f$). Let $Q_f$ be the law of $f(x)$ for uniform $x$. By
Cauchy–Schwarz, $Q_f(S_f)\le\sqrt{|S_f|\sum_yQ_f(y)^2}$. Pairwise independence gives
$\mathbb E_f\sum_yQ_f(y)^2=\Pr[x=x']+\Pr[x\ne x']2^{-n}\le2^{1-n}$. By Jensen,
$$\mathbb E_fQ_f(S_f)\le\sqrt{3\cdot2^b\cdot2^{1-n}}=\sqrt{6\cdot2^{b-n}}.$$

So the expected fraction of bad inputs is at most $\tfrac32(t+1)2^{-n/4}+\sqrt6\,2^{-n/8}\le2^{-n/9}$ for
all large stage lengths with $d_i=d$ fixed. The chosen $f_i$ has at most this fraction. (It does not
matter that a program could "compute" $f_i$ through TQBF: $f_i$ minimises exactly the quantity whose mean
was bounded.)

### 4.3 The joint upper bound and the sampler

A program holding a self-delimiting code of $n$ (with $d$ and $k$ fixed in the routine) and the literal
$x$ computes the stage parameters, asks the $n$ queries for the bits of $f_i(x)$ and prints $(x,f_i(x))$.
With either tape convention this costs $O_d(nL\,\mathrm{polylog}\,n)=O_d(n^{1+\lceil d/k\rceil}\mathrm{polylog}\,n)$
steps, below $t=n^d$ for large $n$ because $d\ge16$ and $k\ge2$, including simulation overhead (and a
constant slowdown such as the factor 100 of Section 5). So $\mathrm{pK}^{t,B}(x,f_i(x))\le n+O_d(\log n)$.
For $x$ not bad,
$$G^{B}_{t}(x,f_i(x))\ge 2b-n-O_d(\log n)\ge n/3$$
for large $n$.

The sampler $D^{(d)}$, on $1^n$, checks whether $n=n_i$ with $d_i=d$ by iterating the recurrence with
arithmetic capped above $n$; if so it draws $x$ and outputs $(x,f_i(x))$ using $n$ queries, and
otherwise outputs $(0^n,0^n)$. Its time is $O_d(nL\,\mathrm{polylog}\,n)\subseteq O_d(n^{\max(2,\lceil d/k\rceil)+2})$, and at each stage length with
$d_i=d$ (large enough) it satisfies the bound of Theorem 2.

### 4.4 $B_k$ is in PSPACE

Given a query $q$: for tag $00$ evaluate the formula in polynomial space. For tag $10$, decide whether
$|q|=L_i$ for some $i$ by iterating the recurrence with capped arithmetic. If so, find $f_i$:
enumerate candidates ($n(t+1)$ bits), and for each count its bad inputs exactly by enumerating inputs,
tapes ($t$ bits) and programs, simulating $t$ steps; answer queries to the current table by evaluating
the candidate, queries to TQBF directly, and queries to earlier tables recursively (they have strictly
smaller length). Keep the best candidate so far. Since $t\le L^k$ the space at each level is polynomial
in $L$ with exponent $O(k)$, and there are fewer than $L$ levels. So $B_k\in\mathrm{PSPACE}$ and it is
PSPACE-complete via tag $00$. This completes the proof of Theorem 2. $\square$

**Proof of Corollary 2.1.** Given $\rho>0$ choose $k$ with $1/k<\rho$. Relative to $B_k$ take
$\mathcal D=\{d\ge d_\rho\}$ with $d_\rho\ge2k$, $e_d=\lceil d/k\rceil+2$, $a_d=1$, $\alpha_d=d$; since $n/3>d\log n$ for large $n$, the hypothesis holds with
$(1+e_d+a_d)/d\le 1/k+5/d\le\rho$ for $d\ge d_\rho$. No ioOWF exists relative to $B_k\in\mathrm{PSPACE}$. $\square$

**Consistency with [HILNO23].** Relative to $B_k$ there is no ioOWF, yet for each fixed $d$ the sampler
$D^{(d)}$ violates same-clock SoI at $n^d$. This does not contradict a relativized [HILNO23, Theorem 1,
Item 2], whose polynomial $p$ may depend on the sampler: here it must exceed $n^d$. Indeed, inverting
the stage table needs about $t+1$ evaluations of a degree-$t$ polynomial, which takes at least $t$ steps.

## 5. A symmetric world: proof of Theorem 3

### 5.1 The machine $U^\star$

$U^\star$ uses a persistent query tape (Section 2.4) and two disjoint program formats.

1. **Ordinary mode** runs a standard efficient universal simulation slowed by a factor of 100. In $t$
   steps it asks only queries of length at most $t/100$.
2. **Rank mode** is hardwired, not simulated. A rank program declares an output size $m$, an integer
   exponent $e\ge16$, an operation $\mathrm{op}\in\{\mathrm{marg},\mathrm{cond}\}$, integers $k\le3m$
   and $h\le m$, and a rank. $m$ and $e$ are self-delimiting ($\log z+O(\log\log(z+2)+1)$ bits each),
   $k$ and $h$ have fixed widths determined by $m$, and the remainder of the program is the rank (at
   most $3m+3$ bits). Every query has length exactly $\ell=\lfloor m^e/4\rfloor$ and consists of tag
   $01$, these data (with the rank's length), the $m$-bit condition if $\mathrm{op}=\mathrm{cond}$,
   padding, and an output index at the end. The routine writes the query once, then varies only the
   index suffix to collect $m$ answer bits, and outputs exactly those $m$ bits. It aborts without output
   on malformed data.

For fixed $e$ and large $m$, rank mode finishes in $\ell+O_e((\ell/m)\log m+m\,\mathrm{polylog}\,m)<m^e$
steps. The header costs $3\log m+O_e(\log\log m)$ bits beyond the rank.

**The privileged mode is necessary for this construction.** If the rank routine were simulated with the
same constant slowdown $c$ as every other program, decoders and the programs they rank could both reach
query length $t/c$, so the service could not be hidden from ranked programs by query length, under
either tape convention. Whether a symmetric world exists for a standard single-mode machine is open
(Section 8). The persistent tape is also needed: with a clearing tape, collecting $m$ bits would cost
$m\ell>t$ steps.

### 5.2 The language $A$

Tag $00$ holds TQBF. Tag $01$ is a rank service defined by recursion on query length; all other
entries are $0$. For a well-formed tag-$01$ query of length $\ell$ about $(m,e)$ (with
$4\ell\le m^e<4\ell+4$), let $A_{<\ell}$ answer $A$ below length $\ell$ and $0$ at length $\ge\ell$, and set
$$S_k=\{(x,y)\in(\{0,1\}^m)^2:\ \mathrm{pK}^{m^e,A_{<\ell}}(x,y)\le k\},\quad S_k(y)=\{x:(x,y)\in S_k\},\quad T_{k,h}=\{y:2^h\le|S_k(y)|<2^{h+1}\}.$$
Operation $\mathrm{marg}$ returns the bits of the member of $T_{k,h}$ of the given lexicographic rank;
$\mathrm{cond}$ returns the bits of the member of $S_k(y)$ of the given rank. (Out-of-range ranks
return $0$.)

**$A\in\mathrm{PSPACE}$.** To answer a tag-$01$ query, enumerate candidate pairs, lengths $j\le k$,
tapes of length $m^e\le4\ell+4$ and programs; count the tapes on which some $j$-bit program prints the
pair within $m^e$ steps, answering subqueries of length $<\ell$ recursively, depth first, and those of
length $\ge\ell$ by $0$. Fibre sizes and ranks are computed by further counting. There are at most
$\ell+1$ nested frames, each of space polynomial in $\ell$. TQBF makes $A$ PSPACE-complete.

### 5.3 Truncation is exact at the clock $n^d$

Fix $d\ge16$, let $t=n^d$ and $\ell=\lfloor t/4\rfloor$ (the service length for $(m,e)=(n,d)$). We
claim that for every $2n$-bit target, the set of (program, tape) pairs that print it within $t$ steps is
the same relative to $A$ and to $A_{<\ell}$. Ordinary programs ask only queries of length
$\le t/100<\ell$. A rank program printing a $2n$-bit string must declare $m'=2n$. If its exponent is
$e'\ge d$, its first query has length $\lfloor(2n)^{e'}/4\rfloor>t$, so it cannot finish within $t$
steps in either world. If $e'\le d-1$, all its queries have length
$\lfloor(2n)^{d-1}/4\rfloor<\ell$ once $n>2^{d-1}$. Rank programs with $m'\neq2n$ do not print $2n$-bit
strings. Hence $S_k$ computed by the service for $(n,d)$ is the true set
$\{(x,y):\mathrm{pK}^{t,A}(x,y)\le k\}$.

### 5.4 The gap bound

Let $x,y\in\{0,1\}^n$, $k=\mathrm{pK}^{t,A}(x,y)$; ordinary literal printing gives $k\le3n$ for large
$n$. Let $h=\lfloor\log|S_k(y)|\rfloor$ (note $x\in S_k(y)$), so $y\in T_{k,h}$. By Lemma 2.1(a),
$|S_k|<3\cdot2^k$, hence $|T_{k,h}|2^h\le|S_k|$ gives $|T_{k,h}|<3\cdot2^{k-h}$. The rank of $y$ in
$T_{k,h}$ has at most $k-h+2$ bits and the rank of $x$ in $S_k(y)$ at most $h+1$ bits. The two rank
programs (with $m=n$, $e=d$) are deterministic and finish within $t$. Therefore
$$\mathrm{pK}^{t,A}(y)\le k-h+2+3\log n+O_d(\log\log n),\qquad \mathrm{pK}^{t,A}(x\mid y)\le h+1+3\log n+O_d(\log\log n),$$
and $G^A_t(x,y)\le6\log n+O_d(\log\log n)+3\le d\log n=\log t$ for large $n$. $\square$

Theorem 2's construction (for any $k$) uses only ordinary mode, so it holds for $U^\star$ as well; in
$B_k$, rank programs read only zeros. The two worlds therefore use the same machine.

## 6. Why direct products do not help

Let $P\in\{\mathrm{pKt},\mathrm{rKt}\}$ and $g=g_P$. A **batch** of size $r$ from $D$ is $r$ independent
samples $(x_i,y_i)\sim D_n$, written $X^r=x_1\cdots x_r$, $Y^r=y_1\cdots y_r$, with $N=nr$. For a
threshold $C\log n$ let $H$ count the samples with $g(x_i,y_i)\ge C\log n$. *Direct-product amplification*
would assert constants $c,\delta>0$, $K\ge0$ with
$$\Pr\bigl[g(X^r,Y^r)\ge cH\log n-K\log N\bigr]\ge\delta \tag{DP}$$
along the lengths where the single-copy violation probability is at least $n^{-a}$, for
$r=\lceil n^{a+1}\rceil$. If it held, a witness of [HMO26, Theorem 4] would give $\Omega(n\log n)$ gaps
for a single batch sampler, independent of $C$.

### 6.1 An unconditional batch ceiling

**Theorem 6.** Let $D$ be a sampler running in time $2^{O(n)}$ and $P\in\{\mathrm{pKt},\mathrm{rKt}\}$.
There is a constant $A_D$ (depending on $D$ and $U$) such that for all integers $n,r,u\ge1$, with $N=nr$,
$$\Pr_{D_n^{\otimes r}}\bigl[g(X^r,Y^r)>A_D\,(n+\log(2N)+u)\bigr]\le2^{-u}.$$
The proof uses only sampling and counting, so it holds relative to every oracle.

*Proof.* Write $p(x,y)=D_n(x,y)$, $q(y)=\sum_xp(x,y)$, $F=n+\log(2N)+u$, and
$$\Lambda=2^{2n},\quad\tau=\frac{2^{-2n-u-2}}{r},\quad\eta=\frac1{10r},\quad\Delta=\frac{\tau\eta}{10\Lambda},\quad G=2\Lambda,\quad\varepsilon=\frac{\Delta}{4G}.$$

*Typical batches.* The batch is typical if every observed pair has $p(x_i,y_i)\ge\tau$. Cells of mass
below $\tau$ have total mass below $\Lambda\tau$, so a batch is atypical with probability at most
$r\Lambda\tau=2^{-u-2}$. In a typical batch also $q(y_i)\ge\tau$.

*A reproducible table.* For an offset $j\in\{0,\dots,G-1\}$ consider the grid
$\{j\Delta/G+z\Delta:z\in\mathbb Z\}$. A value $p$ *forbids* $j$ if it lies within $\varepsilon$ of a grid
point. The forbidden window has width $2\varepsilon=\Delta/(2G)$, less than the spacing $\Delta/G$
between offsets, so each of the $\Lambda$ cell values forbids at most one offset; as $G>\Lambda$ some
offset $j$ is allowed by all cells. Fix such $j$. Let $b(x,y)$ be $p(x,y)$ rounded down to this grid and
clipped at $0$; let $b_y=\sum_xb(x,y)$ and $Z=\sum b$. Each mass drops by at most $\Delta$, so
$1-\Lambda\Delta\le Z\le1$, and for typical observations
$$b(x_i,y_i)\ge p(x_i,y_i)-\Delta\ge(1-\eta)p(x_i,y_i),\qquad q(y_i)\ge b_{y_i}\ge q(y_i)-2^n\Delta\ge(1-\eta)q(y_i).$$
The decoder runs $D_n$ $M=\lceil100(n+1)/\varepsilon^2\rceil$ times on disjoint segments of its random bits
and forms empirical masses. By Hoeffding's inequality and a union bound, with probability at least
$1-2\Lambda e^{-2M\varepsilon^2}>2/3$ every empirical mass is within $\varepsilon$ of the true one; then,
since each true mass is more than $\varepsilon$ from every grid point, rounding the empirical masses gives
exactly $b$. This is the shared-rounding method of [HLN24, §2.1, Lemmas 4.7–4.8], which they credit to
Goldberg–Sipser and Trevisan–Vadhan–Zuckerman; here one shift serves the whole single-copy table.

*One code per batch.* Fix a typical batch. Model $Y^r$ by the product of $b_y/Z$ and $X^r$ given $Y^r$
by the product of $b(x,y)/b_y$. The model masses of the target are at least
$(1-\eta)^r\ge0.9$ times $Q(Y^r)=\prod q(y_i)$ and $J(X^r,Y^r)/Q(Y^r)$, where $J=\prod p(x_i,y_i)$.
Encode each with one arithmetic code: subdivide $[0,1)$ in lexicographic order by the model
probabilities of successive symbols; a target interval of length $w$ contains a dyadic rational with
denominator $2^{\lceil-\log w\rceil+1}$, whose numerator is sent. Decoding uses exact comparisons with
half-open intervals. All grid weights are integer multiples of $\Delta/G$, a dyadic-times-$r^{-2}$
quantity with $O(F)$ bits, so interval endpoints at step $i$ have $O(iF)$ bits.

*Costs.* $\log M=12n+2u+4\log r+O(\log(2n))=O(F)$. Sampling ($M$ runs, each in $2^{O(n)}$ steps),
rounding ($\Lambda$ cells) and decoding ($r2^n$ symbol comparisons on $O(rF)$-bit numbers) take time
$t=2^{O_D(F)}$, so $\lceil\log t\rceil=O_D(F)$. The program holds $j$ ($2n+1$ bits), self-delimiting
$n,r,u$ and the code width ($O(\log(2N)+\log(2u))$ bits) and the numerator (at most
$-\log Q(Y^r)+3$, respectively $-\log(J/Q)+3$, bits). Its random bits come from the public tape (pKt,
which has $2^k\ge t$ bits) or its private string (rKt). Hence, for typical batches,
$$P(Y^r)\le-\log Q(Y^r)+O_D(F),\qquad P(X^r\mid Y^r)\le-\log\frac{J(X^r,Y^r)}{Q(Y^r)}+O_D(F).$$

*Joint lower bound.* Literal printing gives $P(X^r,Y^r)\le c_*N$ for a constant $c_*$. By Lemma 2.1(b,c)
at most $(c_*N+1)2^i$ strings have $P$-value $i\le c_*N$. Lemma 2.2 with
$v=u+\lceil\log(4(c_*N+1)^2)\rceil$ gives $P(X^r,Y^r)\ge-\log J-v$ except with probability $2^{-u-2}$.

Outside both exceptional events (total probability at most $2^{-u}$), the information terms cancel and
$g(X^r,Y^r)\le O_D(F)+v=O_D(F)$. The decoder's own failure probability is absorbed by the $2/3$ in the
definitions of $P$ and costs nothing here. $\square$

**Corollary 7.** Let $D$ be polynomial-time and suppose $\Pr[g(x,y)\ge C\log n]\ge n^{-a}$ at a length
$n$. At $r=\lceil n^{a+1}\rceil$, for every $c>0$ and $K\ge0$, the probability in (DP) is at most
$e^{-n/8}+2^{-n}$ for all large such $n$. More generally (DP) fails along any polynomial schedule with
$r\Pr[g\ge C\log n]=\omega(n/\log n)$.

*Proof.* $H$ is a sum of independent indicators with mean at least $n$, so $\Pr[H<n/2]\le e^{-n/8}$.
On $H\ge n/2$ the target exceeds $(c/2)n\log n-O(\log n)$, which is eventually larger than the bound
$A_D(3n+\log 2N)$ of Theorem 6 at $u=n$. $\square$

So (DP) as formulated fails unconditionally for every witness of [HMO26, Theorem 4], for both
measures. The theorem leaves open batches with $1\ll\mathbb E H\lesssim n/\log n$; the next two
results address them.

### 6.2 Small batches: the conditional ceiling and two oracle worlds

**Proposition 8 (pKt).** Suppose no ioOWF exists. Let $D$ be a polynomial-time sampler and $r(n)$ a
polynomial-time computable polynomial schedule with $N(n)=nr(n)$ strictly increasing. For every
$\theta>0$ there is $L$ such that for all large $n$,
$\Pr[g_{\mathrm{pKt}}(X^r,Y^r)>L\log N]\le N^{-\theta}$.

*Proof.* Let $E$ on $1^N$ output $(Y^r,X^r)$ from $D_n^{\otimes r}$ if $N=N(n)$, and $(0^N,0^N)$
otherwise. By [HLO24, Theorem 36] (the almost-everywhere version, equivalent to the absence of ioOWFs)
with $q(N)=N^\theta$ there is $c$ with
$\mathrm{pKt}(Y^r,X^r)\ge\mathrm{pKt}(Y^r)+\mathrm{pKt}(X^r\mid Y^r)-c\log N$ with probability
$1-N^{-\theta}$ for all $N$. Swapping the two $N$-bit halves of a pKt description costs $O(\log N)$
(a fixed interpreter buffers and copies, encodes the original level $O(N)$ in $O(\log N)$ bits and masks
tape reads beyond the original tape length), so $\mathrm{pKt}(X^r,Y^r)\ge\mathrm{pKt}(Y^r,X^r)-O(\log N)$. $\square$

**Corollary 8.1.** If for some polynomial-time sampler, schedule as above, and constants
$C,c,\delta,K$, (DP) holds with $\mathbb E H\to\infty$ along infinitely many $n$, then ioOWFs exist.
(Indeed $H\ge\mathbb EH/2$ with probability tending to $1$ and $\log N=O(\log n)$, so the target
$cH\log n-K\log N$ eventually exceeds $L\log N$.) Batching therefore offers no route to ioOWFs that is
easier than exhibiting a sampler with super-logarithmic same-sampler gaps.

**Relation to the proof of [HMO26, Theorem 4].** That proof is by contradiction: from average-case SoI
it derives $\mathrm{PSPACE}\subseteq\mathrm{BPP}$ [HMO26, Lemma 12 and Remark 1], and then a
contradiction. It does not exhibit one named sampler. Theorem 6 applies to whichever sampler witnesses
the theorem. In any world where the final step's hypothesis $\mathrm{PSPACE}\subseteq\mathrm{BPP}$ holds,
$\mathrm{NP}\subseteq\mathrm{BPP}$, so no ioOWF exists and Proposition 8 caps every sampler. (This
observation has had in-house review only.)

**Proposition 9 (oracle worlds, pKt and rKt).**
(a) Relative to TQBF, for every polynomial-time oracle sampler and polynomial schedule with
$\mathbb EH\to\infty$, the probability in (DP) tends to $0$.
(b) Let $\pi=(\pi_n)$ be independent uniform permutations of $\{0,1\}^n$, accessed by forward bit queries.
For almost every $\pi$, the sampler $X$ uniform, $Y=\pi_n(X)$, with $r=\lfloor\sqrt n\rfloor$, satisfies:
the one-copy gap exceeds $C\log n$ with probability tending to $1$ for every $C$, and the batch gap
exceeds $n/4-O(\log N)$ with probability tending to $1$. So (DP) holds with every $c,K$ and $\delta$ near 1.
Hence the existence of a sampler with small-batch amplification is not settled by relativizing arguments.

*Proof.* (a) Relative to $O=$ TQBF, $\mathrm P^O=\mathrm{PSPACE}$. For a polynomial-time $O$-sampler
using $\rho(n)$ coins, the number of coin strings producing a given output prefix (or, for $X$, a given
$Y$ and $X$-prefix) is computable in polynomial space by enumeration with oracle calls answered in
PSPACE, hence in $\mathrm P^O$. Arithmetic coding with these exact bit-by-bit probabilities
(denominators are powers of $2^{\rho(n)}$, so all numbers have polynomially many bits) gives deterministic
polynomial-time decoders, and
$P^O(Y^r)\le-\log Q(Y^r)+O(\log N)$, $P^O(X^r\mid Y^r)\le-\log(J/Q)+O(\log N)$, with $n,r$ and the code
width encoded in $O(\log N)$ bits. The joint counting of Theorem 6 with $v=4\log N+O(1)$ gives
$g\le O(\log N)$ except with probability $N^{-2}$. Since $H\ge\mathbb EH/2$ with probability tending to 1
and $\log N=O(\log n)$, the target in (DP) eventually exceeds $O(\log N)$.

(b) Fix a program and tape (for rKt also its private bits), so the computation is a deterministic
algorithm with at most $T$ queries to $\pi_n$; queries to other lengths are independent of $\pi_n$ and can
be fixed. Given $y$, each query at a new point $z$ reveals a uniform value among the unrevealed ones, so it
hits $y$ with probability at most $1/(2^n-T)$; if no query hits, the preimage is uniform among at least
$2^n-T$ unqueried points. So the probability of outputting the preimage of a uniform target is at most
$(T+1)/(2^n-T)\le2(T+1)2^{-n}$ for $T\le2^{n-1}$. Let $\kappa=\lfloor n/4\rfloor$ and $T=2^\kappa$ (a
Levin cost $\le\kappa$ allows at most $2^\kappa$ steps). Outputting $X^r$ requires outputting $x_1$. A union
bound over the at most $(\kappa+1)2^\kappa$ program/time pairs of cost $\le\kappa$ and Markov's inequality at
level $2/3$ over tapes or private bits give
$\Pr_{\pi,\text{batch}}[P(X^r\mid Y^r)\le\kappa]=O((\kappa+1)2^{\kappa}\cdot 2^{\kappa+1}2^{-n})=O(n2^{-n/2})$, and
the same for one copy. The marginal $Y^r$ is uniform on $\{0,1\}^N$ for every $\pi$, so by Lemmas 2.1 and
2.2, $P(Y^r)\ge N-6\log N$ except with probability $O(N^{-4})$. The joint pair is printed from the literal
$X^r$ with $rn$ queries, so $P(X^r,Y^r)\le N+O(\log N)$. Hence the batch gap is at least
$n/4-O(\log N)$ and the one-copy gap at least $n/4-O(\log n)$, outside events whose expected
probability (over $\pi$) is summable in $n$ after taking square roots; by Markov's inequality and
Borel–Cantelli, for almost every $\pi$ the exceptional probabilities tend to $0$. Since $H\le r=\lfloor\sqrt n\rfloor$,
the target $cH\log n-K\log N$ is $o(n)$. $\square$

**Remark 6.1 (fixed polynomial time).** Theorem 6 with $P$ replaced by $\mathrm{pK}^t$ at a common clock
$t$ is true when $t\ge2^{c_D(n+u+\log 2r)}$ (the decoders then fit, and counting at a fixed clock still
applies), but it is false relative to a random permutation oracle at polynomial clocks. Take $r=n$,
$N=n^2$, $t=N^d$ with $d$ large enough for joint printing. Targets are distinct except with probability
$r^2/2^n$. For a fixed program and tape, append the $r$ guessed inputs to the queries and pad to $t+r$
distinct points; the revealed values form a uniform sequence without replacement, independent of the
targets, so all $r$ targets appear with probability at most $((t+r)/(2^n-r))^r$. A union bound over fewer
than $2^{\kappa+1}$ programs with $\kappa=\lfloor N/2\rfloor$ and Markov over tapes bound the probability of
$\mathrm{pK}^t(X^r\mid Y^r)\le\kappa$ by $r^22^{-n}+3\cdot2^\kappa(2(t+r)2^{-n})^r$, which is summable. With the
uniform marginal and literal joint printing, the gap is at least $N/2-O(\log N)$ with probability tending
to 1 for almost every $\pi$, exceeding $O(n)$. As Theorem 6 relativizes, the fixed-clock analogue of
Theorem 6 has no relativizing proof.

**Remark 6.2 (fixed clock, witness exponent free).** In the same-clock $\mathrm{pK}^{t}$ model, if for some
large $d$ the class of witnesses with $\Pr[G_{n^d}\ge C\log n]\ge n^{-a}$ is nonempty, then some member
fails (DP) at $t=N^d$, provided the witness exponent $a$ may be chosen large. The proof splits on ioOWF
existence, using [HILNO23, Theorem 1 Item 2 and Theorem 7] in one case and a decoder-threshold sampler in
the other. We omit it here; it does not cover a prescribed $a$, which remains open.

**Remark 6.3 (relation to [HLN24]).** Theorem 6 is a near-corollary of [HLN24, Theorem 4.6]. That theorem
bounds $\mathrm{rK}^{p(n)}$ of a suffix by its conditional self-information plus $O(\log n\ell(n)q(n))$ for
distributions that are *next-bits-predictable* (their Definition 4.1) by a randomized algorithm running
in time polynomial in the family index $n$, with an additional charge for "light" next bits. Reindex the
batch family by an integer index $\mathcal B\ge 2/\tau$ with $\log\mathcal B=O(F)$ encoding $(n,r,u)$, output
a prefix-free tag of $\mathcal B$ followed by $Y^r$ (respectively $Y^rX^r$) restricted to typical batches.
Then every actual next-bit probability exceeds $1/\mathcal B$, so there are no light bits at
$q(\mathcal B)=\mathcal B+1$, and empirical frequencies give a predictor running in time polynomial in
$\mathcal B$ (that is, $2^{O(F)}$). Applying the theorem to the two laws and converting $\mathrm{rK}^{p(\mathcal B)}$
to $\mathrm{rKt}$ (and $\mathrm{rKt}$ to $\mathrm{pKt}$) costs $O(\log\mathcal B)=O(F)$, which recovers both
upper bounds in Theorem 6. This is a sketch; the self-contained proof above does not depend on it. We
attribute the method to [HLN24], not the batch statement.

## 7. Related work

**Average-case SoI and OWFs.** [HILNO23, Theorem 1] characterizes the absence of ioOWFs by
almost-everywhere same-clock average-case SoI for $\mathrm{pK}^t$ (Item 2), and by average-case
conditional coding (Item 3); Appendix A of that paper treats the io/ae variants. Our Theorem 1 is a
quantifier refinement: it replaces "every sampler at every clock above a sampler-dependent polynomial" by
a condition on fixed clocks, with explicit control of sampler and tail exponents. [HLO24, Theorem 36]
gives the Levin-type ($\mathrm{pKt}$) characterization; [HLN24, Theorem 1.2] gives a private-coin
($\mathrm{rK}$) conditional-coding characterization. Liu and Pass [LP20] characterized OWFs by the mild
average-case hardness of time-bounded Kolmogorov complexity [verify: theorem numbers not checked]. The
unconditional efficient coding theorem for $\mathrm{pK}^t$ is due to Lu, Oliveira and Zimand [LOZ22]
(used via [HILNO23, Theorem 7]).

**Unconditional SoI failure.** [HMO26, Theorem 4] proves that for $\mathrm{rKt}$ and $\mathrm{pKt}$, for
every $C$, some samplable $D$ (depending on $C$) violates SoI by $C\log n$ with inverse-polynomial
probability infinitely often; [HMO26, Corollary 3] gives worst-case failure with polylogarithmic error for
$\mathrm{pKt}$. Our Section 6 shows that independent repetition cannot turn these into larger gaps for the
Levin measures, and Theorem 1 shows what a fixed-clock analogue would have to achieve.

**Oracle worlds for SoI.** Relativized failures of SoI were known for polynomial-time (distinguishing)
complexity [LR05, Lee06] (as summarised in [GHLLO26b, §1]; not checked at source [verify]). The nearest
relatives of Theorem 2 are two oracle theorems by Goldberg, Hu, Lu, Lyu and Oliveira, both preprints:

- [GHL+25, Theorem 5.12] (ECCC TR25-215, revision 1, 9 Feb 2026): there are an oracle $O$ with
  $\mathrm{PH}^O\subseteq\mathrm P^O$ and $\varepsilon>0$ such that **for all large $n$ there exist
  $x,y\in\{0,1\}^n$ such that for every** $\mu\in\{\mathrm{rKt},\mathrm{pKt},\mathrm{nKt},\mathrm{rnKt},\mathrm{pnKt}\}$,
  $\mu^O(x,y)<\mu^O(x)+\mu^O(y\mid x)-\varepsilon n$.
- [GHLLO26b, Theorem 3 = Theorem 66] (author version of 13 Oct 2026): the same conclusion with the
  measure quantified **before** the strings: for every $\mu$ in the same list, for all large $n$ there
  exist $x,y$.

Both give linear SoI failure in a world without OWFs, as Theorem 2 does. The differences: their measures
are worst-case Levin-type measures ($\mu$ charges $\log t$), their strings are shown to exist rather than
sampled, and their oracle collapses PH to P. Theorem 2 concerns the same-clock measure $\mathrm{pK}^{n^d}$
at each fixed $d$, average case over a polynomial-time sampler, with a PSPACE-complete oracle and an
explicit sampler-time exponent $\lceil d/k\rceil+2$ for any chosen $k$. That tunable ratio is what makes
Theorem 2 a barrier for the threshold in Theorem 1. Neither paper states a fixed-clock characterization
like Theorem 1 (checked at source for the two theorems cited).

**Bounded relativization.** Hirahara, Lu and Ren [HLR23] define $\mathcal C$-relativizing statements and
observe that many non-relativizing results, such as $\mathrm{IP}=\mathrm{PSPACE}$, are PSPACE-relativizing
(ECCC abstract). [HLO24, Theorem 4] describes its own PSPACE oracle as "an even stronger
PSPACE-relativization barrier in the sense of [HLR23]". Our Theorems 2 and 3 are barriers of the same kind.

**Time slack in P = NP $\Rightarrow$ SoI.** Longpré and Watanabe's theorem has time slack between the two
sides [HILNO23, p. 6 contrasts it with the same-clock form]. Theorem 2 shows that "$\mathrm P=\mathrm{PSPACE}$
implies same-clock average-case SoI at a fixed clock $n^d$" fails relative to $B_k$, so such slack (or a
sampler-dependent clock) is necessary for PSPACE-relativizing arguments, at every fixed $d\ge16$.

**Coding with shared rounding.** The reproducible-rounding step of Theorem 6 is from [HLN24, §2.1 and
Lemmas 4.7–4.8], who credit Goldberg–Sipser and Trevisan–Vadhan–Zuckerman.

## 8. Open problems and what would move past the barriers

1. **Does Theorem 1 PSPACE-relativize?** Its proof uses only [HILNO23, Theorem 1 Item 3, Theorem 7] and
   counting. If those relativize to PSPACE oracles, then no PSPACE world without ioOWFs reaches the
   vanishing ratio, and Theorem 2 is optimal in kind.
2. **Quantitative form.** The proof of Theorem 1 gives $K,L_0=O(\deg p+\deg s)$. In a world without
   ioOWFs, a sampler of time $n^e$ with tail $n^{-a}$ and gap above $Kb\log n$ at clock $n^d$ must
   satisfy $e+a+3\ge d/O(\deg p+\deg s)$. Is there a matching construction, with $B_k$ as the extreme?
3. **A symmetric world for standard machines.** Theorem 3 needs a privileged rank mode. Is there an
   oracle relative to which same-clock SoI holds for a single-mode universal machine with constant
   slowdown, under either tape convention? Without the truncation of Section 5.3, a rank service must
   answer questions about programs that query it, which invites a Berry-type self-reference.
4. **The unrelativized fixed-clock question $\mathsf T_d$.** By Theorems 2 and 3 a resolution needs
   non-PSPACE-relativizing techniques (for $U^\star$, in either direction). By Theorem 1, a proof of
   $\mathsf T_d$ for all large $d$ with sampler exponents $o(d)$ would itself prove ioOWFs.
5. **Small batches.** By Proposition 9 and Corollary 8.1, small-batch amplification for a single sampler
   is not settled by relativizing arguments and would imply ioOWFs. Its unrelativized status is open, as
   is the fixed-clock version with a prescribed witness exponent.

What would move toward OWFs: a construction whose sampler and tail exponents grow sublinearly in the
clock exponent while the same-clock gap stays above the clock coefficient (Theorem 1, item 3); by
Theorem 2 its proof must use a property that fails for some PSPACE oracle.

## 9. Status of each result

| result | status |
|---|---|
| Theorem 1 | proof complete in this text; in-house automated reviews (adversarial referee and two fresh reviews) of the underlying argument passed; relies on [HILNO23, Theorem 1 Item 3, Theorem 7] |
| Theorem 2, Corollary 2.1 | proof complete; in-house reviews passed; holds for every universal machine with quasi-linear overhead and either tape convention |
| Theorem 3 | proof complete; in-house reviews passed; specific to the machine $U^\star$ with a privileged rank mode and a persistent query tape |
| Theorem 6, Corollary 7 | proof complete; in-house reviews passed |
| Proposition 8, Corollary 8.1 | short derivation from [HLO24, Theorem 36]; in-house reviewed |
| Proposition 9, Remark 6.1 | proofs given; in-house reviewed; constants in the permutation bounds corrected in this write-up to $(T+1)/(2^n-T)$ and $((t+r)/(2^n-r))^r$ |
| Remark 6.2 | stated without proof; in-house reviewed in a longer form |
| Remark 6.3 | sketch |
| Relation to HMO26's proof | observation, in-house review only |

All reviews were automated and in-house. There has been no external peer review and no formal
verification. Priority is unconfirmed; our literature search covered the papers cited in Section 7 and was
not exhaustive.

## References

- **[GHL+25]** H. Goldberg, J. Hu, Z. Lu, J. Lyu, I. C. Oliveira. Synergies between complexity theory and
  nondeterministic Kolmogorov complexity. ECCC TR25-215, revision 1, 9 February 2026. Theorem 5.12 and
  Lemmas 5.13–5.17. Preprint.
- **[GHLLO26b]** H. Goldberg, J. Hu, Z. Lu, J. Lyu, I. C. Oliveira. Asymmetry and complexity of
  nondeterministic computations. Author version, 13 October 2026. Theorem 3 (restated as Theorem 66). Preprint.
- **[GKLO22]** H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira. Probabilistic Kolmogorov complexity with
  applications to average-case complexity. CCC 2022, 16:1–16:60.
- **[HILNO23]** S. Hirahara, R. Ilango, Z. Lu, M. Nanashima, I. C. Oliveira. A duality between one-way
  functions and average-case symmetry of information. STOC 2023, 1039–1050. Author version of 22 March
  2023: Theorem 1 (pp. 5–6), Eq. (6) and Theorem 7 (pp. 17–18), Lemma 23 (pp. 26–27).
- **[HLN24]** S. Hirahara, Z. Lu, M. Nanashima. Optimal coding for randomized Kolmogorov complexity and its
  applications. FOCS 2024, 369–378. arXiv:2409.12744v1: §2.1, Definitions 4.1–4.3, Theorem 4.6,
  Lemmas 4.7–4.8, Theorem 1.2.
- **[HLO24]** S. Hirahara, Z. Lu, I. C. Oliveira. One-way functions and pKt complexity. TCC 2024, 253–286.
  Author version: Definitions 10, 12, 24; Theorems 4, 16, 17, 36; Lemma 39.
- **[HLR23]** S. Hirahara, Z. Lu, H. Ren. Bounded relativization. CCC 2023, 6:1–6:45; ECCC TR23-070.
- **[HMO26]** J. Hu, Y. Manor, I. C. Oliveira. Failure of symmetry of information for randomized
  computations. STOC 2026, 1592–1603. https://doi.org/10.1145/3798129.3800867. Theorem numbering from the
  author version of 16 February 2026: Theorem 4 and footnote 4 (p. 5), §2.2, §6, Lemma 12, Remark 1.
- **[IL90]** R. Impagliazzo, L. A. Levin. No better ways to generate hard NP instances than picking
  uniformly at random. STOC 1990, 812–821.
- **[Lee06]** T. Lee. Kolmogorov complexity and formula lower bounds. PhD thesis, University of Amsterdam,
  2006. [verify]
- **[LM93]** L. Longpré, S. Mocas. Symmetry of information and one-way functions. Inf. Process. Lett.
  46(2):95–100, 1993. [verify: content]
- **[LOZ22]** Z. Lu, I. C. Oliveira, M. Zimand. Optimal coding theorems in time-bounded Kolmogorov
  complexity. ICALP 2022, 92:1–92:14.
- **[LP20]** Y. Liu, R. Pass. On one-way functions and Kolmogorov complexity. FOCS 2020, 1243–1254.
- **[LR05]** T. Lee, A. Romashchenko. Resource bounded symmetry of information revisited. Theor. Comput.
  Sci. 345(2–3):386–405, 2005. [verify: content]
- **[LW95]** L. Longpré, O. Watanabe. On symmetry of information and polynomial time invertibility. Inf.
  Comput. 121(1):14–22, 1995. [verify: content]
- **[Oli19]** I. C. Oliveira. Randomness and intractability in Kolmogorov complexity. ICALP 2019, 32:1–32:14.
