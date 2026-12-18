# Amplifying inverse-polynomial success for errorless NP circuits

Draft of 18 December 2026, version 1.1.

**Status.** Version 1.0, including the unified proof of Lemma 2, passed
two independent automated reviews. This version clarifies the error
measure and circuit model. There has been no external peer review or
formal verification. Priority is unverified.

## Abstract

Suppose every NP language has polynomial-size errorless circuits that
answer on an inverse-polynomial fraction of uniform inputs at every
sufficiently large length. The polynomial may depend on the language.
We show that, for each constant $c>0$, such circuits can answer on all
but an $n^{-c}$ fraction. This weakens the success hypothesis
$n^{-2/9+\alpha}$ of Bogdanov and Safra. We use a threshold on the
number of positive instances in a tuple. Moving a small amount of
probability from negative to positive instances makes the threshold
change from rarely true to almost always true. A hybrid argument and
finite minimax turn this change into a circuit accepting every positive
instance while keeping the fraction of all words that are false positives
small. We also show that a one-sided test for a single NP language
suffices, even with a randomized acceptance gap.

## 1. The success exponent

Write $U_n$ for the uniform distribution on $\{0,1\}^n$. A circuit for
a language $L$ is *errorless* if on every input $x$ its output belongs
to $\{L(x),\bot\}$, where $L(x)$ is the membership bit and $\bot$
denotes abstention. Success is the probability of giving an answer.
All circuit families below are nonuniform and of polynomial size.

**Theorem 1.** The following are equivalent.

1. For every $L\in\mathrm{NP}$ there are an integer $d\ge 1$ and an
   errorless circuit family for $L$ with success at least $n^{-d}$
   under $U_n$ for all sufficiently large $n$.
2. For every $L\in\mathrm{NP}$ and every integer $c\ge 1$ there is
   an errorless circuit family for $L$ with abstention probability at
   most $n^{-c}$ under $U_n$ for all sufficiently large $n$.

The second condition is $(\mathrm{NP},U)\subseteq\mathrm{AvgP}/\mathrm{poly}$
in [Bogdanov and Safra, §2.2, Definition 2 and the paragraph following Definition 4](https://eccc.weizmann.ac.il/report/2007/102/download/#page=12).
One can hardwire the truth tables at finitely many exceptional lengths.
The family in condition 2 may depend on $c$, and integer exponents
suffice for all real constants $c>0$.

[Bogdanov and Safra, §5, Theorem 18](https://eccc.weizmann.ac.il/report/2007/102/download/#page=22)
prove the implication to condition 2 with success $n^{-2/9+\alpha}$
for fixed $\alpha>0$.
[Watson, §1.2, p. 6](https://www.cs.memphis.edu/~twwtson1/papers/eha.pdf#page=6)
explains why his improved query bound leaves the exponent $2/9$ unchanged.
Theorem 1 allows arbitrarily large fixed $d$ and requires no common
exponent across languages.

The proof uses two thresholds, one for each answer. If a fraction $p$
of instances are positive, a threshold slightly above $mp$ on $m$
independent instances is rarely met. Most of the answers supplied by a
weak errorless circuit must therefore be negative. We show how to use
these answers to certify almost all negative instances of the original
language. A second threshold slightly below $mp$ gives the positive
answers. Section 4 shows how to dispense with the second threshold
by searching for witnesses.

## 2. A threshold and a change of distribution

Fix $A\subseteq\{0,1\}^n$, write $U=U_n$ and put $p=U(A)$.
A *cover* of $A$ with excess at most $\varepsilon$ is a Boolean
circuit $B$ that accepts all of $A$ and satisfies

$$
\Pr_{x\sim U}[x\notin A,\ B(x)=1]\le\varepsilon.
$$

This is a joint probability. For example, when $A$ omits a single word,
the constant-one circuit has excess $2^{-n}$ and conditional error one
on negatives.

For $1\le j\le m$ let $T_j$ be the event that at least $j$ of $m$
words belong to $A$. A test $D$ on tuples is a Boolean circuit that
may use independent uniform random bits. Let $f(z)=\Pr[D(z)=1]$ denote its acceptance probability.

**Lemma 2.** Suppose $0<\varepsilon<1$, $0<g\le 1$ and

$$
p+\frac{\varepsilon}{2}\le\frac jm\le p+\frac{3\varepsilon}{4},
\qquad e^{-m\varepsilon^2/8}\le g/4.
\tag{1}
$$

If for some $a\in[0,1]$ the test satisfies

$$
f(z)\ge a\quad(z\in T_j),
\qquad
\mathbb E_{z\sim U^m}[\mathbf 1_{z\notin T_j} f(z)]\le a-g,
\tag{2}
$$

then $A$ has a deterministic cover of excess at most $\varepsilon$
and size polynomial in $|D|,n,m,1/g$.

In particular, given an errorless circuit for $T_j$ with success at
least $g$, accept on either a positive answer or abstention. This
gives (2) with $a=1$, since every false acceptance requires abstention.

**Proof.** If $p=0$ use the empty cover. If $1-p\le\varepsilon$ use
the full cube. Otherwise let $P$ be *any* probability distribution
on $A$ and let $Q$ be a distribution on its complement satisfying
$\varepsilon Q(x)\le U(x)$ at each word. These choices form a
nonempty compact convex polytope, since $U$ conditioned on the
complement is an admissible $Q$. Set

$$
V=U+\varepsilon(P-Q).
$$

The restriction on $Q$ ensures that $V$ is a probability distribution.
There is no corresponding restriction on $P$, which can concentrate all
its mass on a single positive instance.

**The change in acceptance.** Under $U^m$ the number of positive
words has mean $mp$. Under $V^m$ its mean is $m(p+\varepsilon)$.
Hoeffding's inequality and (1) give, with $\delta=e^{-m\varepsilon^2/8}$,

$$
U^m(T_j)\le e^{-m\varepsilon^2/2}\le\delta,
\qquad V^m(T_j^c)\le\delta.
$$

Thus $\mathbb E_{U^m} f\le a-g+\delta$ and
$\mathbb E_{V^m} f\ge a(1-\delta)$. The increase is at least
$g-2\delta\ge g/2$.

Replace $U$ by $V$ in one coordinate at a time. Some replacement
increases the expectation by at least $g/(2m)$. For this coordinate
fix all other words and the coins of $D$, leaving a Boolean circuit
$t$ on one word. Averaged over these fixings with the other coordinates
distributed as in the hybrid, the increase is

$$
\varepsilon\,\mathbb E_t[\mathbb E_P t-\mathbb E_Q t].
$$

Consequently for every pair $(P,Q)$ some restriction $t$ satisfies

$$
\mathbb E_P t-\mathbb E_Q t\ge \frac{g}{2m\varepsilon}
\ge \gamma,\qquad \gamma=\frac{g}{2m}.
\tag{3}
$$

**One score for all pairs.** Take a finite game with rows given by
all restrictions of $D$ to one coordinate, including all choices
of coins, and columns given by the vertices of the polytope of
pairs. The payoff is the difference in (3). A mixture of columns
has the same payoffs as its barycenter, itself an admissible pair.
By (3) every such mixture has a row of payoff at least $\gamma$.
Finite minimax gives a distribution on rows whose mean score
$u(x)=\mathbb E_t t(x)$ satisfies
$\mathbb E_P u-\mathbb E_Q u\ge\gamma$ simultaneously for all pairs.

Sample $r=\lceil 8(n+2)\ln(2)/\gamma^2\rceil$ rows independently
and let $s$ be their empirical mean. By Hoeffding's inequality the
probability that $|s(x)-u(x)|>\gamma/4$ for *some* word $x$ is at
most $2^{n+1}e^{-r\gamma^2/8}\le 1/2$. Fix a list for which

$$
\mathbb E_P s-\mathbb E_Q s\ge\gamma/2
\quad\text{for every admissible pair.}
$$

Accept $x$ precisely when $s(x)\ge\min_{y\in A}s(y)$. If the
accepted negatives had mass at least $\varepsilon$, conditioning
$U$ on those negatives would give an admissible $Q$. Taking $P$
to be a point mass on a minimizing positive would give
$\mathbb E_P s\le\mathbb E_Q s$, a contradiction. We hardwire the
list and the integer count $r\min_{y\in A}s(y)$, which gives the
claimed size bound. $\square$

The minimax and sampling steps follow the approach of Nisan's
proof of the hard-core lemma, described in
[Vadhan and Zheng, §4, after Theorem 4.1](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/vadhan-zheng2013_chapter_auniformmin-maxtheoremwithappl-2.pdf#page=10).
Here the asymmetry between $P$ and $Q$ lets the final threshold
protect every positive word.

## 3. Two covers from one NP language

**Proof of Theorem 1.** Condition 2 immediately implies condition 1.
Assume condition 1. Fix $L\in\mathrm{NP}$ and $c\ge 1$ and put

$$
\varepsilon=\frac{1}{2n^c},\qquad m=n^{2c+3},\qquad k=2c+4.
$$

For each $n$ assign the thresholds $1\le j\le m$ to lengths

$$
N=n^k+j.
$$

These intervals are disjoint since $(n+1)^k-n^k>m$, and $N\ge nm$.
Define one language at these lengths by testing whether at least $j$
of the first $m$ disjoint $n$-bit blocks are in $L$. Ignore the
suffix and reject at all other lengths. The length determines $n,j$
in polynomial time. Certificates give $j$ distinct positions and
a witness for each, so this language belongs to NP.

Condition 1 now supplies a circuit family and a single exponent $d$
for the entire language. Since $N\le 2n^k$, at every sufficiently
large $n$ all $m$ circuits have success at least
$g=(2n^k)^{-d}$. We may choose the threshold after obtaining this
guarantee. Also $m\varepsilon^2=n^3/4$, so the tail bound in (1)
holds eventually for every fixed $d$.

Write $A=L\cap\{0,1\}^n$ and $p=U_n(A)$. To cover $A$, use the
full cube if $1-p\le\varepsilon$. Otherwise take

$$
j=\lceil m(p+\varepsilon/2)\rceil.
$$

This lies in $[1,m]$ and satisfies (1) for large $n$, since
$1/m\le\varepsilon/4$. Fix a suffix preserving success at least
$g$ by averaging. Every fixing preserves errorlessness. Lemma 2
now gives the first cover. Choosing $j$ uses the density $p$ as
nonuniform information.

To cover $A^c$, use the full cube if $p\le\varepsilon$. Otherwise
take $j'=\lceil m(1-p+\varepsilon/2)\rceil$. The event of at least
$j'$ words in $A^c$ is the complement of the event of at least
$m-j'+1$ words in $A$. At the length for this latter threshold
flip the two answers and keep abstentions. Fix the suffix as before
and apply Lemma 2 to $A^c$. This use of the second circuit requires
only the NP language already constructed.

Outside the first cover answer zero. Outside the second answer one.
These rules are consistent, since the covers together contain the
cube. Abstain on their intersection, whose mass is at most the sum
of the excesses, $2\varepsilon=n^{-c}$. $\square$

The proof needs success at the selected lengths for each sufficiently
large $n$. It also chooses the restrictions and the final count
threshold nonuniformly. The uniform question for distributional NP in
[Hirahara, Open Question 1.2](https://eccc.weizmann.ac.il/report/2020/143/download/#page=5)
is outside this argument.

## 4. One-sided tests for a single language

A randomized Boolean circuit family has a *one-sided gap* for $L$ if
there are an integer $d\ge 1$ and numbers $a_n\in[0,1]$ such that,
for all sufficiently large $n$,

$$
\begin{aligned}
\Pr_r[D_n(x,r)=1]&\ge a_n
     &&\text{for every }x\in L\cap\{0,1\}^n,\\
\Pr_{x\sim U_n,r}[x\notin L,\ D_n(x,r)=1]&\le a_n-n^{-d}.
\end{aligned}
\tag{4}
$$

The coins $r$ are independent of $x$. The bound $a_n$ may vary
arbitrarily with $n$. In the deterministic case with $a_n=1$, (4)
says that the circuit accepts all positives and is correct on at least
an $n^{-d}$ fraction of **all** inputs. Thus the all-accepting circuit
already works at lengths where the positive density is at least $n^{-d}$.

**Theorem 3.** There is a fixed language $H\in\mathrm{NP}$ for which
each of the following is equivalent to the conditions of Theorem 1.

1. Every language in NP has a circuit family with a one-sided gap.
2. $H$ has a circuit family with a one-sided gap.

Either condition may require deterministic circuits with $a_n=1$.

For comparison, [Hirahara, Theorem 1.10 and the definition above it](https://eccc.weizmann.ac.il/report/2021/058/download/#page=9)
uses the same deterministic success convention after complementing the
language and output bit. His hypothesis concerns uniform algorithms for
coNP under both the uniform distribution and the point mass at $1^n$,
and his conclusion concerns distributional UP.

**Proof.** Given the second condition of Theorem 1, accept on
abstention. The resulting deterministic circuit accepts all positives,
and its probability of a false acceptance is at most the abstention
probability. Taking $c=1$ suffices. Thus it remains to obtain errorless
circuits of arbitrary polynomial precision from (4) for $H$ alone.

### 4.1. Encoding the threshold in the length

Write each length $N\ge 1$ uniquely as $2^b(2z+1)$. Require the
binary representation of $z$ to consist of a leading one followed
by a tuple $(e,n,m,j,t)$, where $e$ is a verifier program and the
remaining fields are binary integers. Encode each data bit twice
and end each field with $01$, parsing in pairs. Require
$n,m,t\ge 1$, $1\le j\le m$, $nm\le N$ and $t\le N$. Reject
malformed descriptions and the empty input.

Call a block $x$ of $n$ bits positive if $e$ accepts $(x,y)$
within $t$ simulated steps for some $y\in\{0,1\}^t$. The language
$H$ requires at least $j$ positive blocks among the first $m$
disjoint blocks and ignores the remaining bits. Bounded universal
simulation takes polynomial time in $N$ per witness, and $m\le N$.
Thus $H\in\mathrm{NP}$.

Fix any $L\in\mathrm{NP}$. Choose a verifier $e$ and a polynomial
$t=t(n)$ realizing $L$, allowing the verifier to ignore extra witness
bits. For each integer $c\ge 1$ set $\varepsilon=n^{-c}$ and
$m=n^{2c+3}$. As in Section 3, for $p=U_n(L)$ and
$1-p>\varepsilon$ choose $j=\lceil m(p+\varepsilon/2)\rceil$.
Take the smallest $b$ that makes $N$ large enough for $nm$ and $t$.
The tuple uses $O(\log n)$ bits, so $n\le N\le n^{O(1)}$ for large
$n$. When $1-p\le\varepsilon$ use the full cover directly.

At the chosen length, average the test for $H$ over a fresh uniform
suffix as well as its own coins. This gives a randomized test on
tuples satisfying (2) with $a=a_N$ and $g=N^{-d}$, since each true
tuple is positive for every suffix and a uniform tuple with a uniform
suffix has law $U_N$. Condition (1) holds eventually since
$m\varepsilon^2=n^3$. Lemma 2 gives a deterministic cover for $L$
of excess at most $n^{-c}$. We have proved this for every NP language
and every fixed $c$.

### 4.2. Recovering the positive answers

The cover of $L$ certifies negative answers outside it. To certify
positive answers, we use the search-to-decision reduction of Ben-David,
Chor, Goldreich and Luby as presented in
[Bogdanov and Trevisan, §4.2, Theorem 26](https://arxiv.org/pdf/cs/0606037v3#page=37).
We give the details for circuits because the error bound from Section 4.1
is averaged over the whole input.

Fix a verifier for $L$ with witness length $w=w(n)\ge 1$, polynomially
bounded and computable in polynomial time. Define an auxiliary NP
language on records $(x,h,i,j)$ asking whether some valid witness $y$
has $y_i=1$ and the first $j$ bits of $h(y)$ zero. Here $x$ has
length $n$, $1\le i\le w$, $1\le j\le w+1$, and

$$
h(y)=My+v\quad\text{over }\mathbb F_2,
\qquad M\in\mathbb F_2^{(w+1)\times w},\quad v\in\mathbb F_2^{w+1}.
$$

Include all entries of $M,v$. Encode $i-1,j-1$ in the minimum
fixed widths and reject unused codes. Pad the record with ignored
bits to length $(n+2)^k$ for a fixed integer $k$ large enough to fit
the fields. Recover $n$ by exact root extraction and reject at other
lengths. A uniform record gives uniform independent data fields before
checking the index ranges.

For any fixed integer $B\ge 1$, Section 4.1 gives a cover of this
language with excess at most $n^{-B}$ at these lengths. Fixing a
valid pair $i,j$ increases the error bound by at most $4w(w+1)$,
the reciprocal of a lower bound on the probability of this pair.
The remaining average is over $x,h$ and the padding.

For a positive $x$ with $K$ witnesses, some $j\in\{1,\ldots,w+1\}$
satisfies $1/4<K/2^j\le 1/2$. Write $Z$ for the number of witnesses
whose hashes start with $j$ zeros. For distinct $y,y'$ the difference
$M(y-y')$ is uniform and the independent translation makes $h(y)$
uniform independently of the difference. By pairwise independence,

$$
\Pr[Z=1]\ge\mathbb E[Z-Z(Z-1)]
=\frac{K}{2^j}-\frac{K(K-1)}{4^j}\ge\frac18.
$$

Try $n$ independent hashes. For each hash and every $j$, assemble a
candidate from the $w$ answers of the cover, with fresh uniform padding
for each query. Check every candidate with the verifier. If a hash
isolates a witness and the corresponding queries are correct, those
answers spell out the witness. Verification prevents false positive
answers on every input.

The joint probability of a positive input and a failed search is at most

$$
(7/8)^n+4n w^2(w+1)^2 n^{-B}.
$$

The first term bounds the probability of missing isolation on a
positive input. The second sums the unconditional query error bounds
over all $nw(w+1)$ queries, avoiding any conditioning on isolation.
Choose $B$ large enough that the sum is at most $n^{-c}/2$ eventually.
Fix the hashes and padding by averaging. The resulting deterministic
polynomial-size circuit misses a set of positive inputs of $U_n$-mass
at most $n^{-c}/2$.

Answer one on a verified witness and zero outside the cover of $L$
from Section 4.1 at precision $n^{-(c+1)}$. Otherwise abstain. The
abstention probability is at most $n^{-c}/2+n^{-(c+1)}\le n^{-c}$
for all sufficiently large $n$. This proves Theorem 3. $\square$

## References

- A. Bogdanov and M. Safra,
  [Hardness amplification for errorless heuristics](https://eccc.weizmann.ac.il/report/2007/102/download/),
  FOCS 2007, 418–426. Numbering follows ECCC TR07-102, 9 October 2007.
- A. Bogdanov and L. Trevisan,
  [Average-case complexity](https://arxiv.org/abs/cs/0606037v3),
  *Foundations and Trends in Theoretical Computer Science* **2**(1) (2006), 1–106.
  Numbering follows the August 2021 revision.
- S. Hirahara,
  [Characterizing average-case complexity of PH by worst-case meta-complexity](https://eccc.weizmann.ac.il/report/2020/143/download/),
  FOCS 2020, 50–60. Numbering follows ECCC TR20-143, 16 September 2020.
- S. Hirahara,
  [Average-case hardness of NP from exponential worst-case hardness assumptions](https://eccc.weizmann.ac.il/report/2021/058/download/),
  STOC 2021, 292–302. Numbering follows ECCC TR21-058, 21 April 2021.
- S. Vadhan and C. J. Zheng,
  [A uniform min-max theorem with applications in cryptography](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/vadhan-zheng2013_chapter_auniformmin-maxtheoremwithappl-2.pdf),
  CRYPTO 2013, Part I, LNCS **8042**, 93–110.
- T. Watson,
  [Query complexity in errorless hardness amplification](https://doi.org/10.1007/s00037-015-0117-4),
  *Computational Complexity* **24** (2015), 823–850.
  Page references follow the author's manuscript of 23 June 2013.
