# A proposed oracle counterexample to Hirahara and Nanashima’s Conjecture 5

Draft of 19 December 2026, version 0.2.

**Status.** This draft was developed with substantial AI assistance.
Two independent automated reviewers checked the underlying argument.
Two others checked version 0.1 of this manuscript. This revision
clarifies the clocks and credits the earlier path argument.
There has been no external peer review or formal verification.
Priority is unverified.

## Abstract

We propose a Boolean oracle relative to which every NP language has
a deterministic heuristic scheme for every polynomial-time samplable
input distribution, yet some language in $\mathrm{UP}\cap\mathrm{coUP}$
lies outside randomized time $2^{n/200}$. The oracle stores predictions
for bounded computations. To set the predictions, we maximize the sum
of acceptance probabilities over a finite collection of experiments.
We then leave enough oracle entries undecided to defeat a randomized
algorithm on a worst-case input. Preserving most accepting paths bounds
the loss of positive examples. The maximization bounds the gain of new
positive examples by that same loss.

## 1. The question

[Hirahara and Nanashima, CCC 2022, Conjecture 5, p. 25:11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.25/LIPIcs.CCC.2022.25.pdf#page=11)
ask whether the following holds for every oracle $A$.

$$
\mathrm{DistNP}^A\subseteq\mathrm{HeurP}^A
\quad\Longrightarrow\quad
\mathrm{UP}^A\subseteq\mathrm{BPTIME}^A[2^{O(n/\log n)}].
$$

**Theorem (proposed).** There is one Boolean oracle $A$ satisfying
the premise and a language $L\in\mathrm{UP}^A\cap\mathrm{coUP}^A$
such that $L\notin\mathrm{BPTIME}^A[2^{n/200}]$.

For every constant $C$, eventually $Cn/\log n<n/200$. Thus the
same oracle and language would refute the conjecture for every
choice of the hidden constant.

We spell out the premise. Fix an NP oracle machine $M$ and a
polynomial-time oracle sampler $G$ generating $m$-bit strings on
input $1^m$. For this pair there must be one deterministic oracle
algorithm $H$ running in time polynomial in $m+p$ such that, for
every positive integer $p$ and every $m$,

$$
\Pr_{x\leftarrow G^A(1^m)}
  [H^A(x,1^p)\ne M^A(x)]\le 1/p.
$$

Here $M^A(x)$ denotes the existence of an accepting path. Both
machines have polynomial clocks and may query the same oracle as
$H$. The sampler’s random bits are private to the sampler. The
solver can make mistakes. We may hardwire the answer at length zero.

This follows the convention in [Hirahara and Nanashima, §3.1 and
the proof of Theorem 15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.25/LIPIcs.CCC.2022.25.pdf#page=11).
[Nanashima’s dissertation, §2.2, p. 15](https://isct.repo.nii.ac.jp/record/2002219/files/1697074711702.pdf#page=22)
explicitly uses unary reciprocal accuracy and [p. 243](https://isct.repo.nii.ac.jp/record/2002219/files/1697074711702.pdf#page=250)
repeats the conjecture. For error $\varepsilon$ given as a binary
fraction, use $p=2^k$ where $k$ is the first nonzero fractional
position. Then $1/p\le\varepsilon$ and $p\le 2/\varepsilon$, as
required by the polynomial dependence on reciprocal error in
[Bogdanov and Trevisan, §2.2, following Definition 11](https://www.ias.edu/sites/default/files/math/csdm/05-06/abogdanov_average_case_complexity.pdf#page=22).

## 2. Rows and tables

Use the usual oracle machine model in which writing a query of
length $\ell$ costs at least $\ell$ steps. For every nonempty string
$u$ of length $n$ the **row** indexed by $u$ consists of the queries

$$
0\,u\,c\,y,\qquad c\in\{0,1\},\quad y\in\{0,1\}^n.
$$

Exactly one entry in each row equals one. Set $L(u)$ equal to its
bit $c$ and reject the empty string. Guessing $y$ and querying the
entry with $c=1$ recognizes $L$ unambiguously. The same procedure
with $c=0$ recognizes its complement on nonempty inputs.

Choose a sufficiently large integer $n_1$ and put $n_{i+1}=2^{n_i}$.
Only at these selected lengths may the unique pair differ from
$(0,0^n)$. At each selected length we will eventually choose one
row to defeat a randomized machine. The other rows give us freedom
to choose predictions.

The **tables** use queries beginning with one. Process scales
$s=1,2,4,8,\ldots$ in increasing order. At scale $s$ set $T=2^s$.
The table at query length $16T$ takes as fields

* descriptions of $G$ and $M$ of at most $s$ bits each,
* an integer $1\le m\le T$, and
* an $m$-bit string $x$.

Use unary length delimiters for the descriptions, unary $m$ with
a terminator, and zero padding. All fields fit. Malformed queries
and the empty query return zero. At this scale, cut both machines
off at $T$ steps. Give $G$ a tape of $T$ fair bits and use $0^m$
on timeout or invalid output. Reject timed-out branches of $M$.
The machines cannot reach the current or any later table. Once
written, each table entry is a permanent oracle bit.

A selected length $n$ is **active** when $n\le T$ and $s\le n/100$.
The first scale covering $n$ has $s<2\log_2 n$ for large $n$, so
this interval is nonempty. Before activation no computation at
an earlier scale could query its rows. During activation
$T\le 2^{n/100}<n_{i+1}$ for $n=n_i$. Thus at most one length is
active. We fix all its rows immediately after the last active
table. If no length is active, all reachable rows are fixed and
we store the exact acceptance bits of $M$.

## 3. Preserving predictions under all later choices

At the start of activation all $2^n$ rows are free. Each can still
take any one pair. Consider one active scale and all completions
$D$ of the remaining free rows, keeping every earlier table fixed.
All computations below are determined by $D$ and the already fixed
bits.

For a triple $i=(G,M,m)$ and a tape $z$, let $X_D(i,z)$ be the
sample and let $F_D(i,z)$ indicate whether $M$ accepts that sample
under $D$. Choose a completion $D_0$ maximizing

$$
\sum_i \mathbb{E}_z F_D(i,z).
$$

This is a finite optimization. For every table input $(G,M,m,x)$
store $M$’s acceptance bit under $D_0$, including at strings $x$
outside the support of the sampler.

**Reservation lemma.** We can keep a fraction $2^{-8s}$ of the
currently free rows free and fix the rest according to $D_0$ so
that every later completion gives prediction error at most $1/T$
for each triple at this scale.

**Proof.** For every $i,z$ record the sampler computation under
$D_0$ and, on acceptance, one accepting computation on its output.
Count every row queried, even when the reply is zero. The two paths
together touch at most $2T$ rows.

Choose a uniformly random subset of the free rows of the stated
size. The number retained is an integer at least one. Indeed, the
sum of the exponents $8s'$ spent during this activation through
the current scale is less than $16s\le 0.16n$, starting from $2^n$
rows.

For each triple take the probability over $z$ that a recorded path
touches the retained subset. The expected sum of these probabilities
is at most

$$
\delta=2^{3s+3}\cdot 2^{s+1}\cdot 2^{-8s}=2^{4-4s},
$$

since there are at most $2^{3s+3}$ triples. Fix a subset attaining
this bound. All other free rows take their values from $D_0$.

Let $D$ now be any later completion. Give each triple weight one
and its tapes uniform probability. Write $a$ for the total mass
where $F$ changes from one to zero and $b$ for the reverse change.
If the recorded paths avoid the retained rows, their transcripts
remain unchanged, even for adaptive queries. In particular an
acceptance persists. Hence $a\le\delta$. The new objective minus
the old one is $b-a$, so maximality gives $b\le a$. The total mass
of disagreement is at most $2\delta$.

The solver looks up the table on $X_D$, whereas the old objective
used $X_{D_0}$. These samples agree whenever the recorded sampler
path avoids the retained rows. The additional mass of disagreement
is at most $\delta$. Thus the error for each triple is at most
$3\delta\le 2^{-s}$, since every active scale has $s\ge 2$.
This compares the table directly with any final completion. No
errors from subsequent stages need to be added. $\square$

For the solver for a fixed pair, include fixed polynomial
clocks in the descriptions of $G,M$. Choose the first scale at
which $s$ covers both description lengths and $T$ covers fixed polynomial
upper bounds on both running times, $m$ and $p$. Consecutive values of $T$ square,
so this $T$ is polynomially bounded in $m+p$ with constants
depending on the pair. Return the answer to one padded table
query. The solver need not perform the maximization or know the
selected lengths. This proves the premise of the conjecture.

## 4. Defeating randomized machines

Enumerate all probabilistic oracle machines with infinite repetition,
assigning one occurrence to each selected length. Immediately after
writing the last active table for $n$, choose a still free row $u$,
and set the other free rows to their default values. Put
$t=2^{\lfloor n/100\rfloor}$. The next scale has $s>n/100$, so
its table, all later tables and all later selected rows are beyond
the reach of a $t$-step computation.

Simulate the assigned machine on $u$ for $t$ steps, treating timeout
as rejection and answering zero throughout row $u$. This temporary
all-zero row is used only for the simulation. Choose $c$ so that
the simulated output equals $c$ with probability at most $1/2$.
For this fixed $c$ the average over uniform $y$ of the probability
of querying $0\,u\,c\,y$ is at most $t/2^n$. Choose a $y$ attaining
at most this average. Make its entry the unique one in the row.

Run the real machine on the same random tape. Its computation
agrees with the simulation until it queries the changed entry.
The probability of giving the correct answer within the clock
is therefore at most

$$
\frac12+\frac{t}{2^n}<\frac23.
$$

The row now satisfies the required rule. The reservation lemma
continues to apply to every earlier table. This completes the
construction.

Any machine running in time $O(2^{n/200})$ on the resulting
oracle fits the cutoff at all sufficiently large selected lengths.
It fails on at least one input at each such length assigned to it.
This proves the theorem. $\square$

## 5. Comparison with earlier results

The use of successive prediction tables follows the layered oracle
approach of [Impagliazzo, CCC 2011, §1.3 and Theorems 1 and 3](https://www.ias.edu/sites/default/files/math/csdm/10-11/rimpagliazzo_relativized_separation_of_worst_case_complexity.pdf).
Preserving an accepting path while leaving some rows free parallels
the reverse step in [Hirahara and Nanashima, CCC 2022, §2,
p. 25:10 and Lemma 16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.25/LIPIcs.CCC.2022.25.pdf#page=10).
Here we choose paths under a total completion maximizing the sum
of acceptance probabilities. This bounds new acceptances under
every later completion.

[Hirahara and Nanashima, FOCS 2021, Theorem 3 in TR21-161](https://eccc.weizmann.ac.il/report/2021/161/download/#page=3)
give stronger errorless average-case guarantees. Their first
statement gives a randomized lower bound below the $n/\log n$
exponent scale. In the second, for each fixed $a>0$ and hierarchy
level, the oracle can depend on $a$ for the lower bound against
time $2^{an/\log n}$. Conjecture 5 requires a single oracle and
language defeating every constant $a$ to give a counterexample.

[Hirahara, STOC 2021, Theorem 1.6(1), §1.3 and footnote 9 in the full report](https://eccc.weizmann.ac.il/report/2021/058/download/#page=7)
uses an errorless average-case premise for a deterministic
worst-case upper bound. Our proof supplies no way for the solver
to tell when it should abstain. The proposed counterexample
concerns the universal oracle statement. The construction gives no
conclusion about the implication without oracles.
