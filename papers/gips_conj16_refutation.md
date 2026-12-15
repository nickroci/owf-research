# Sublinear sensitivity at every dense point of a properly coloured Boolean cube

Draft of 15 December 2026.

**Status.** This draft proposes a counterexample to Conjecture 16 of Goldwasser,
Impagliazzo, Pitassi and Santhanam (CCC 2021). This text and its underlying proof passed
independent automated adversarial and fresh reviews. It has had no peer review or formal verification.
Priority is unconfirmed. We welcome scrutiny, especially of the packing argument in §4.

## Abstract

A proper colouring assigns to each nonzero binary string the index of one of its ones.
Can every such rule be made to change its answer under a linear number of individual
bit flips at some input with a constant fraction of ones? We construct, in every
sufficiently large dimension $m$, a rule with sensitivity $O(m^{7/8}\log^2 m)$
at **every** input of weight at least $4m/\log m$. This contradicts GIPS Conjecture 16
as stated. The same rule works simultaneously for all fixed positive densities
once the dimension is large enough.

We arrange the coordinates on a circle and test the density of zeros in intervals
behind each position. A sparse set of samples suffices for all inputs if we allow a
small exceptional set of positions that can depend on the input. When no test
finds a one, we use a failed density test near the end of each long run of zeros
to bound how many flips could make a test succeed. Bisection then finds an actual
one even when the initial tests find none.

## 1. Statement and scope

Write $[m]=\{0,\ldots,m-1\}$ and identify a string with its support $X\subseteq[m]$.
A proper colouring is a function $c$ on all nonempty supports with $c(X)\in X$.
Its sensitivity at $X$ is the number of coordinates $i$ for which toggling membership
of $i$ leaves a nonempty support with a different colour. We count flips even when
the resulting support falls below the weight threshold.

**Theorem 1.** For every sufficiently large $m$ there is a proper colouring $c_m$ such that

$$
\max_{|X|\ge 4m/\log m} s(c_m,X) = O(m^{7/8}\log^2 m).
$$

All logarithms are natural unless a base is indicated. For any fixed $\alpha,\delta>0$
we eventually have $4/\log m<\alpha$ and the bound in Theorem 1 is below $\delta m$.
Thus no such pair of constants works as a universal lower bound.

[Goldwasser et al., §5.1, Definition 13 and Conjecture 16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.36/LIPIcs.CCC.2021.36.pdf#page=11)
write $\Omega(n)$ for the sensitivity of a point on the $m$-cube.
Their [§1.2, p. 36:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.36/LIPIcs.CCC.2021.36.pdf#page=4)
asks for a constant fraction of the point's neighbours to have a different colour.
This fixes the linear scale as the dimension $m$.

The distinction between single bits and blocks matters here.
[Chattopadhyay, Dahiya and Mahajan, p. 34:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol272-mfcs2023/LIPIcs.MFCS.2023.34/LIPIcs.MFCS.2023.34.pdf#page=2)
describe the conjecture in terms of block sensitivity. Our result concerns ordinary
sensitivity as defined in [GIPS, §2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.36/LIPIcs.CCC.2021.36.pdf#page=6).
It leaves open the linear block-sensitivity question and the linear lower bound
for pseudo-deterministic FIND1. A closed neighbourhood has at most $1+s(c,X)$
colours, so Theorem 1 also rules out Conjecture 17. A [companion draft](gips_conj17_refutation.md)
gives a sharper bound for the number of colours.

## 2. A test on the zeros

We first work in dimension $n$. Write $H=[n]\setminus X$ for the **holes**, or
zeros. A **restoration** deletes one element of $H$, turning a zero into a one.
We first control restorations alone. In §6 we group coordinates to control both
directions.

The intermediate object is a bit $g(H)$. A value of one on a proper subset will
give us a present coordinate. A zero need not identify any coordinate at all.
The key requirement is that few restorations change the bit, even far outside
the density range where we ultimately need a colouring.

Fix sufficiently large $n$ and put

$$
\varepsilon=n^{-1/7},\qquad u=\lceil n^{3/7}\rceil,\qquad
w=4u,\qquad b=\lceil 8n^{6/7}\rceil,\qquad
\theta=1-\frac1{\log n}.
$$

Use cyclic order modulo $n$. An interval $[a,r)$ consists of the integers from
$a$ through $r-1$ reduced modulo $n$. We use integer lifts when comparing endpoints.

At each centre $i$ consider the backward intervals

$$
A_i(\ell)=[i-w-\ell,i-w),\qquad 1\le\ell\le n-2w.
$$

The test at $i$ **triggers** if both of the following hold.

1. All $w$ positions in $[i-w,i)$ are holes.
2. At every length $\ell$, the estimated hole density in $A_i(\ell)$ is at least $\theta$.

The test's **heads** are the $w$ positions in $[i,i+w)$. They are disjoint from
all positions read by the test. The estimates in §3 are increasing in the set
of holes. Consequently a restoration cannot create a trigger.

For $H\ne[n]$ define $g(H)=1$ if some triggered test has a present head.
Otherwise put $g(H)=0$ and call $H$ **closed**. In a closed set, a trigger at $i$
implies that the entire interval $[i-w,i+w)$ consists of holes.
Set $g([n])=1$ by convention. We use this artificial endpoint only to find a
change of value in §5.

## 3. Fixing one sample table for all inputs

**Lemma 2.** There exist estimates with the following properties.

- All estimates at one centre together read $O(n^{6/7}\log n)$ positions.
- Each estimate is nondecreasing in $H$ and equals one on an all-hole interval.
- For every $H$, fewer than $u$ centres have any estimate that differs from the
  true density by more than $\varepsilon$.

**Proof.** For each centre and each length $L$ that is a power of two up to
$n-2w$, and also for $L=n-2w$, draw $b$ independent uniform samples with
replacement from $A_i(L)$. Use independent batches for distinct pairs $(i,L)$.

For each $\ell$ take the least available $L\ge\ell$. Then $L/\ell\le2$.
Let $Z$ count the draws in this batch that lie in $A_i(\ell)\setminus H$.
Estimate the hole density by

$$
\widehat d_i(\ell)=1-\frac{L}{\ell}\frac{Z}{b}.
$$

The denominator is the size of the entire batch. This estimate has the desired
monotonicity and is exactly one whenever the interval consists of holes.
It is unbiased since each draw hits any given position of $A_i(\ell)$ with
probability $1/L$. Reusing a batch for every length assigned to it gives the
read bound.

For fixed $H,i,\ell$, the estimate is the average of $b$ independent random
variables in an interval of length at most two. Its probability of error greater
than $\varepsilon$ is at most $2\exp(-b\varepsilon^2/2)$. For completeness, the
log moment generating function of a centred variable in an interval of length
two has value and derivative zero at the origin. Its second derivative is the
variance under exponential tilting, at most one by taking squared deviations
from the midpoint. The log moment generating function is therefore at most
$t^2/2$. Multiplying the moment bounds and applying Markov's inequality at
$t=\varepsilon$ to the sum and its negative gives the stated estimate.

Call a centre **bad** for $H$ if any of its estimates has error greater than
$\varepsilon$. A union bound over lengths gives probability at most
$2n\exp(-b\varepsilon^2/2)$ for each centre. For this fixed $H$, badness events
are independent across centres, even when their intervals overlap. The probability
that *some* $H$ has at least $u$ bad centres is at most

$$
2^n\binom nu\bigl(2n\exp(-b\varepsilon^2/2)\bigr)^u=o(1),
$$

since $ub\varepsilon^2/2\ge4n$ and $u\log n=o(n)$. Fix a successful table for the
rest of the proof. The set of bad centres may vary with $H$. All subsequent
choices are deterministic. $\square$

## 4. How many restorations can change the bit?

**Lemma 3.** At every $H\subseteq[n]$, at most $O(n^{6/7}\log n)$ restorations
change $g(H)$.

**Proof.** At the full set every restoration leaves a one. Indeed, if $r$ is
the unique present point, the test at $r$ reads only holes and has $r$ as a head.
At any other one, fix a triggered test and a present head. The head stays present
under restorations, so only a position read by that test could change the bit.
Lemma 2 and the $w$ preceding positions give the bound.

Now let $H$ be closed. Only the restoration of a head of an already triggered test
can change the bit. Bad centres contribute at most $uw=O(n^{6/7})$ heads.
Let $Y$ be the union of the head intervals of all good triggers. We will prove

$$
|Y|=O(\varepsilon n\log n).
$$

The key is to compare two density requirements. At a good trigger, *every*
backward interval has density at least $\rho=\theta-\varepsilon$. Near the
end of a run of holes, closure forces a good test to fail on *some* backward
interval. Within that interval each well-separated trigger contributes an
all-hole segment, while the gaps between these segments still have density
at least $\rho$. There is little room for the extra holes.

### 4.1 Finding a failed interval

Take any maximal run $[a,r)$ of holes containing a good trigger. Since $H$
is proper, $r$ is present. The run has length at least $2w$. Let $i$ be the
last good trigger in the run. Thus $a+w\le i\le r-w$.

Among the $u+1$ centres from $r-u$ through $r$ choose a good $j$. The $w$
positions before $j$ are holes, and $r$ is among its heads. By closure the
test at $j$ fails. Some interval

$$
I=[l,e),\qquad e=j-w,\qquad |I|\le n-2w
$$

therefore has true density less than $\theta+\varepsilon$. In these lifted
coordinates $l<a$, since an all-hole interval would pass. Extend $I$ to
$J=[l,r)$. Its length is at most $n-2w+w+u<n$.

### 4.2 Packing inside the failed interval

The final segment $[i-w,e)$ of $I$ lies in the run and has length at least
$w-u$, since $j\ge r-u$ and $i\le r-w$. Starting with $i$, repeatedly choose
the greatest good trigger centre $z$ which is at least $l+w$ and at most the
previous chosen centre minus $w$. Stop when no such centre exists.

Each additional centre contributes the all-hole segment $[z-w,z)$. These
segments and the final segment are disjoint in $I$. Every nonempty gap,
including the initial gap from $l$, ends at a chosen centre minus $w$.
Its length is at most $|I|\le n-2w$, so it is one of that centre's backward
intervals and has density at least $\rho$.

If there are $q$ chosen centres including $i$, counting the holes in $I$ gives

$$
\rho |I|+(1-\rho)q(w-u)\le |H\cap I|<(\theta+\varepsilon)|I|.
$$

Since $1-\rho\ge 1/\log n$ and $w-u=3w/4$, we obtain

$$
qw\le \tfrac83\varepsilon |I|\log n. \tag{1}
$$

This bounds all good heads in $J$, including those from other runs. Indeed,
each good trigger centre in $[l+w,i]$ lies less than $w$ steps from a chosen
centre by the greedy rule. The corresponding heads are covered by intervals
of total length at most $3qw$. There are no good triggers in $(i,r)$.
For each head in $J$, lift its centre to the position between zero and $w-1$
steps behind that head. A centre to the left of $l+w$ can contribute only to
the first $2w$ positions of $J$. Thus, using $q\ge1$,

$$
|Y\cap J|\le 3qw+2w\le 5qw=O(\varepsilon |I|\log n). \tag{2}
$$

### 4.3 Summing on the circle

Each good trigger and its heads lie in the same run, so the arcs $J$ cover $Y$.
Retain an inclusion-minimal subcover. No point lies in three retained arcs.
Otherwise lift those three arcs about a common point to intervals on the line.
The interval extending furthest left and the one extending furthest right
cover all three between them, making at least one redundant after projection
back to the circle. The retained lengths therefore sum to at most $2n$.
Summing (2) proves the bound on $Y$ and hence the lemma. $\square$

## 5. Turning the bit into a choice

**Lemma 4.** There is a choice rule on all nonempty supports on $n$ points with
at most $O(n^{6/7}\log^2 n)$ answer-changing restorations at every support
of size at least $2n/\log n$.

**Proof.** At the stated weights we have $|H|\le(1-2/\log n)n$. At every
centre the longest backward interval has true density at most

$$
\frac{(1-2/\log n)n}{n-2w}<\theta-\varepsilon
$$

for all large $n$, since $w/n$ and $\varepsilon$ are $o(1/\log n)$. Only bad
centres can trigger. Altogether their tests have at most $uw$ distinct heads.

If $g(H)=1$, select the head of the first witnessing pair (trigger, present
head) in a fixed order. A restoration can destroy this witness only by touching
one of the $O(n^{6/7}\log n)$ positions read by its test. It can create an
earlier witness only by restoring a head of an already triggered test, which
costs at most $uw$ additional positions.

If $g(H)=0$, consider the sequence

$$
f_H(t)=g(H\cup[0,t)),\qquad t=0,\ldots,n.
$$

Its endpoints have values zero and one. Bisect, keeping an interval whose
left endpoint has value zero and right endpoint has value one. Use the lower
midpoint whenever rounding is needed. This works even if the sequence
changes direction many times. When the endpoints are consecutive, say
$t,t+1$, return $t$. If $t$ belonged to $H$, the two arguments of $g$ would
be identical. Thus $t$ is a present point of the original input.

If a restoration changes the answer, there must be a first differing bit on
the original search transcript, including the initial test of $g(H)$. For a
query at $t$, a restoration inside $[0,t)$ has no effect. Every other restoration
deletes a single hole from the queried set. Lemma 3 applies to this set
regardless of its size. Summing over $O(\log n)$ evaluations of $g$ proves the
bound. Evaluating $g$ itself may require many input bits.
At lighter nonempty supports choose the least present point. Restorations
from the stated range stay in that range. $\square$

## 6. Full sensitivity in every dimension

**Proof of Theorem 1.** Given $m$, set $n=\lfloor m^{7/8}\rfloor$ and partition
the $m$ coordinates into $n$ groups of sizes $\lfloor m/n\rfloor$ or
$B=\lceil m/n\rceil$. Project the support to the set of nonempty groups.
Apply Lemma 4 to choose a group, then return its first present coordinate
in a fixed order. This is a proper colouring on all nonzero inputs.

At weight at least $4m/\log m$, the number of nonempty groups is at least

$$
\frac{4m}{B\log m}\ge \frac{2n}{\log n}
$$

for large $m$, since $Bn/m\to1$ and $\log n/\log m\to7/8$.
A flip can change the answer in three ways.

- A group becomes nonempty and changes the projected answer. Each changing
  restoration of Lemma 4 costs at most $B$ flips.
- A group becomes empty. At most $n$ coordinates can do this, one per group with
  exactly one present point, even if the projected support leaves the range of Lemma 4.
- The projected support stays the same and the chosen coordinate within the
  winning group changes. This costs at most $B$ flips.

Consequently the full sensitivity is at most

$$
n+B\bigl(1+O(n^{6/7}\log^2 n)\bigr)=O(m^{7/8}\log^2 m).
$$

The table in Lemma 2 is chosen once for each dimension, before any input is
specified. No randomness is used to evaluate the colouring. $\square$

## References

- **[GIPS]** Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi and Rahul Santhanam.
  [On the Pseudo-Deterministic Query Complexity of NP Search Problems](https://doi.org/10.4230/LIPIcs.CCC.2021.36).
  CCC 2021, LIPIcs 200, article 36, §§1.2, 2 and 5.1.
- **[CDM]** Arkadev Chattopadhyay, Yogesh Dahiya and Meena Mahajan.
  [Query Complexity of Search Problems](https://doi.org/10.4230/LIPIcs.MFCS.2023.34).
  MFCS 2023, LIPIcs 272, article 34, p. 34:2.
