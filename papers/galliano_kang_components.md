# A counterexample to Galliano and Kang’s conjecture on components in the Boolean lattice

Draft of 18 December 2026, version 1.1.

**Status.** The arguments and the manuscript have undergone independent automated
adversarial and fresh reviews. There has been no external peer review or formal
verification. Priority is unverified.

## Abstract

Partition a 21-element set into seven triples. The subsets containing exactly
one whole triple form a family of size $823{,}543$ whose comparability graph
has seven components of size $117{,}649$. This contradicts the bound
$786{,}432$ in Galliano and Kang’s Conjecture 1.1 for components of order
at most $2^{17}$. We determine the order of magnitude of the largest family for every
bound on the number of vertices per component. For every subexponential
bound the answer is asymptotic to the size of a middle layer. We also study
the authors’ question about limiting the number of edges per component.
Intervals can fail to be optimal already in dimension four. We give bounds
matching up to absolute factors for every edge limit and a sharp asymptotic
in the range that includes all fixed positive densities below one.

## 1. Seven triples

Given $\mathcal F\subseteq 2^{[n]}$, where $[n]=\{1,\ldots,n\}$, join two
distinct members if one contains the other. Write $\mathrm{La}(n,t)$ for
the largest possible $|\mathcal F|$ when every connected component has at
most $t$ vertices. Put $B_n=\binom n{\lfloor n/2\rfloor}$.

[Galliano and Kang, Conjecture 1.1, p. 184](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=3)
propose that for integers $0\le k\le n$ with $k=0$, $k=1$ or $k\equiv n\pmod 2$,

$$
\mathrm{La}(n,2^k)\le 2^k B_{n-k}.
$$

**Counterexample.** Take $n=21$ and $k=17$, both odd. Partition $[21]$
into seven triples and keep every set containing exactly one whole triple.
If $X\subset Y$ are kept, the triple in $X$ must be the triple in $Y$.
Thus its identity is constant along paths. Conversely, all sets with the
same triple are connected through that triple itself.

There are seven choices of a proper subset in each of the other six
triples. Consequently

$$
\begin{aligned}
\text{size of each component}&=7^6=117{,}649 < 2^{17},\\
\text{size of the family}&=7^7=823{,}543 > 2^{17}B_4=786{,}432.
\end{aligned}
$$

This disproves the conjecture as stated. It also gives a counterexample
for **every** $n\ge21$ with $k=n-4$. Allow the extra $n-21$ coordinates
to vary freely. Each class still has its triple as a minimum and different
classes stay incomparable. The size of each component, the size of the
family and both comparison bounds all scale by $2^{n-21}$.

The construction comes from
[Behague, Kuperus, Morrison and Wright, proof of Lemma 3.1](https://wrap.warwick.ac.uk/id/eprint/185630/1/11860-PDF%20file-49120-1-10-20240401.pdf#page=6).
In their block construction for cross-Sperner families choose the empty
set as the sole special pattern on each block, then complement every set.
The direct count above works independently of the size hypothesis of their lemma.

Why was the proposed bound plausible? Fix a middle layer on $n-k$
coordinates and leave the other $k$ coordinates free. This gives $B_{n-k}$
components, each a Boolean interval of dimension $k$, attaining the proposed
bound [as in Galliano and Kang, Proposition 1.2](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=4).
The seven components above each have a minimum and many maximal elements.
Section 3 shows that the advantage over intervals can grow without bound.

## 2. How large a component must appear?

All logarithms are binary except $\ln$. Write $\varepsilon=n\bmod 2$.

**Theorem 1.** For integers $n\ge1$ and $1\le t\le 2^n$,

$$
(n+\varepsilon-\log t)\,\mathrm{La}(n,t)\le (n+\varepsilon)B_n. \tag{1}
$$

In particular, any family of size greater than $B_n$ has a component with
at least $2^{(n+\varepsilon)(1-B_n/|\mathcal F|)}$ vertices. Even a fixed
percentage above the middle layer forces an exponentially large component.
If $|\mathcal F|/B_n\to\infty$, the largest component has size $2^{n-o(n)}$.
These are two growth questions raised in
[Galliano and Kang, §5](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=31).
Since a middle layer consists of isolated vertices, (1) also gives

$$
\mathrm{La}(n,t)\sim B_n \qquad\text{if }\log t=o(n).
$$

This extends the range $\log t=o(n/\log n)$ of
[Galliano and Kang, Theorem 1.3](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=5).

**Proof.** Choose a largest feasible family minimizing the sum of its
members’ sizes. It is order-convex, the *skipless* property of
[Galliano and Kang, Lemma 2.3](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=8).
Indeed, if $X\subsetneq Y\subsetneq Z$ with $X,Z$ present and $Y$ absent,
replace $Z$ by $Y$. Every member comparable to $Y$ was comparable to $X$
or $Z$, so all its possible neighbours belonged to the old component of
$X,Z$. The replacement respects the cap and decreases the sum.

We count the boundary $\partial\mathcal F$ in the **cube graph**. Each
boundary edge changes one coordinate and has exactly one endpoint in
$\mathcal F$. Small components force many such edges, while order
convexity limits how many there can be.

We recall the entropy proof of the cube edge-isoperimetric inequality
[Boucheron, Lugosi and Massart, §4.4, Theorem 4.2 in the manuscript](https://math.hse.ru/data/2016/11/24/1113029206/Concentration%20inequalities.pdf#page=95).
For a component $C$, its average internal cube degree is at most $\log|C|$.
To see this, take a uniform $X\in C$ and write $X_i$ for its membership
bits. Given all bits except $i$, the remaining bit is either forced or fair.
Its conditional entropy in bits therefore equals the probability that
flipping bit $i$ stays in $C$. By conditioning and the entropy chain rule,

$$
\sum_{i=1}^n H(X_i\mid X_{[n]\setminus\{i\}})
\le \sum_{i=1}^n H(X_i\mid X_1,\ldots,X_{i-1})
= H(X)=\log|C|.
$$

On two consecutive layers all comparabilities are cube edges. Applying
the same argument to any $m$ vertices in those layers gives
$\xi_n^*(m)\le\log m$ for every feasible $m$, in the notation preceding
[Galliano and Kang, Lemma 2.5](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=12).

Every cube edge inside $\mathcal F$ lies in a single component. Subtracting
the internal degrees from $n$ gives

$$
(n-\log t)|\mathcal F|\le |\partial\mathcal F|. \tag{2}
$$

Let $A$ consist of the sets containing no member of $\mathcal F$, and $B$
of the sets contained in no member. Then $A$ is decreasing and $B$ is
increasing. Order convexity says that $A\cup B$ is exactly the complement
of $\mathcal F$. Each boundary edge of $\mathcal F$ therefore belongs to
at least one of $\partial A,\partial B$.

Sum the upward degree minus the downward degree over $A$. Internal edges
cancel and every boundary edge points up out of $A$. Reverse the directions
for $B$. This gives

$$
\begin{aligned}
|\partial\mathcal F|
&\le \sum_{X\in A}(n-2|X|)+\sum_{X\in B}(2|X|-n)\\
&\le \sum_{X\notin\mathcal F}\big|n-2|X|\big|\\
&\le (n+\varepsilon)B_n-\varepsilon|\mathcal F|.
\end{aligned}
$$

The two contributions on $A\cap B$ cancel. For the last step each absolute
value is at least $\varepsilon$, and the sum over the cube is
$(n+\varepsilon)B_n$. Indeed, by symmetry this sum is twice the sum over
$j<n/2$ of

$$
(n-2j)\binom nj=n\left(\binom{n-1}j-\binom{n-1}{j-1}\right),
$$

which telescopes, with $\binom{n-1}{-1}=0$. Combining with (2) proves (1). $\square$

## 3. Matching bounds for every vertex limit

**Theorem 2.** Uniformly for integers $n\ge1$ and $1\le t\le 2^n$, put
$d=n-\log t$. Then

$$
\frac{\mathrm{La}(n,t)}{2^n}
=\Theta\!\left(\min\!\left\{1,\frac{\sqrt n}{\max\{1,d\}}\right\}\right).
\tag{3}
$$

The constants are absolute. For $t=2^k$ with $d=n-k$ even, $d\to\infty$
and $d=o(n)$, the conjectured density $B_d/2^d$ has order $1/\sqrt d$.
The ratio of (3) to that density has order $\min\{\sqrt d,\sqrt{n/d}\}$,
which diverges. Choosing $d$ to be a nearest even integer to $\sqrt n$
gives a factor of order $n^{1/4}$.

For $k=o(n)$, Theorem 1 gives the conjectured asymptotic.
It leaves the general exact bound in that range unsettled.

**Proof.** The upper bound follows from (1), the trivial density bound one
and $B_n/2^n\sim\sqrt{2/(\pi n)}$. For the lower bound we replace the
seven disjoint triples by a list of random sets, allowing overlaps. The
rule that a member must contain exactly one listed set still separates
components. This uses the random construction of
[Kane, §2 and Lemma 3.2](https://theoryofcomputing.org/articles/v009a017/v009a017.pdf#page=3),
with the list length chosen to make the expected count close to one on a
middle layer.

Here is the construction for any integer $1\le r\le n/4$. Set

$$
s=\lfloor n/2\rfloor,\qquad p_j=\binom jr/\binom nr,\qquad
M=\lceil 1/p_s\rceil.
$$

Sample $M$ independent uniform $r$-sets with replacement. Keep $X$ if it
contains exactly one sample, counting by index. That index is constant
throughout each component, so every component lies among the $2^{n-r}$
supersets of one sample. This remains true if we restrict the retained
family to any band of ranks, where the rank of $X$ is $|X|$.

A fixed set of rank $j$ is kept with probability $Mp_j(1-p_j)^{M-1}$.
This is bounded below by an absolute positive constant throughout

$$
s\le j\le s+\left\lfloor\frac{\min\{\sqrt n,n/r\}}{16}\right\rfloor. \tag{4}
$$

Indeed $p_j\le j/n\le 3/4$, and $p_{j+1}/p_j=(j+1)/(j+1-r)\le1+4r/n$.
Thus $1\le Mp_j\le 2e^{1/4}$, and $\ln(1-p)\ge-p/(1-p)$ gives the claim.
By Stirling’s formula each rank in (4) contains $\Omega(2^n/\sqrt n)$
sets, uniformly. Summing expectations, some outcome retains density
$\Omega(\min\{1,\sqrt n/r\})$ in this band.

Now take $r=\max\{1,\lceil d\rceil\}$. If $r\le n/4$, the construction
works since $2^{n-r}\le t$. For $r>n/4$ a middle layer already gives the
required order, adjusting the constant for bounded $n$. $\square$

## 4. Counting edges instead of vertices

[Galliano and Kang, §5, p. 212](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=31)
ask about bounding the number of edges in each component. They ask in
particular whether a “disjoint union of complete subfamilies” could be
extremal. Let $D(n,m)$ be the maximum density $|\mathcal F|/2^n$ when
each component contains at most $m$ edges. Here we count **all** strictly
comparable pairs, including those with arbitrarily large rank gaps.

### Interval components

Following their Proposition 1.2, interpret the proposed components as
Boolean intervals $[U,V]=\{X:U\subseteq X\subseteq V\}$ of dimension
$j=|V\setminus U|$. Such an interval has $3^j-2^j$ edges. Each free
coordinate has three states in a pair $X\subseteq Y$, and we subtract
the $2^j$ equal pairs.

If all components are intervals of dimensions at most $k$, even of
different dimensions, then $|\mathcal F|\le 2^k B_{n-k}$ by
[Galliano and Kang, Theorem 3.2](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=19).
For completeness, a maximal chain formed by the prefixes of a uniform
random permutation hits $[U,V]$ exactly when every element of $U$ precedes
every element outside $V$. This has probability
$1/\binom{n-j}{|U|}\ge 1/B_{n-j}$. A chain hits at most one component.
Since $B_{a+1}\le 2B_a$ by Pascal’s identity, each interval contributes
$2^j\le 2^k B_{n-k}/B_{n-j}$ vertices. Summing proves the bound.

In the seven-triple example a component has

$$
(3^3-2^3)^6-7^6=46{,}928{,}232
$$

edges. Indeed, in each of the six variable blocks we must exclude the
pairs with $Y$ full, and at the end we remove equal pairs. Set
$m=3^{17}-2^{17}=129{,}009{,}091$. This allows the example but limits
intervals to dimension at most 17. They can therefore supply at most
$786{,}432$ vertices, fewer than the example.

### An exact example in dimension four

**Proposition 3.** $16D(4,2)=7$. If the components must be intervals, or
if they must be complete graphs, the maximum size falls to six.

**Proof.** Take the five two-element sets other than $\{1,2\}$, together
with $\{1\}$ and $\{2\}$. Each singleton is adjacent to two pairs, and
$\{3,4\}$ is isolated. The two stars are disjoint. An interval of dimension
two has five edges, and a clique on three vertices has three. In either
restricted problem every component has at most two vertices.

For the two-vertex bound see Katona and Tarján as cited in
[Galliano and Kang, Theorem 3.3](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=20).
Count the 24 maximal chains, following the
[proof of Theorem 3.4, cases (i)–(iii)](https://pure.uva.nl/ws/files/309970744/Largest_Component_in_Boolean_Sublattices.pdf#page=20).
A family containing the empty or full set has at most three vertices under
the edge limit. Otherwise single vertices of ranks one, two and three meet
six, four and six chains respectively. Each strictly comparable pair meets
two chains in common, since the three successive rank increments from the
empty set through the pair to the full set are $1,1,2$ in some order.
Thus a two-vertex component meets at least eight chains. If all components
have size at most two, this gives at most six vertices, attained by the
middle layer.

A connected graph with two edges has at most three vertices. On three
vertices the component must be a fork or its reverse, since a chain of
three gives three edges. Its ends are incomparable. If its centre has rank
one or three, it meets six chains. If the centre has rank two, each end
meets six. In both cases the three individual counts sum to at least 14.
Removing the two overlaps leaves at least ten chains. Distinct components
meet disjoint sets of chains, so every component costs at least $10/3$
chains per vertex. This gives $\lfloor24\cdot 3/10\rfloor=7$. $\square$

## 5. Matching bounds for every edge limit

Put $L=\log n$ and $b=\log m$. It is convenient to measure density in
units of $1/\sqrt n$, the order of one middle layer.

**Theorem 4.** Uniformly for integers $n\ge2$ and $m\ge1$, with absolute
implicit constants,

$$
\sqrt n\,D(n,m)=
\begin{cases}
\displaystyle\Theta\!\left(\min\!\left\{\sqrt{n/L},\frac{n}{\max\{1,n-b\}}\right\}\right)
& b\le n,\\[6pt]
\displaystyle\Theta\!\left(\min\!\left\{\sqrt n,\sqrt{n/L}+\frac{b-n}{L}\right\}\right)
& b\ge n.
\end{cases}
$$

For example, with $2^n$ edges allowed per component, the maximum density
has order $1/\sqrt{\log n}$. The proof turns on a property of random
maximal chains. Many hits on a chain force pairs far apart in rank, but
a given pair far apart near the middle is very unlikely to occur.

### The upper bound

Take a maximizing family of density $\delta$ and write $W=\delta\sqrt n$.
We show that for absolute $c,C>0$,

$$
b\ge n-Cn/W+cWL. \tag{5}
$$

It suffices to work with large $n$, since $1\le m$ and a middle layer is
always feasible. For $W<8$ the inequality holds by enlarging $C$.

Suppose $W\ge8$. Discard all components with at most
$t=\lfloor 2^{n-16n/W}\rfloor$ vertices. If $t=0$ this discards none.
Otherwise (1) bounds the discarded density by

$$
\frac{(n+\varepsilon)B_n}{2^n(16n/W)}\le\frac{\delta}{8},
$$

using $B_n/2^n\le1/\sqrt n$ for large $n$. The surviving components
number at most $2^{16n/W}$ by their sizes. Now keep only the ranks

$$
|j-n/2|\le \sqrt{n\ln n}. \tag{6}
$$

The binomial tail bound gives a further loss of at most
$2\exp(-2n\ln n/n)=2/n^2$ in density. We still count edges against the
original components, even if this trimming splits them.

A uniform random maximal chain hits any given set with probability at
least $1/B_n$. Hence the expected number of hits on the retained family
is at least $\delta 2^n/(2B_n)\ge W/2$. Put $h=\lfloor W/4\rfloor\ge W/8$.
Given $q$ hits in order, pair hit $i$ with hit $i+h$ whenever possible.
This produces at least $q-h$ distinct pairs with rank gap at least $h$,
and thus at least $W/4$ such pairs in expectation.

For a fixed comparable pair of ranks $a<j$ in (6) with $j-a\ge h$, the
probability that both occur is

$$
\frac{1}{\binom na\binom{n-a}{j-a}}
\le 2^{-n+O(L)}\left(\frac{3h}{n}\right)^h. \tag{7}
$$

Indeed, Stirling’s formula gives $\log\binom na=n-O(L)$ uniformly in
(6), since $(a-n/2)^2/n=O(L)$. Both $n-a$ and $n-j$ are at least $n/3$.
For any $1\le h=O(\sqrt n)$, unimodality therefore gives
$\binom{n-a}{j-a}\ge\binom{n-a}h\ge(n/(3h))^h$.

There are at most $m\,2^{16n/W}$ available pairs. Multiplying by (7)
and comparing with $W/4$ proves (5), since $h\log(n/(3h))=\Omega(WL)$
and $L=O(n/W)$. If $b\le n$, (5) gives $W=O(\sqrt{n/L})$ and, for
$b<n$, also $W=O(n/(n-b))$. If $b\ge n$, either
$W\le\sqrt{2Cn/(cL)}$ or $W\le 2(b-n)/(cL)$. Always $W\le\sqrt n$.
These are the claimed upper bounds.

### The lower bounds

First let $b\le n$ and put
$x=\min\{\sqrt{n/L},n/\max\{1,n-b\}\}$. For $x<16$ a middle layer
suffices. Otherwise choose

$$
r=\lceil n-b+xL\rceil\le 3n/x\le n/4,
$$

where we used $x^2L\le n$ and $n-b\le n/x$. Apply the construction in
Section 3 on ranks $s$ through $s+q$ for $q=\lfloor x/64\rfloor$.
These lie in (4), since $x\le\sqrt n$ and $n/r\ge x/3$. Thus some
outcome has density $\Omega(x/\sqrt n)$.

Each component has at most $2^{n-r}$ vertices. A vertex in this band has
at most $\sum_{i=1}^q n^i\le n^{q+1}\le n^x$ strict supersets in the band.
Counting edges at their smaller endpoints gives at most $2^{n-r}n^x\le m$
per component.

For $b\ge n$ the construction at $m=2^n$ already gives
$W=\Omega(\sqrt{n/L})$. Also put $y=\min\{\sqrt n,(b-n)/L\}$ and
take all sets on ranks $s$ through $s+\lfloor y/2\rfloor$. For $y<2$
there are no edges. Otherwise the preceding superset count gives at most
$2^n n^y\le m$ edges in the entire family. Stirling’s formula gives
$W=\Omega(y)$. Taking the better construction proves Theorem 4. $\square$

## 6. When central layers are asymptotically optimal

Let $\Phi$ denote the standard normal distribution function. Above the
transition in Theorem 4 we can identify the asymptotic density, even when
it tends to zero.

**Theorem 5.** Write $\Delta=\log m-n$ and $z=\Delta/(\sqrt n\,L)$.
Along any sequence with $n\to\infty$ and $\Delta/\sqrt{nL}\to+\infty$,

$$
D(n,m)\sim 2\Phi(2z)-1.
$$

For example, fix $0<\delta<1$. Let $m_\delta(n)$ be the smallest edge
limit allowing density at least $\delta$. Then

$$
\log m_\delta(n)
=n+\left(\tfrac12\Phi^{-1}((1+\delta)/2)+o(1)\right)\sqrt n\,\log n.
$$

Indeed, apply the theorem at fixed positive $z$ just below and above the
displayed coefficient, rounding $2^{n+z\sqrt n\,L}$ down to an integer,
and use monotonicity.

**Proof.** We first treat bounded $z$. Put $u=\sqrt{nL}$ and choose
$\eta>0$ tending to zero sufficiently slowly that
$u/\Delta+(\log L)/L=o(\eta)$. We will compare the optimum with the
mass of about $2\Delta/L$ central layers.

**Upper bound.** Discard components of size at most
$\lfloor 2^{n-u}\rfloor$. By (1) their combined density is
$O(1/\sqrt L)=o(z)$. Restrict again to (6), at further cost $o(z)$.
At most $2^u$ original components remain. Put
$h=\lceil(2+\eta)\Delta/L\rceil=O(\sqrt n)$. A chain with more than
$h$ hits contains a pair with rank gap at least $h$. By (7) the probability
of seeing a particular such pair is at most

$$
2^{-n-hL/2+O(h+L)}.
$$

A union bound over at most $m\,2^u$ pairs makes the probability of more
than $h$ hits at most

$$
2^{u-\eta\Delta/2+O(h+L)}=o(n^{-2}),
$$

because $u+h+L=o(\eta\Delta)$. Choose independently a rank with the
$\mathrm{Bin}(n,1/2)$ distribution and take the set at this rank on the
random chain. This gives a uniform subset of $[n]$. Conditional on a chain
with at most $h$ hits, the probability of choosing a hit is at most the
mass of the $h$ most likely ranks. These are central ranks, so their mass
plus $o(z)$ bounds the original density.

**Lower bound.** Take $q=\lfloor(2-\eta)\Delta/L\rfloor$ central layers.
From each vertex the number of supersets within the family is at most

$$
\sum_{j=0}^q\binom nj\le (n/q)^q(1+q/n)^n\le(en/q)^q.
$$

The first inequality follows by weighting the binomial expansion by
$(q/n)^j\ge(q/n)^q$ for $j\le q$. Eventually $\sqrt{n/L}\le q=O(\sqrt n)$,
so $\log(en/q)=L/2+O(\log L)$. The choice of $\eta$ gives
$q\log(en/q)\le\Delta$. Thus even the total number of edges is at most
$2^{n+\Delta}=m$.

**Central mass.** For either $h$ or $q$ layers, standardizing the binomial
rank by subtracting $n/2$ and dividing by $\sqrt n/2$ gives mesh $2/\sqrt n$
and half-width $(2+o(1))z$. On bounded standardized intervals Stirling’s
formula gives a uniform relative error $o(1)$ in the approximation of
each rank mass by the standard normal density times the mesh. Rounding
and integration contribute $O(1/\sqrt n)=o(z)$. The normal density is
bounded away from zero on these intervals, so the central mass is
asymptotic to $2\Phi(2z)-1$ even if $z\to0$.

If $z\to\infty$, monotonicity and the lower bound at every fixed positive
$z$ give $D(n,m)\to1$. Every sequence has a subsequence with bounded $z$
or one along which $z\to\infty$, and the same holds for every subsequence.
This proves the theorem. $\square$

Theorem 4 leaves a question about the transition itself. For example, does
$\sqrt{\log n}\,D(n,2^n)$ have a limit, and if so, what is it?

## References

- N. Behague, A. Kuperus, N. Morrison and A. Wright,
  [Improved bounds for cross-Sperner systems](https://doi.org/10.37236/11860),
  *Electronic Journal of Combinatorics* **31**(2) (2024), P2.4.
- S. Boucheron, G. Lugosi and P. Massart,
  [*Concentration Inequalities*, Chapter 4](https://doi.org/10.1093/acprof:oso/9780199535255.003.0004),
  Oxford University Press, 2013.
- J. Galliano and R. J. Kang,
  [Largest component in Boolean sublattices](https://doi.org/10.1007/s10474-025-01536-0),
  *Acta Mathematica Hungarica* **176** (2025), 183–214.
- D. M. Kane,
  [A monotone function given by a low-depth decision tree that is not an approximate junta](https://doi.org/10.4086/toc.2013.v009a017),
  *Theory of Computing* **9** (2013), 587–592.
