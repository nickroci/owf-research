# Short certificates for choosing a one on the dense Boolean cube

## Abstract

A proper colouring of the punctured Boolean cube assigns to each nonzero
string the index of one of its ones. Goldwasser, Impagliazzo, Pitassi and
Santhanam (CCC 2021) conjectured that every proper colouring has a dense
input at which linearly many single-bit flips change the answer. They also
conjectured that some dense input sees linearly many distinct colours in
its closed neighbourhood. We give counterexamples to both conjectures.

For every sufficiently large $m$ we construct a proper colouring with
certificates of size $O(m^{3/4}\log^{1/4}m\,(\log\log m)^{3/4})$ at
**every** input of weight at least $4m/\log m$. Each certificate determines
the answer among **all nonzero inputs**. This rules out even a linear
fractional block-sensitivity bound. At any fixed positive density the
factor $(\log\log m)^{3/4}$ can be dropped. For the half-density version in Appendix B,
typical random tables attain the resulting bound even on single-bit
sensitivity. A separate, explicit colouring
uses only $\exp(O(\sqrt{\log m}))$ distinct colours in each dense
neighbourhood.

The construction uses one-sided estimates for the densities of zeros in
cyclic intervals. A packing argument bounds the number of positions at
which a successful test needs attention, and a projection turns protection
against adding ones into certificates against arbitrary changes. We also
give an elementary square-root lower bound for sensitive additions on
every prescribed layer. The linear pseudo-deterministic query lower bound
for FIND1 remains open.

## 1. The questions and the bounds

Write $[m]=\{0,\ldots,m-1\}$ and identify a string with its support $X$.
A **proper colouring** is a function $c$ on the nonempty subsets of $[m]$
such that $c(X)\in X$. A block $B\subseteq[m]$ is sensitive at $X$ if
$X\triangle B$ is nonempty and has a different colour. Write $s(c,X)$ for
the number of sensitive singletons and $\operatorname{bs}(c,X)$ for the
maximum number of pairwise disjoint sensitive blocks. Fractional block
sensitivity $\operatorname{fbs}(c,X)$ maximizes the sum of nonnegative
weights on sensitive blocks subject to total weight at most one through
each coordinate. Let $C(c,X)$ be the minimum number of bits of $X$ whose
values force $c(X)$ on all nonempty completions. Finally let
$\operatorname{col}(c,X)$ count the distinct colours of $X$ and its
nonempty Hamming neighbours. Then

$$
\operatorname{col}(c,X)-1 \le s(c,X)\le\operatorname{bs}(c,X)
\le\operatorname{fbs}(c,X)\le C(c,X).
\tag{1}
$$

Indeed each additional colour needs a different sensitive singleton, and
each sensitive block meets every certificate. Summing the weight capacities
of certified positions gives the last inequality.

Goldwasser, Impagliazzo, Pitassi and Santhanam [GIPS, §5.1, Definition 13
and Theorem 14] proved that every proper colouring has a point of weight
$\Omega(m)$ and block sensitivity $\Omega(\sqrt m)$. Their Conjectures 16
and 17 (p. 36:12) ask, respectively, for $s$ and $\operatorname{col}$ to be
linear at some point of weight $\Omega(m)$. More precisely, for the
measure in question there should be constants $\alpha,\delta>0$ such that
every colouring in every large dimension has a point of weight at least
$\alpha m$ and measure at least $\delta m$. Both conjectures print
$\Omega(n)$ on the $m$-cube. We use the dimension as the linear scale,
as in [GIPS, §1.2, p. 36:4], where the fraction of differently coloured
neighbours is at issue. The counterexamples also apply with $m=O(n)$,
as in their proof of Theorem 14.

Two related formulations deserve separate mention. Santhanam [S, slide 31]
asks for linear ordinary sensitivity at weight *exactly* $m/2$ in even
dimension. Chattopadhyay, Dahiya and Mahajan [CDM, p. 6 and Definition 7.1,
p. 49] discuss the block version, measuring block sensitivity at weight
*at least* $m/2$. Our upper bound covers both, including sensitive blocks
that lead outside the dense region.

**Theorem 1 (certificates).** Let $m$ be sufficiently large and
$4/\log m\le\alpha\le1$. There exists a proper colouring $c$ such that

$$
\max_{|X|\ge\alpha m} C(c,X)
=O\!\left(m^{3/4}(\log m)^{1/4}
          (1+\log(1/\alpha))^{3/4}\right).
\tag{2}
$$

The constant is absolute. Logarithms are natural except where indicated.
Taking $\alpha=4/\log m$ gives one colouring per dimension that works
eventually at every fixed positive density. At a specified fixed density
one may instead choose the smaller bound in (2). In particular (1) refutes
both conjectures even if the desired conclusion is required in only
infinitely many dimensions.

**Theorem 2 (neighbourhoods).** In every sufficiently large dimension $m$
there is an explicit proper colouring $c$ such that
$\operatorname{col}(c,X)\le\exp(O(\sqrt{\log m}))$ whenever
$|X|\ge4m/\log m$.

**Theorem 3 (sensitive additions).** Let $1\le t<m$. Even if a choice of
an element is specified only on the $t$-sets and $(t+1)$-sets of $[m]$,
some $t$-set has at least $\lfloor\sqrt{m-t}\rfloor$ additions that change
the choice.

For fixed $0<\alpha<1$, Theorems 1 and 3 bound the minimum over proper
colourings of the maximum on $|X|\ge\alpha m$ between
$\Omega_\alpha(\sqrt m)$ and $O_\alpha(m^{3/4}\log^{1/4}m)$ for each of
$s,\operatorname{bs},\operatorname{fbs},C$. Theorem 3 counts changing
positions, so its lower bound does not transfer to the number of colours.

**Query complexity.** In FIND1 the promise is $|X|\ge m/2$. A
pseudo-deterministic algorithm has, for each such $X$, a designated member
of $X$ that it returns with probability at least $2/3$. Its query
complexity is thus minimized over all choices of the designated function.
Theorem 1 bounds the size of evidence for the answer without giving an
efficient way to locate it. In fact a version of the construction has
linear randomized query complexity on the promise (Appendix A). The
question in [GIPS, §7] concerns the minimum over all functions.

**Proof outline.** First we work on a smaller circle of $n$ positions. A
hole is a zero. We seek certificates that keep the answer fixed when
arbitrarily many unprotected holes are filled. Each position tests whether
every interval immediately behind it has many holes. A successful test
has short positive evidence, and filling holes can only destroy tests.
If every successful test points at a hole, the failed tests at the ends
of runs force the successful ones to be sparse. This gives short evidence
for either answer to the question of whether a successful test points
at a one. The first prefix that changes the test locates a one. Finally
each physical coordinate
is assigned a short tuple of symbols from the circle. Fixing one present
representative per represented symbol now reduces arbitrary changes to
filling holes on the circle.

## 2. One-sided estimates with short positive certificates

Work modulo $n$, using integer lifts for intervals $[a,b)$ of consecutive
positions. Throughout §§2–4 put

$$
W=\frac{n^{2/3}}{(\log n)^{2/3}},\quad
\varepsilon=\frac{8}{\sqrt W},\quad
u=\left\lceil\frac n{\sqrt W}\right\rceil,\quad
R=2^{\lceil(\log_2 n)/5\rceil}.
$$

For a set $H$ of holes, a **restoration** replaces $H$ by $H\setminus R_0$
for an arbitrary $R_0\subseteq H$. Protecting $P\subseteq H$ requires
$R_0\cap P=\varnothing$. At position $i$ we use the intervals

$$
I_i(\ell)=[i-1-\ell,i-1),\qquad 1\le\ell\le n-2.
$$

These test the positions before the immediate predecessor of $i$. The
predecessor itself will be tested separately.

**Lemma 4.** There exist estimates $E_i(\ell,H)$ of the hole counts
$|I_i(\ell)\cap H|$ with the following simultaneous guarantees.

1. The estimates are nondecreasing in $H$, and each lies between the
   true count and $\ell$.
2. For each $H$, fewer than $u$ positions $i$ have any estimate exceeding
   the true count by more than $\varepsilon\ell$.
3. For each $H,i$, protecting $O(u)$ holes suffices to keep *all* the
   estimates at $i$ unchanged under restorations.

The exceptional positions in part 2 may depend on $H$.

**Proof.** We adapt the random monotone DNF construction in [OW, §2,
proof of Theorem 2.1], which credits Talagrand. The requirement here is
a simultaneous guarantee over all inputs with a budget of exceptional
positions on each input.

*One block.* At $i$, number the positions $i-2,i-3,\ldots,i-(n-1)$
by $1,\ldots,n-2$. We describe which blocks to use below.
For a sampled block of size $s$ at scale $D$ put
$b_s=\lceil Ws/D\rceil$, suppressing the scale in the subscript.
For each threshold
$\tau\in\{1/s,2/s,\ldots,1\}$ generate
$M_\tau=\lceil4n\tau^{-b_s}\rceil$ terms. Each term draws $b_s$
uniform block positions independently with replacement and succeeds
if all of them are holes. Accept the threshold if any term succeeds.
Report the largest accepted threshold, or zero if none succeeds.
Make all draws independent, also across positions, blocks and
thresholds. Reuse each block's report in all prefixes at that position.

The report is monotone. For true fraction $p$ and a sampled block,

$$
\begin{aligned}
p\ge\tau&\quad\Longrightarrow\quad
\Pr[\text{reject }\tau]\le\exp(-M_\tau p^{b_s})\le e^{-4n},\\
p<\tau&\quad\Longrightarrow\quad
\Pr[\text{accept }\tau]\le M_\tau p^{b_s}
 \le (4n+1)e^{-b_s(\tau-p)}.
\end{aligned}
\tag{3}
$$

The last inequality uses $p/\tau\le1-(\tau-p)$. Since every
positive true fraction is a threshold, a union bound over polynomially
many entries and all $2^n$ inputs shows that with probability $1-o(1)$
no block ever underestimates its fraction.

*All intervals.* For a prefix of length $\ell$ take $D$ to be the
largest power of two at most $\ell$. Use a single sampled block for
the first $D$ positions. Divide the next $D$ positions into
$\min(R,D)$ equal chunks, then divide each chunk into as many equal
pieces as possible up to $R$ (exactly $R$ if the chunk has at
least $R$ positions, otherwise singletons). All lengths are integral since $D,R$
are powers of two. Use the full chunks in the prefix and then the
full pieces of the next chunk. For the remaining incomplete piece
count every position of the prefix in it as a hole. Only blocks
ending by index $n-2$ need tables. Treat different scales separately.
In addition, when $n$ is a power of two and $\ell=7n/8$, use the
same leading block followed by a single sampled block of size
$3n/8$ at scale $n/2$ in place of the chunk decomposition. This
extra block simplifies Appendix A.

Multiply each reported fraction by the corresponding length and
sum, including the incomplete piece, to obtain $E_i(\ell,H)$.
The previous event ensures part 1. For part 2 we work before
conditioning. An incomplete piece contributes at most $\ell/R^2$
to the excess, since there is no remainder if the pieces are
singletons. There are at most $2R+1$ sampled blocks for a prefix.

Fix $H,i,\ell$. For each sampled block used by this prefix let
$Z=(s/\ell)(\widehat p-p)_+$, using its reported fraction
$\widehat p$. Since $b_s\ge Ws/\ell$, (3) and a union bound
over thresholds give, for $x>0$,

$$
\Pr[Z\ge x]\le n(4n+1)e^{-Wx},
\quad
\mathbb E e^{WZ/2}
=1+\tfrac W2\int_0^\infty e^{Wx/2}\Pr[Z>x]\,dx
\le1+n(4n+1).
$$

The sampled blocks in this prefix are independent for fixed
$H,i,\ell$. By Markov's inequality applied to the product,

$$
\Pr[E_i(\ell,H)-|I_i(\ell)\cap H|>\varepsilon\ell]
\le (1+n(4n+1))^{2R+1}
  \exp\big(-W(\varepsilon-R^{-2})/2\big)
=\exp(-(4-o(1))\sqrt W).
$$

Here $R\log n=o(\sqrt W)$ and $R^{-2}=o(1/\sqrt W)$.
Taking the union over lengths absorbs only $\log n$ in the
exponent. Independence across positions bounds the probability of
any violation of part 2 by
$2^n\binom nu\exp(-(4-o(1))u\sqrt W)=o(1)$.
Thus both guarantees hold simultaneously with high probability.

*Protection cost.* Protect the holes of one successful term per
sampled block with positive report, at its highest accepted threshold.
A zero or an incomplete piece requires no protection. Since
restorations can only decrease the reports, this fixes every estimate
at the given position. At each scale the lengths of all sampled
blocks sum to at most $4D$ and their number is $O(R^2)$, so
their combined term lengths are at most $4W+O(R^2)=O(W)$.
The total over all scales is $O(W\log n)=O(u)$. $\square$

The tables can be exponentially large. Only the sizes of the
certificates enter the proof.

## 3. Packing the successful tests

Say that $i$ **triggers** if $i-1\in H$ and
$E_i(\ell,H)\ge\ell/2$ for all $1\le\ell\le n-2$. Let $A(H)$ be the
set of triggering positions. It is increasing in $H$. Define

$$
g(H)=\mathbf 1\{A(H)\setminus H\ne\varnothing\}.
$$

Call $H$ **closed** if $g(H)=0$. In that case every triggering position
is a hole. A position is **good** for $H$ if none of its estimates
exceeds the allowance of Lemma 4(2). At a good trigger every tested
interval has true hole density at least $\rho=1/2-\varepsilon$.

**Lemma 5.** If $H\ne[n]$ is closed, then $|A(H)|=O(u)$, and $H$
contains no run of $\lfloor3n/4\rfloor$ consecutive holes.

**Proof.** Consider any nonempty maximal run $[a,r)$ of holes, lifting
the endpoints to integers. The next position $r$ is present and therefore
cannot trigger. Its predecessor is a hole, so some tested interval
$I=[l,r-1)$ has estimated density less than $1/2$. Its true density
is also less than $1/2$, even when $r$ is exceptional. Consequently
$l<a$, as an all-hole interval would pass. In particular $I$ contains
at least $r-a-1$ holes, excluding runs of length $\lfloor3n/4\rfloor$
or greater for large $n$.

Let $Y$ be the set of good triggers. For each run containing a point
of $Y$, use the interval $I$ just found and put $J=[l,r)$. Its length
is at most $n-1$. List the points of $Y$ in $[l+1,r)$ as
$z_1<\cdots<z_q$, with $q\ge1$. This list includes good triggers
from **all** runs in that interval. Each $z_j$ contributes the distinct
hole $z_j-1$ to $I$.

Partition $I$ into these $q$ singletons and the gaps around them. Each
nonempty gap preceding a singleton ends just before $z_j-1$ and hence
is a tested interval of the good trigger $z_j$. Its density is at least
$\rho$. The final gap $[z_q,r-1)$ consists of holes, since $z_q$ belongs
to the terminal run. Thus

$$
\rho |I|+(1-\rho)q\le |I\cap H|<\tfrac12 |I|.
$$

It follows that $q\le 2\varepsilon |I|$. Allowing the omitted point
$l$ gives $|J\cap Y|\le q+1\le 4\varepsilon |I|$.

The arcs $J$ cover $Y$. Retain an inclusion-minimal subcover. Its
multiplicity is at most two. Indeed, if three arcs share a point, lift
them about that point to the line. The intervals extending farthest
left and farthest right together cover all three, leaving one redundant
after projection to the circle. The retained lengths sum to at most
$2n$, so $|Y|\le 8\varepsilon n$. Fewer than $u$ other positions are
exceptional. $\square$

**Corollary 6.** For every proper subset $H$ of the circle, $g(H)$
can be preserved under restorations by protecting $O(u)$ holes.

**Proof.** At a zero protect $A(H)\subseteq H$ using Lemma 5. A
restoration cannot create a trigger. At a one fix any present trigger
and protect the holes of Lemma 4(3) for that position, together with
its predecessor. The position stays present and the trigger persists.
$\square$

## 4. From a bit to a choice

**Lemma 7.** There is a choice rule on nonempty subsets of $[n]$ such
that when $|H|\le15n/64$, protecting
$L=O(n^{2/3}(\log n)^{1/3})$ holes suffices to preserve the selected member
of $[n]\setminus H$ under all restorations.

**Proof.** On this range the longest tested interval has true density
at most $(15n/64)/(n-2)<1/2-\varepsilon$. Thus only exceptional positions
can trigger, so $|A(H)|<u$. If $g(H)=1$, return the least present trigger.
Protect that trigger as in Corollary 6 and protect all holes of $A(H)$.
No earlier trigger can become a present witness.

If $g(H)=0$, consider the bits

$$
f_H(t)=g(H\cup[0,t)),\qquad 0\le t\le\lfloor3n/4\rfloor.
$$

All sets queried are proper since $15/64+3/4<1$. The endpoints are
zero and one by assumption and Lemma 5. Let $w$ be the first index with $f_H(w)=1$. Return $w-1$.
No monotonicity of $f_H$ is needed. If $w-1$ were a hole the
arguments at $w-1$ and $w$ would coincide.

Write $H_v=H\cup[0,v)$. Restoring $R_0$ in the original input
restores precisely $R_0\setminus[0,v)$ at this probe.
Protect a certificate for the one at $w$ from Corollary 6,
omitting artificial prefix holes. **All earlier zeros share one
protection set.** For $v<w$, monotonicity of the trigger set
gives $A(H_v)\subseteq A(H_{w-1})$. Protect $A(H_{w-1})\cap H$
at cost $O(u)$ by Lemma 5. At each earlier zero every trigger
is a hole. It is either protected or in the artificial prefix,
and no new trigger can arise. This preserves all earlier zeros
and hence the answer at total cost $O(u)=O(L)$.
Outside the stated range choose the least present coordinate. A
restoration from the range stays in it. $\square$

## 5. From restorations to arbitrary changes

**Proof of Theorem 1.** Set

$$
d=\lceil32(1+\log(1/\alpha))\rceil,\qquad
n=\lfloor (md)^{3/4}(\log m)^{1/4}\rfloor,\qquad
t=\lceil\alpha m\rceil.
$$

Uniformly over the stated range, $d=O(\log\log m)$, $n=o(t)$ and
$md/n\gg\log n$ (the ratio tends to infinity). Assign each physical
coordinate an ordered $d$-tuple of symbols in $[n]$ so that

* any $t$ coordinates together contain more than $7n/8$ distinct symbols,
* each symbol occurs in at most $3md/n$ entries across the tuples.

To see existence, take independent uniform entries. Failure of the first
condition has probability at most

$$
2^n\binom mt(7/8)^{dt}
\le 2^n\big((e/\alpha)e^{-d/8}\big)^t=o(1).
$$

For the second, each occurrence count $Z$ is binomial with mean
$\mu=md/n$. The bound $\mathbb E e^Z\le e^{(e-1)\mu}$ gives failure
probability at most $n e^{-(4-e)\mu}=o(1)$. Fix a successful assignment.

Given nonempty $X$, let $P$ be the union of the symbols carried by
coordinates in $X$. Apply Lemma 7 to $P$ with holes $H=[n]\setminus P$.
Return the first coordinate of $X$ carrying the chosen symbol. This is
a proper colouring on the entire punctured cube.

If $|X|\ge t$ then $|H|<n/8$. Fix one present representative for every
symbol in $P$. This prevents any represented symbol from disappearing,
even if the completed input is very sparse. Next fix absent every
coordinate carrying any of the at most $L$ protected holes in Lemma 7.
The new symbol set can differ only by allowed restorations. Finally fix
all bits carrying the winning symbol, preserving its first present
representative. The number of fixed bits is at most

$$
n+\frac{3md}{n}(L+1)
= n+O\big(md\, n^{-1/3}(\log n)^{1/3}\big)=O(n).
$$

These bits force the original answer against all nonempty completions,
which proves (2). $\square$

## 6. Few colours around each dense input

The next construction uses a different property of a first minimum of
an integer walk. This is the cyclic rotation idea familiar from the
cycle lemma [DM]. We give the details because changing a step by one
has different effects in the two directions.

**Proof of Theorem 2.** Fix integers $b,L\ge2$. On $Lb^r$ bits use
threshold $b^r$. At $r=0$, or on any nonempty input below threshold,
choose the first present position. Otherwise use $b$ consecutive
children of length $Lb^{r-1}$ with supports $X_1,\ldots,X_b$. Put

$$
w_0=0,\qquad w_j=w_{j-1}+|X_j|-b^{r-1},\qquad 1\le j\le b.
$$

Let $p$ be the first index of the minimum height. Recurse in child
$p+1$. Since $w_b\ge0$, we have $p<b$ and the next step is nonnegative,
so the chosen child meets its threshold. This defines a proper colouring.

Write $U_r$ for the maximum number of distinct outputs on single
additions from a centre of weight at least $b^r-1$, and $D_r$ for the
analogous maximum on deletions from weight at least $b^r+1$. These
counts omit the centre, allowing even the empty centre for $U_0$.
Both initial bounds are at most $L$.

*Additions.* Use the walk at the centre even if its weight is one
below threshold. Let $\mu$ be its minimum. Adding in child $j$ raises
the heights starting at $j$ by one. The first minimum of the new walk
occurs at the original first occurrence of $\mu$ or of $\mu+1$.
Indeed if the minimum is in the raised suffix, that suffix must contain
the original first minimum. If it is in the unchanged prefix, the
winning height is at most $\mu+1$, with ties going to the prefix. Thus
there are at most two possible winning children. Each contributes at most
one output when unchanged. If it is itself changed and selected, it
started with at least $b^{r-1}-1$ ones. Hence $U_r\le2+2U_{r-1}$.

*Deletions.* A deletion in child $j$ lowers the heights starting at
$j$ by one. If child $j$ wins afterwards, the first minimum now occurs
at $j-1$. Earlier heights were strictly larger, and heights from $j$
on were strictly larger before the deletion. Thus this child was already
the winner. To remain selected it started with at least $b^{r-1}+1$
ones. Each unchanged child contributes at most one colour, so
$D_r\le b+D_{r-1}$.

Take $L=\lceil\log m\rceil$, $d=\lfloor\sqrt{\log m}\rfloor$ and
$b=\lceil(m/L)^{1/d}\rceil$. Pad with zeros to length $Lb^d$, which
is at most $2m$ for large $m$ since its ratio to $m$ is bounded by
$\exp(d/(m/L)^{1/d})$. Every centre of weight at least $4m/\log m$
then has at least $2b^d$ ones. Its neighbourhood embeds in the padded
one and padded positions cannot win. The number of colours is at most

$$
1+U_d+D_d\le1+(L+2)2^d+L+db=\exp(O(\sqrt{\log m})).
$$

This argument counts each output once even if many flips produce it.
$\square$

## 7. A lower bound from two adjacent layers

Santhanam [S, slide 31] reports a square-root bound for the number of
differently coloured neighbours at half weight. Theorem 3 locates the
changes among additions alone, at any prescribed weight. In particular,
at half weight it sharpens the existential conclusion of [CDM,
Theorem 7.4, p. 51], which gives $\Omega(m^{1/3})$ disjoint sensitive
blocks all in one direction, with the direction unspecified. The
extension rule below is related to majority reconstruction for
low-sensitivity Boolean functions [GNSTW, §5.1].

**Proof of Theorem 3.** Let $a$ be the maximum number of changing
additions at a $t$-set. Suppose $m-t\ge(a+1)^2$. We extend the choices
downwards one layer at a time, preserving properness and the bound
$a$ at each new layer.

At a set $X$ on the next lower layer, group its $k=m-|X|>(a+1)^2$
immediate supersets by their chosen elements. Let their group sizes be
$m_j$, with maximum $k-h$. If two supersets have different choices, at
least one of them changes its choice on passing to their union. Each
such edge belongs to only one pair at this base. Consequently the
number $D$ of disagreeing pairs satisfies

$$
ka\ge D=\tfrac12(k^2-\textstyle\sum_j m_j^2)\ge kh/2,
\qquad D\ge h(k-h).
$$

Thus $h\le2a<k/2$. If $h\ge a+1$, the second inequality gives
$ka\ge(a+1)(k-a-1)$, contradicting $k>(a+1)^2$. The majority label
appears at least twice and therefore belongs to $X$, since each element
outside $X$ occurs in only one immediate superset. Giving $X$ this
label leaves $h\le a$ changing additions. This works independently
at each set of the layer and would eventually assign a member to the
empty set. Thus $m-t<(a+1)^2$, as required. $\square$

For general multi-output functions, [CDM, Theorem 6.1, pp. 41–42]
lower-bounds randomized AND depth at error $1/3$ by one third of
the zero-to-one block sensitivity. Theorem 3 gives a witness using
singletons within the promise. We give the direct expected-cost
argument for any error below $1/2$.

**Corollary 8.** Any randomized positive AND decision tree computing a
fixed choice on the promise $|X|\ge t$ with error $\eta<1/2$ uses at
least $(1-2\eta)\lfloor\sqrt{m-t}\rfloor$ expected queries at some
$t$-set. This applies in particular to ordinary bit queries.

**Proof.** An AND query asks whether $Q\subseteq X$. At the witness
$X$ of Theorem 3 it distinguishes $X$ from $X\cup\{j\}$ only if
$Q\setminus X=\{j\}$. Couple both runs by their coins. For each sensitive
$j$ the outputs must differ with probability at least $1-2\eta$, so the
path at $X$ contains a distinguishing query with at least this
probability. Sum over $j$. $\square$

At half weight this answers the randomized AND question raised in
[CDM, pp. 13–14, model in §6] for every fixed solution of FIND1. The restriction to
positive conjunctions matters in the proof.

## 8. Constraint vectors and general search problems

In [GIPS, Definition 15] the support $\beta(x)$ consists of the constraints
violated by an assignment $x$. Changing one variable can change many
coordinates of $\beta(x)$ at once. Thus the neighbourhood question on
assignments is a separate variant suggested by their proof.

**Proposition 9.** Consider $m$ constraints on Boolean variables, each
of arity at most $k$, such that every assignment violates at least
$\gamma m$ of them, for fixed $k\ge1$ and $\gamma>0$.

1. There is a proper colouring $c$ such that $x\mapsto c(\beta(x))$
   has certificates of size $O_\gamma(km^{3/4}\log^{1/4}m)$ everywhere.
2. There is a possibly different proper colouring for which each assignment
   and its single-variable neighbours have $O_{k,\gamma}(\sqrt m)$ distinct
   outputs.

**Proof.** For part 1 apply Theorem 1 at density $\gamma$ and fix every
variable of every constraint in the certificate for $\beta(x)$. This
preserves all certified bits, hence the output. In particular if there
are $N$ variables and $m=O(N)$, sensitivity and fractional block
sensitivity in the assignment cube are $o(N)$ for fixed $k,\gamma$.

For part 2 fix an integer $q>1/\gamma$. First consider a block of
$s=qa$ positions and a support $D$ of size exactly $a$. Make a walk
with steps $q-1$ on $D$ and $-1$ elsewhere. Its final height is zero,
so the step after the first minimum exists and belongs to $D$. Use that
position as the block's choice. From any fixed $(a-1)$-set $Y$, all
one-element extensions together yield at most $q+1$ choices. Indeed,
an addition raises a suffix of the walk by $q$. If the old minimum was
$\mu$, the new first minimum is located at the original first occurrence
of one of the integer levels $\mu,\ldots,\mu+q$, by the prefix and
suffix comparison of §6.

This bound is sharp for $q,a\ge2$. For any choice rule, the average
number of extensions of $Y$ that choose the newly added point is
$\binom{qa}{a}/\binom{qa}{a-1}=q-1+1/a$, since each $a$-set is counted
exactly once. Some $Y$ therefore has at least $q$ such choices. Either
an old point is also chosen or all $(q-1)a+1\ge q+1$ extensions choose
their new points.

Set $D_0=\lceil\sqrt m\rceil$, and let $W$ contain the variables that
occur in more than $D_0$ constraints. Then $|W|\le km/D_0$. Join two
constraints if they share a variable outside $W$. In this graph every
closed vertex neighbourhood has size at most $kD_0$. Set
$\xi=\gamma-1/q$ and take $a=\lfloor\xi m/(qkD_0)\rfloor$, so that
$s=qa=\Theta_{k,\gamma}(\sqrt m)$ for large $m$ when $q$ is chosen as
a function of $\gamma$. While at least $skD_0$ vertices remain, remove
an independent block of size $s$, available greedily. Fewer than
$skD_0\le\xi m$ constraints remain outside the blocks.

Order the blocks and choose from the first block with at least $a$
violations. At equality use the walk rule, and above it use the first
violation. On arbitrary nonempty supports with no qualifying block
choose the first present coordinate. For actual assignments a block
always qualifies, since otherwise fewer than $m/q+\xi m=\gamma m$
constraints could be violated.

At a fixed assignment, flips in $W$ or in the variables of the winning
block contribute at most $|W|+ks$ colours. Any other flip leaves the
winner's block unchanged and affects at most one constraint per earlier
block. For an earlier block to win, it must pass from $a-1$ to $a$
violations. Its possible outputs number at most $q+1$. Counting the
original output as well gives at most $1+|W|+ks+(q+1)m/s$ colours.
$\square$

Neither argument requires expansion or injectivity of the constraint
vector map. More generally one can apply the sampling step of [GIPS,
proof of Theorem 3] to obtain a certificate bound for promise search.

**Proposition 10.** Suppose a randomized tree of worst-case depth $r$
finds a valid answer on each promised $N$-bit input with probability at
least $2/3$, and a deterministic tree of depth at most $v$ decides
validity of every candidate on every promised input. There is a fixed
choice of valid answers with promise-relative certificates of size
$O((r+v)N^{3/4}\log^{1/4}N)$.

**Proof.** Sample $m=100N$ independent deterministic trees by fixing the
coins. On any promised input the number $F$ of invalid answers satisfies
$\mathbb E 2^F\le(4/3)^m$, so $\Pr[F\ge m/2]\le(4/(3\sqrt2))^m$.
A union bound over at most $2^N$ inputs gives a single list with a
majority of valid answers everywhere on the promise.

Apply Theorem 1 at density $1/2$ to the vector of validity bits. Return
the answer of the selected tree. For each certified bit, fix all input
positions queried on that tree's path and on the verifier's path for its
candidate, including rejections. Also fix the selected tree's own path.
Every promised completion preserves the certified bits, the selected
index and its answer. $\square$

## 9. The remaining query question

[GIPS, Theorem 4(2)] gives an unconditional $\Omega(\sqrt m)$ classical
pseudo-deterministic query lower bound for FIND1. Corollary 8 recovers
that order. See also [BE, §1] and [S, slides 27 and 35] for the question
of a linear bound. For clarity we give a further implication of a recent
preprint, separate from all preceding proofs.

**Proposition 11 (full-degree restriction).** Suppose $c$ is a choice
on sets of size at least $m-z$, where $1\le z<m$. For some $z$-set $T$
and $i\notin T$, the Boolean function
$f(R)=\mathbf1\{c([m]\setminus R)=i\}$ on $R\subseteq T$ has exact
real multilinear degree $z$.

**Proof.** For all $|T|\le z$ and all $i$ let

$$
a(i,T)=\sum_{R\subseteq T}(-1)^{|T|-|R|}
                 \mathbf1\{c([m]\setminus R)=i\}.
$$

Set $A_r=\sum_{|T|=r}\sum_{i\notin T}a(i,T)$. We have $A_0=1$.
For $r>0$ and each such $T$, summing over all $i$ gives zero by
cancellation. For $i\in T$, properness makes the terms with $i\in R$
vanish, giving $a(i,T)=-a(i,T\setminus\{i\})$. Each pair of an
$(r-1)$-set and an outside element occurs once in these omitted terms.
Hence $A_r=A_{r-1}=1$. A nonzero summand at level $z$ is the coefficient
of the degree-$z$ monomial of $f$ by inclusion-exclusion. $\square$

A depth-$d$ deterministic tree has degree at most $d$ by summing its
accepting path indicators. Thus $f$ is evasive, meaning its deterministic
depth is $z$. A randomized algorithm computing $c$ also computes $f$
by a restriction and an output comparison. **Conditional on the claimed
bound in Kothari [K, Theorem 3 and Remark 6]**, this gives
$\Omega(z^{0.51483})$ randomized queries, hence
$\Omega(m^{0.51483})$ for pseudo-deterministic FIND1 by taking
$z=\lfloor m/2\rfloor$. Theorem 3 of that preprint states exponent
$0.5148$ and Remark 6 gives the optimized exponent. The implication
uses a total Boolean function on the restricted face.

Theorem 1 excludes a universal linear lower bound on certificate size
for the canonical function. A linear query lower bound could still
follow from the cost of discovering the answer. Appendix A demonstrates
that phenomenon for one choice rule. It remains open whether **every**
choice on the half-weight promise needs $\Omega(m)$ randomized bit
queries, whether the exponents in Theorems 1 and 3 can be brought
together, and whether the neighbourhood count in Theorem 2 can be
bounded by a constant at fixed density.

## Appendix A. Linear query cost for one short-certificate colouring

**Proposition 12.** For every sufficiently large $m$ there is a proper
colouring with $C(c,X)=O(m^{3/4}\log^{1/4}m)$ at all $|X|\ge m/2$ for
which bounded-error randomized query complexity on that promise is
$\Theta(m)$.

We use the same inner rule as in Lemma 7 and tailor the assignment of
symbols to physical coordinates. The location of the first successful prefix will
distinguish two nearby Hamming layers.

### A.1. A threshold for the first successful prefix

Take $n$ a large power of two. Define

$$
t=3n/8,\quad N=n/8,\quad K=n/16+1,\quad D=\lceil n^{5/12}\rceil,
$$

$$
F=\{t+2,t+4,\ldots,t+n/8-2\},\qquad
S=\{t+n/8+2j:1\le j\le N\}.
$$

Use $H=F\cup Z$ for $Z\subseteq S$ of size $K$ or $K-D$. There are
$n/8$ or $n/8-D$ holes. They are isolated. The length-one estimate in
§2 is exact, since its only positive threshold is one and every term
tests the unique position. Thus a trigger needs two consecutive
preceding holes. We have $g(H)=0$, and after filling the prefix with
holes to form $H'=H\cup[0,t)$ the only possible present trigger is $t$.

On the $K$ layer the longest interval at $t$ contains $n/2-1$ holes
among $n-2$ positions. To shorten it, discard positions starting at
$t+1$ in forward order. Up to the wrap at $n$ this discards at most
half holes, since the first discarded position is present and the holes
are isolated. Beyond the wrap the remaining interval is all holes.
All true densities are therefore at least $1/2$. By Lemma 4(1)
$g(H')=1$ on the entire layer.

On the $K-D$ layer consider **every** prefix $[0,v)$ with
$1\le v\le t$. The only possible present trigger is $v$ since
the ordinary holes are isolated and $t,t+1$ are present. At $t$
the interval of length $7n/8$ has exactly $7n/16-D$ holes.
It omits $n/8-2$ positions from the longest interval, including
the $n/16-1$ holes of $F$. At $v<t$ the count is no larger.
In fact the longest interval loses $t-v$ holes, and translating
the omitted interval $[t+1,t+n/8-1)$ left by $t-v$ loses at
most $t-v$ of its holes. These omitted intervals are disjoint
from their respective artificial prefixes.

The two blocks at length $7n/8$ have term lengths at least $3W/4$.
For any fixed input, the probability that at any such $v$ either
reported fraction exceeds truth by at least $D/(2n)$ is at most

$$
2n^2(4n+1)\exp(-3WD/(8n))=o(1)
$$

by (3), since $WD/n\gg\log n$. Otherwise the upward error is
less than $D$, so no such $v$ triggers. Averaging over the uniform
smaller layer and applying Markov's inequality shows that, with
probability $1-o(1)$ over tables, the fraction of that layer
with a successful prefix by $t$ is $o(1)$. Intersect with the
high-probability guarantees of Lemma 4 and fix such tables.
The selected symbol is below $t$ on the entire larger layer
and at least $t$ on all but a vanishing fraction of the smaller one.

### A.2. Distinguishing the layers

Under equal priors, a tree making at most $\lfloor N/8\rfloor$ membership
queries to uniform $Z$ from the two layers has success at most
$1/2+o(1)$. Fix its coins, omit repeated probes and pad to this many
distinct queries. After $j$ probes and $a$ positive replies on a common
history, the two conditional probabilities of a positive reply are

$$
p=(K-a)/(N-j),\qquad q=(K-D-a)/(N-j).
$$

Both lie in $[1/4,3/4]$ for large $n$. For the transcript laws $P,Q$
in this order, the next likelihood-ratio factor has conditional second
moment under $Q$ equal to $1+(p-q)^2/(q(1-q))$. Iterating gives
$\mathbb E_Q[(P/Q)^2]\le\exp(O(D^2/N))=1+o(1)$. By Cauchy–Schwarz the
total variation distance is $o(1)$, uniformly in the coins. This proves
the assertion and already gives a linear lower bound in $n$ for
deciding whether the selected symbol lies below $t$.

### A.3. Hiding the symbols

Take $n$ to be the largest power of two at most $m^{3/4}\log^{1/4}m$.
Put $B=\lfloor m/(4N)\rfloor$ and
$P_0=[n]\setminus(F\cup S)$, of size $13n/16+1$. Use three kinds of
physical coordinates, in the following order.

1. Each symbol in $P_0$ has a dedicated coordinate carrying only it.
2. Each symbol in $S$ has a separate group of $B$ coordinates, each
   carrying only that symbol.
3. Every remaining coordinate carries 128 independent uniform draws
   from $P_0$.

Fix the draws so that every $m/5$ or more coordinates of the third
kind cover more than $49n/64$ symbols and every symbol has
$O(m/n)$ occurrences overall. The first failure probability is at most

$$
2^n\binom m{\lceil m/5\rceil}(49/52)^{128\lceil m/5\rceil}=o(1)
$$

since $5e(49/52)^{128}<1$. Each symbol of $P_0$ has expected draw count
at most $160m/n$ and the exponential moment argument of §5 bounds the
chance of exceeding $500m/n$ by
$\exp(((e-1)160-500)m/n)$. A union bound suffices. Symbols in $F$
need not occur.

As in §5, use Lemma 7 on the union of represented symbols and return
the first present coordinate carrying the winner. At weight at least
$m/2$, at least $m/2-NB-|P_0|\ge m/5$ present coordinates are of the
third kind. The inner hole count is therefore below $15n/64$. The
certificate argument of §5 costs
$n+O((m/n)(L+1))=O(m^{3/4}\log^{1/4}m)$.

Make all coordinates of the first and third kinds present. A group of
the second kind is empty for a symbol in $Z$, and otherwise has one
present coordinate, uniformly located independently in its group.
All inputs have weight at least $m-NB\ge3m/4$, and the inner holes
are exactly $F\cup Z$. A winning symbol of $P_0$ returns its dedicated
coordinate, so the output always reveals the winning symbol. A
bounded-error algorithm for this colouring would distinguish the two
layers with average success at least $2/3-o(1)$.

Simulate a depth-$q$ algorithm using membership queries to $Z$. Sample
a hidden uniform location in each group, including empty groups.
Only the first probe of a group's hidden location costs a membership
query. Before that hit, conditional on the revealed history including
previous hits, the location is uniform among the remaining slots.
A probe before half of the slots have been tried costs a query with
conditional probability at most $2/B$. At most $2q/B$ groups ever
reach half their slots. Thus the expected number of membership queries
is at most $4q/B$. If $q\le NB/1000$, truncating after
$\lfloor N/8\rfloor$ membership queries loses at most $32/1000$ success
probability by Markov's inequality, contradicting §A.2. Consequently
$q=\Omega(NB)=\Omega(m)$. Reading all bits suffices. $\square$

## Appendix B. A lower bound for the random construction

We now match the upper bound in Theorem 1, including its logarithmic
factor, **for a typical realization at the following parameters**. A different colouring or an exceptional
choice of tables could do better.

**Proposition B.1.** Let $n$ be the largest power of two at most
$m^{3/4}(\log m)^{1/4}$. Use the random tables of Lemma 4 with
independent choices at every position (called a head below), block
and threshold, the selection
rule of Lemma 7, and the projection of §5 with independent uniform
tuples of length $16$. With probability $1-o(1)$ the certificate
bound in Theorem 1 holds at half density and some support of size
exactly $\lceil m/2\rceil$ has $\Omega(m^{3/4}(\log m)^{1/4})$ sensitive additions.

**Proof.** The upper bound follows as in §5, since the probability
of a set of at most $7n/8$ symbols containing at least half the tuples
is at most $2^{n+m}(7/8)^{8m}=o(1)$. We exhibit many additions
that move the first successful prefix across a fixed threshold. Write

$$
a=1/128,\qquad t=(1/2-a)n,\qquad
k=\lfloor c n/\sqrt W\rfloor
$$

with $c>0$ a sufficiently small absolute constant. Write $b=\lceil W\rceil$ for the leading block's term length.

*Candidate inputs.* Put one hole in each adjacent pair of $[t,n/2)$
and all holes on $[n/2,r)$, where $r=n/2+an/2-k$. Let these be
the only holes of $H_0$, so $|H_0|=an-k$. Write
$H_v=H_0\cup[0,v)$ and $T=[r-k,r)$. Take a collection of at least
$\exp(\kappa n)$ such inputs whose pair choices differ in at least
$an/8$ pairs between any two, for a constant $\kappa>0$. Greedily
deleting Hamming balls of relative radius $1/4$ in $an/2$ bits
suffices by the binomial tail bound.

At every $i\in T$, the leading block of length $n/2$ behind $i-1$
lies inside $[0,r)$ and contains the whole pair region. Its true
fraction of holes at $H_t$ is $p=1-a$. Call a candidate a **hit**
if at all $k$ such heads the block accepts the grid threshold

$$
\tau=p+(2k+2)/(n/2).
$$

On the simultaneous no-underestimation event of Lemma 4 this makes
all these heads trigger. Indeed the list first traverses terminal
holes, then pairs with imbalance at most one on partial pairs, then
prefix holes. The initial stretch has enough holes to cover the
imbalance. A deficit relative to half can occur only after $n/2$
entries. At length $n-2$ the deficit is $k+1$, since the two omitted
positions are holes. At most $k$ terminal holes follow the intervening
run of present positions. Thus the largest deficit is at most
$k+1+k/2$. Every potentially deficient prefix uses this same leading
block, whose excess of $2k+2$ suffices.

*Second moment.* For one head the hit probability is
$q=1-(1-p^b)^{M_\tau}\ge\exp(-C b k/n)$ for an absolute $C$.
Indeed $q\ge 1-\exp(-4n(p/\tau)^b)$, $\log(\tau/p)=O(k/n)$
and $bk/n\gg\log n$. For distinct candidates the fraction $w$
of positions in the leading block that are holes in both is at most
$p-a/4$. The joint probability at one head is

$$
1-2(1-p^b)^{M_\tau}+(1-2p^b+w^b)^{M_\tau}
\le q^2+M_\tau w^b \le q^2+\exp(-\Omega(b)).
$$

For the first inequality compare with $(1-p^b)^2$ before taking
the last power, using the derivative bound $M_\tau$ on $[0,1]$.
By independence over the $k$ heads, the joint probability for
two hits is at most $(1+o(1))q^{2k}$ uniformly over pairs, since
$k\exp(-\Omega(b))/q^2=o(1)$. The mean hit count is at least
$\exp(\kappa n-Cbk^2/n)$, exponentially large for small enough
$c$. Thus the variance is little-oh of the squared mean. With
high probability the hit count is at least half its mean.

*Excluding earlier successes.* For any fixed input and head,
except with probability at most $n^{-10}$, every sampled block
overestimates its fraction by at most $30\log n/b_s$, by (3).
The combined excess on the longest interval is then at most
$O(n R\log n/W)+n/R^2=o(k)$ by $s/b_s\le n/W$.

Condition on a fixed candidate being a hit. At $H_t$ the true
longest count is at most $n/2-k$. All heads outside $T$ therefore
fail with high probability since their tables are independent of
the hit. They also fail at every earlier prefix by monotonicity.
The targets themselves are holes at all these probes. Thus
$g(H_v)=0$ for every $v\le t$.

We need $A(H_0)$ empty so the restored inputs also start at zero.
For each target the estimates other than its leading block are
independent of the hit and have combined excess $o(k)$ on the
longest interval with high probability. The probability the
leading block overestimates its fraction at $H_0$ by at least
$a$ is at most $\operatorname{poly}(n)e^{-ab}$ before conditioning.
Conditioning costs at most $1/q$ by independence across heads.
The resulting bound is $o(1/n)$. Since $|H_0|=an-k$, a union
bound gives failure of every target test at $H_0$ with high
probability.

The expected number of hits failing these checks is $o(1)$ times
the mean hit count. Markov's inequality and the second moment bound
give a hit passing both checks with high probability. Intersect this
event with the unconditional simultaneous guarantees of Lemma 4.

Restoring any $i\in T$ leaves the initial trigger set empty.
At $t$ the restoration turns the zero into a one because the test
at $i$ never reads $i$. The original selected symbol $y$ is at
least $t$ and every new selected symbol is strictly below $t$.

*Changing the physical output.* Fix one successful $H_0$ and $y$
using only the inner tables. Put $P=[n]\setminus H_0$ and initially
take all physical positions whose tuples lie in $P$. With high
probability there are more than $0.8m$ of them, since
$(1-a)^{16}>0.8$. For every symbol in $P$ other than $y$, some
tuple uses that symbol and lies entirely in $P\setminus\{y\}$.
Also some tuple uses $y$ and lies entirely in $P\cap[t,n)$.
Each event has probability $\Omega(1/n)$ per tuple by prescribing
the first entry, and $m/n\gg\log n$. Keep one such tuple for $y$
and delete all other present positions carrying $y$. This costs
$O(m/n)$ positions with high probability by §5. The represented
set is still $P$ and the old output carries only symbols at least $t$.

Retain one present representative for each symbol of $P$ and
pad this selection with other present positions to size exactly
$\lceil m/2\rceil$. This keeps the represented set and the unique
representative of $y$ unchanged.

By binomial concentration, $\Omega(mk/n)$ tuples start in $T$ and
have all remaining entries in $P$. Each was absent and adding it
restores exactly one target. The old physical position cannot win
because the new selected symbol is below $t$. This proves the
claimed bound since $mk/n=\Theta(m^{3/4}(\log m)^{1/4})$. $\square$

## Research status and use of AI

This is a research draft. The constructions and proofs were developed
with substantial AI assistance, including automated exploration, drafting,
source checks and independent reviews of the proofs in this draft.
The manuscript has
not been peer reviewed or formally verified. Priority is unconfirmed.
The conditional implication in §9 is the only use of [K].

## References

- **[BE]** Shalev Ben-David and M. H. Ebtehaj.
  [Faux Determinism](https://doi.org/10.4230/LIPIcs.CCC.2026.39).
  CCC 2026, LIPIcs 383, article 39, §1.
- **[CDM]** Arkadev Chattopadhyay, Yogesh Dahiya and Meena Mahajan.
  [Pseudo-Deterministic Query Complexity of Search Problems](https://doi.org/10.1007/s00037-025-00266-7).
  *computational complexity* 34, article 20 (2025), pp. 6, 13–14,
  41–42, 49–51, Definition 7.1 and Theorems 6.1 and 7.4.
  [Journal text](https://www.researchgate.net/publication/397424706_Pseudo-Deterministic_Query_Complexity_of_Search_Problems).
- **[DM]** Aryeh Dvoretzky and Theodore S. Motzkin.
  [A Problem of Arrangements](https://doi.org/10.1215/S0012-7094-47-01423-3).
  *Duke Mathematical Journal* 14 (1947), 305–313. Historical reference
  for the cycle lemma.
- **[GIPS]** Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi and
  Rahul Santhanam.
  [On the Pseudo-Deterministic Query Complexity of NP Search Problems](https://doi.org/10.4230/LIPIcs.CCC.2021.36).
  CCC 2021, LIPIcs 200, article 36, §§1.2, 2–5 and 7.
  [Colouring statements, pp. 36:11–12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.36/LIPIcs.CCC.2021.36.pdf#page=11).
- **[GNSTW]** Parikshit Gopalan, Noam Nisan, Rocco A. Servedio, Kunal
  Talwar and Avi Wigderson.
  [Smooth Boolean Functions Are Easy: Efficient Algorithms for Low-Sensitivity Functions](https://arxiv.org/pdf/1508.02420v1).
  ITCS 2016. Section 5.1 of the linked version.
- **[K]** Robin Kothari.
  [Deterministic vs. randomized query complexity](https://arxiv.org/pdf/2612.04325v1).
  arXiv:2612.04325v1, preprint (2026), Theorems 2–3 and Remark 6.
- **[OW]** Ryan O'Donnell and Karl Wimmer.
  [Approximation by DNF: Examples and Counterexamples](https://www.cs.cmu.edu/~odonnell/papers/approx-by-dnf.pdf#page=6).
  ICALP 2007. Section 2, proof of Theorem 2.1 of the linked version.
- **[S]** Rahul Santhanam.
  [Pseudodeterminism for Queries and Communication](https://www.icts.res.in/sites/default/files/seminar%20doc%20files/Pseudodeterminism%20for%20Queries%20and%20Communication.pdf#page=31).
  [ICTS, Circuits, Communication, and Proofs](https://www.icts.res.in/program/ccp/talks),
  August 2026, slides 27, 31 and 35. Seminar slides.
