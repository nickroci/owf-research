# The logarithmic term in classical privacy amplification under two total variation criteria

Draft of 18 December 2026, version 1.

**Status.** Draft for discussion. The two proof arguments each passed two automated
reviews with minor repairs. The combined draft received a further automated
read. The revisions have not been independently rechecked. There has been
no external peer review or formal proof verification. Priority is unverified.
The proposed contribution is the bounded remainder with classical side
information and the distinction between the two criteria at logarithmic order.
We use established techniques from universal hashing and probability.

## Abstract

How many nearly uniform bits can one extract from independent copies of a finite classical
source when an observer knows the public seed and has side information? We study total
variation distance to a uniform output independent of the observer. With the observer's
actual marginal as the reference, the optimal length at fixed error $\varepsilon$ is

$$
nH+\sqrt{nV}\,\Phi^{-1}(\varepsilon)+O(1),
$$

where $H$ and $V$ are the mean and variance of the conditional information density.
If the reference marginal can be optimized and $V>0$, the length gains
$\tfrac{1}{2}\log n$ up to bounded error exactly when every conditional source is uniform
on its support. In all other cases the gain is bounded. The expansions hold for optimal
deterministic functions and for every prescribed family of two-universal hashes with a
public seed. The proof bounds the error directly. Its main step uses the mass of large
conditional atoms to control the excess contributed by the smaller atoms.

## 1. Two choices of reference distribution

Let $(X,Y)$ have a fixed joint law on finite alphabets. The extractor sees $X^n$ and the
observer sees $Y^n$, where the pairs are independent copies of $(X,Y)$. A random function
$F$ from $\mathcal X^n$ to $[M]=\{1,\ldots,M\}$ is drawn independently of the source and
made public. Write $S=F(X^n)$ and let $U_M$ denote the uniform law on $[M]$.
The distribution of functions is **two-universal** if

$$
\Pr[F(x)=F(x')]\le 1/M \qquad (x\ne x').
$$

We use total variation in the convention

$$
d(P,Q)=\tfrac{1}{2}\sum_z |P(z)-Q(z)|=\sum_z (P(z)-Q(z))_+,
\qquad r_+=\max(r,0).
$$

The two criteria are

$$
\begin{aligned}
\Delta &= d(P_{S,F,Y^n},U_M\times P_{F,Y^n}),\\
\Delta_* &= \min_Q d(P_{S,F,Y^n},U_M\times Q_{F,Y^n}).
\end{aligned}
$$

In the definition of the second distance, $Q$ ranges over all probability
laws on the seed and side-information alphabets. The first distance averages the conditional distance to uniform over the actual seed
and side information. In the second, the choice of $Q$ affects only the comparison
distribution. The real source and seed law stays fixed even when the ideal seed law varies.
Our conclusions for $\Delta_*$ also hold if the minimization is restricted to
$Q_{F,Y^n}=P_F\times Q_{Y^n}$.

All logarithms are binary except $\ln$. Evaluate logarithms only at points of positive
probability. Put

$$
\begin{aligned}
J&=-\log P_{X\mid Y}(X\mid Y), &
I&=-\log P_{X^n\mid Y^n}(X^n\mid Y^n)=\sum_{j=1}^n J_j,\\
H&=\mathbb E J, &
V&=\operatorname{Var}(J), &
v&=\mathbb E[\operatorname{Var}(J\mid Y)].
\end{aligned}
$$

Here $J_j$ is the information in the $j$th pair. The distinction between $V$ and $v$
matters because

$$
V=v+\operatorname{Var}(\mathbb E[J\mid Y]).
$$

In particular $v=0$ precisely when, for every $y$ of positive probability, all positive
conditional probabilities $P_{X\mid Y}(x\mid y)$ are equal. Their common value may
depend on $y$.

For example, let $Y$ be a fair bit. Given $Y=0$ let $X$ be constant, and given $Y=1$
let $X$ be a fair bit. Then $J=Y$, so $H=1/2$, $V=1/4$ and $v=0$. The observer knows
the exact size of the conditional support. This is the case where the logarithmic term
changes. For a biased nonconstant binary $X$ independent of $Y$, we have $V=v>0$
and the two lengths agree up to bounded error.

## 2. Main results

Write $k=\log M$ and let $\Phi$ be the standard normal distribution function.

**Theorem 1 (error at a given length).** Suppose $V>0$. For every fixed $K>0$,
uniformly over $|k-nH|\le K\sqrt n$ and all two-universal families,

$$
\begin{aligned}
\Delta &= \Pr[I\le k]+O(n^{-1/2}),\\
\Delta_* &= \Pr[I\le k-\tfrac{1}{2}\mathbf{1}_{\{v=0\}}\log n]+O(n^{-1/2}).
\end{aligned}
$$

The lower bounds in Theorem 1 hold for every independent random function, including deterministic
functions. The constants may depend on the source law and $K$. The estimates for
$v>0$ need not be uniform as $v$ approaches zero. Each probability
$\Pr[I\le s]$ can be replaced by $\Phi((s-nH)/\sqrt{nV})$ with the same order of error.

**Theorem 2 (length at a given error).** Fix $0<\varepsilon<1$. Let
$\ell_n(\varepsilon)$ and $\ell_{n,*}(\varepsilon)$ be the largest $\log M$ with
error at most $\varepsilon$ under the respective criteria. In each case one can
optimize over deterministic functions or prescribe a two-universal family at every
output size. Under either convention, if $V>0$ then

$$
\begin{aligned}
\ell_n(\varepsilon)
  &=nH+\sqrt{nV}\,\Phi^{-1}(\varepsilon)+O(1),\\
\ell_{n,*}(\varepsilon)
  &=nH+\sqrt{nV}\,\Phi^{-1}(\varepsilon)
    +\tfrac{1}{2}\mathbf{1}_{\{v=0\}}\log n+O(1).
\end{aligned}
$$

If $V=0$ both lengths are $nH+O(1)$. All length estimates remain valid with $M$
restricted to powers of two. The guarantees for a public seed are averages over its
law. They give no worst-seed guarantee. The lower bounds on error hold
even when the comparison marginal is allowed to correlate the public
seed and the side information in the optimized criterion.

For intuition, in the fair-bit example of Section 1 an observer sometimes
sees a support smaller than the requested output alphabet. The optimized
reference can assign extra mass to such observations. Covering observations
that fall $j$ bits short costs a factor of $2^j$. Each bin of central
support sizes has probability of order $1/\sqrt n$, so a constant budget
reaches about $\tfrac{1}{2}\log n$ bits into this range. Section 5 makes
this calculation precise.

The proof compares the probability of an input atom with $1/M$. Large atoms
already account for most of the error. To show that the remaining error is small,
we first work at a fixed value of $Y^n$. The difficult case is when very little
conditional mass lies in the large atoms. Section 4 controls this case by tilting
the conditional distribution. Section 5 shows how optimizing the marginal changes
the comparison when conditional supports are uniform.

## 3. Bounds at fixed side information

Fix $Y^n=y$ of positive probability and write $p_x=P_{X^n\mid Y^n}(x\mid y)$.
In this section probabilities and expectations over $X^n$ are conditional on $y$.
Call an atom **heavy** if $p_x\ge 1/M$ and **light** otherwise. Put

$$
a=\Pr[I\le k\mid y],\qquad
u=\mathbb E[2^{k-I}\mathbf{1}_{\{I>k\}}\mid y].
$$

Let $D_y$ be the expected distance of the output from uniform given $y$, averaging
the distance over $F$. Thus $\Delta=\mathbb E[D_{Y^n}]$.

**Lower bound.** For every fixed function, the image of the heavy atoms has output
probability at least $a$. Its uniform probability is at most the number of heavy
atoms divided by $M$. Consequently

$$
D_y\ge a-\mathbb E[2^{I-k}\mathbf{1}_{\{I\le k\}}\mid y].
\tag{1}
$$

**Upper bound.** Let $W_j$ be the mass of light atoms mapped to $j$. On expanding
$\sum_j W_j^2$, a pair of different atoms contributes only when their images
coincide. Two-universality and $\sum_j W_j=1-a$ give

$$
\begin{aligned}
\mathbb E_F\sum_j\left(W_j-\frac{1-a}{M}\right)^2
&=\mathbb E_F\sum_j W_j^2-\frac{(1-a)^2}{M}\\
&\le \sum_{x\ {\rm light}} p_x^2
=\frac{u}{M}.
\end{aligned}
\tag{2}
$$

Adding the heavy atoms increases the total positive excess over $1/M$ by at most
$a$. For the light mass alone, the level $1/M$ is higher than its average across
cells by $a/M$. When $a>0$, apply $(z-r)_+\le z^2/(4r)$ for $r>0$ with
$z=W_j-(1-a)/M$ and $r=a/M$. From (2),

$$
D_y\le a+\mathbb E_F\sum_j(W_j-1/M)_+\le a+\frac{u}{4a}.
\tag{3}
$$

When $a=0$ we can always use $D_y\le 1$. We will also use (2) with all atoms included, centering the cell masses at $1/M$.
For a uniform conditional source on $N$ points, Cauchy–Schwarz then gives

$$
D_y\le \tfrac{1}{2}\sqrt{M/N}.
\tag{4}
$$

## 4. The actual marginal

Assume throughout this section that $V>0$. We use the Berry–Esseen inequality
for sums of independent variables. For a sum with variance $\sigma^2>0$,
the distribution function after centering and scaling differs from $\Phi$
by at most an absolute constant times the sum of the third absolute centered
moments divided by $\sigma^3$. For $I$, the summands are bounded and
$\sigma^2=nV$. Thus

$$
\sup_s\left|\Pr[I\le s]-\Phi\left(\frac{s-nH}{\sqrt{nV}}\right)\right|
=O(n^{-1/2}).
\tag{5}
$$

In particular, every interval of length one, including its endpoints, has
probability $O(n^{-1/2})$. This follows by taking differences of distribution
functions, using a left limit for an included lower endpoint. Summing over
$(k-j-1,k-j]$ for integers $j\ge0$ with weights $2^{-j}$ gives

$$
\mathbb E[2^{I-k}\mathbf{1}_{\{I\le k\}}]=O(n^{-1/2}).
$$

Averaging (1) proves the lower bound for $\Delta$.

### 4.1 Uniform conditional supports

If $v=0$, each $y$ determines $I=i(y)$ and the conditional support has size
$2^{i(y)}$. Bound $D_y$ by one when $i(y)\le k$. Otherwise (4) bounds it by
$\tfrac{1}{2} 2^{(k-i(y))/2}$. Summing over unit intervals to the right of $k$
with weights $2^{-j/2}$ gives the required upper bound
$\Delta\le\Pr[I\le k]+O(n^{-1/2})$.

### 4.2 Positive conditional variance on average

Suppose $v>0$. For each $y$ put
$\mu=\mathbb E[I\mid y]$ and $\sigma^2=\operatorname{Var}(I\mid y)$.
For a small constant $\delta>0$ to be chosen, retain those $y$ satisfying

$$
\sigma^2\ge nv/2,\qquad \mu-k\le\delta n.
\tag{6}
$$

The excluded probability is exponentially small. Indeed, the conditional means
and variances are sums of bounded independent functions of the letters of $Y^n$,
with expectations $nH$ and $nv$. Since $|k-nH|\le K\sqrt n$, violations of (6)
require deviations of order $n$ for sufficiently large $n$.

We show that on the retained set

$$
\frac{u}{a}=O\left(\frac1{\sqrt n}+\frac{(\mu-k)_+}{n}\right).
\tag{7}
$$

The argument also proves $a>0$ there for all sufficiently large $n$.
A direct normal approximation to $a$ can have an error larger than $a$ itself.
We therefore move the conditional mean to the cutoff before estimating the ratio.

For $-1/2\le t\le0$ define a new conditional law by

$$
\frac{dP_t}{dP(\cdot\mid y)}=\frac{2^{t(I-k)}}{Z_t},
\qquad Z_t=\mathbb E[2^{t(I-k)}\mid y].
$$

The summands of $I$ remain independent. Their individual density ratios are
bounded above and below by positive constants because the one-letter information
is bounded. Since variance is the minimum mean squared distance to a constant,
(6) implies

$$
cn\le\operatorname{Var}_t(I)\le Cn
$$

for positive constants $c,C$ independent of $y,t,\delta$. Berry–Esseen gives
a distribution function error at most $B/\sqrt n$ under each tilt, with $B$
also independent of these choices. In particular every unit interval has
$P_t$-probability $O(n^{-1/2})$.

If $\mu\le k$, take $t=0$. Then $a\ge1/2-B/\sqrt n$. Summing unit intervals
above $k$ gives $u=O(n^{-1/2})$, proving (7) in this case.

Suppose $\mu>k$. Choose $0<t_0\le1/2$ sufficiently small as specified below,
then choose $\delta<c(\ln 2)t_0$. Differentiating the tilted mean gives

$$
\frac{d}{dt}\mathbb E_t I=(\ln 2)\operatorname{Var}_t(I).
$$

By (6) some $t\in[-t_0,0)$ therefore satisfies $\mathbb E_t I=k$ and

$$
|t|\le\frac{\mu-k}{cn\ln 2}.
\tag{8}
$$

Under this tilt,

$$
\frac{u}{Z_t}
=\mathbb E_t[2^{-(1+t)(I-k)}\mathbf{1}_{\{I>k\}}]
=O(n^{-1/2}),
$$

by geometric summation since $1+t\ge1/2$. To bound $a/Z_t$ from below put

$$
w=\frac{\sqrt n}{1+|t|\sqrt n}.
$$

On $[k-w,k]$ the factor $2^{-t(I-k)}$ is at least $1/2$. The normal distribution
with the tilted mean and variance gives this interval probability at least
$c_1 w/\sqrt n$ for some $c_1>0$. Indeed $w\le\sqrt n$ and the standard
deviation lies between $\sqrt{cn}$ and $\sqrt{Cn}$. Thus

$$
\frac{a}{Z_t}
\ge \tfrac{1}{2} P_t[k-w\le I\le k]
\ge \frac{c_1w-2B}{2\sqrt n}
\ge \frac{c_1w}{4\sqrt n}.
$$

For the last inequality choose $t_0$ so small that $1/(2t_0)\ge4B/c_1$.
Then $w\ge1/(2t_0)$ for all sufficiently large $n$. The constants $B,c_1$
were obtained on the full interval $[-1/2,0]$, before choosing $t_0$ or $\delta$.

Dividing the bounds gives $u/a=O(1/w)$, which proves (7) by (8). Finally,

$$
\mathbb E|\mu-k|\le\sqrt{\operatorname{Var}(\mu)}+|nH-k|
\le\sqrt{nV}+K\sqrt n.
$$

Average (3) using (7) on the retained set and the bound one elsewhere.
This proves the claimed upper bound for $\Delta$.

## 5. Optimizing the marginal

The converse must now hold even when $Q$ puts most of its probability on a
small set of seed and side information pairs. We use an event whose uniform
output probability is small **for each pair**.

### 5.1 Positive conditional variance on average

Suppose $v>0$. For each seed $f$ and each $y$ with
$\operatorname{Var}(I\mid y)\ge nv/2$, take the event that the output belongs
to the image under $f$ of the heavy conditional atoms. Use the empty event for
all remaining pairs, including $y$ of zero probability. The true probability
of the resulting event is at least $\Pr[I\le k]-e^{-\Omega(n)}$ by concentration
of the conditional variance.

For each included $y$ the image occupies at most the fraction

$$
\mathbb E[2^{I-k}\mathbf{1}_{\{I\le k\}}\mid y]=O(n^{-1/2})
$$

of the output alphabet. This follows from the conditional Berry–Esseen estimate
at $t=0$ and the geometric sum to the left of $k$. Only the variance condition
is needed for this estimate. Every reference $U_M\times Q_{F,Y^n}$ therefore
assigns the event probability $O(n^{-1/2})$. Taking the difference proves
the lower bound for $\Delta_*$. The upper bound follows from $\Delta_*\le\Delta$.

### 5.2 Uniform conditional supports

Suppose $v=0$ and $V>0$. Write $i=i(y)$ and $N=2^i$ for the log size and size
of the conditional support. Put $s=k-\tfrac{1}{2}\log n$. Whenever $i\le s$,
take the entire image of that support under the given function. Elsewhere
take the empty event, including for observations of zero probability. Its true probability is $\Pr[I\le s]$ and its reference
probability is at most $1/\sqrt n$ for every $Q$, because $N/M\le1/\sqrt n$
on the selected pairs. This proves the converse.

For the upper bound we construct one reference marginal on $Y^n$ shared by
all seeds. Write $p(y)=P_{Y^n}(y)$. Set $b=s+A$ for a positive constant $A$
to be chosen, with $n$ large enough that $b<k$. Assign preliminary masses

$$
q_0(y)=
\begin{cases}
p(y) & i\ge k,\\
p(y)M/N & b\le i< k,\\
0 & i<b.
\end{cases}
$$

Assign zero to points outside the support. The middle range costs at most

$$
\mathbb E[2^{k-I}\mathbf{1}_{\{b\le I<k\}}]
=O(2^{k-b}/\sqrt n)=O(2^{-A}),
$$

by (5) and summation over unit intervals starting at $b$. The mass available
after the first allocation is $\Pr[I<k]$. By (5) it is bounded below by a
positive constant uniformly in the central window for sufficiently large $n$.
We can therefore fix $A$ so the total preliminary mass is at most one.
Distribute any remainder arbitrarily to obtain $Q_{Y^n}$. Increasing the
reference masses only reduces the sum of positive excesses. Once normalized,
that sum equals the total variation distance.

We estimate the excess over the preliminary masses separately in each range.

* For $i\ge k$, (4) gives expected excess at most
  $\tfrac{1}{2} p(y)2^{(k-i)/2}$. Summing over $y$ costs $O(n^{-1/2})$ by (5).
* For $b\le i<k$, each output cell has reference mass $p(y)/N$ given the seed.
  If $m_j$ inputs from the support land in cell $j$, the excess summed over
  cells is
  $$
  \frac{p(y)}{N}\sum_j(m_j-1)_+
  \le\frac{p(y)}{N}\sum_j\binom{m_j}{2}.
  $$
  Each unordered pair collides with probability at most $1/M$. The expected
  excess is therefore at most $p(y)(N-1)/(2M)$. Summing over unit intervals
  to the left of $k$ with weights bounded by $2^{i-k}$ costs $O(n^{-1/2})$.
* For $i<b$ the total contribution is at most $\Pr[I<b]$.

Since $b-s=A$ is constant, (5) gives
$\Pr[I<b]\le\Pr[I\le s]+O(n^{-1/2})$. This completes Theorem 1.
Both upper bounds use a reference of the form $P_F\times Q_{Y^n}$.

## 6. From error to output length

Suppose first that $V>0$. Write $d_n=0$ for the actual marginal and
$d_n=\tfrac{1}{2}\mathbf{1}_{\{v=0\}}\log n$ for the optimized marginal.
Put $z=\Phi^{-1}(\varepsilon)$ and

$$
k_0=nH+\sqrt{nV}\,z+d_n.
$$

Choose $K>\sqrt V\,|z|+1$. For any fixed $D>0$, the lengths $k_0\pm D$
lie in this window for large $n$. Theorem 1 and (5) compare the error there
with $\Phi(z\pm D/\sqrt{nV})$ to within $O(n^{-1/2})$. Since the normal
density at $z$ is positive, choosing $D$ sufficiently large gives achievability
below the center and a converse above it. Rounding outward to integer bit
lengths changes the displacement by at most one.

For clarity, the converse extends to all larger sizes even if the prescribed
families at different sizes are unrelated. For the actual marginal the
average of (1) is $\mathbb E[(1-2^{I-k})_+]$, nondecreasing in $k$.
For the optimized marginal the events in Section 5 give lower bounds
$\Pr[I\le k]-O(n^{-1/2})$ when $v>0$ and
$\Pr[I\le k-\tfrac{1}{2}\log n]-1/\sqrt n$ when $v=0$. Their error constants
are independent of $k$, by the uniform interval estimates. These bounds
are also nondecreasing in $k$.

The achievability proof bounds the average over seeds for a single choice of
reference marginal on $Y^n$. Some fixed seed attains at most this average,
which gives deterministic achievability. For integer $k$, one can always
choose a two-universal family by encoding $\mathcal X^n$ injectively into
binary vectors and multiplying by a uniform binary matrix with $k$ rows.
Each independent row annihilates any fixed nonzero difference with
probability $1/2$.

Finally, if $V=0$, the conditional distribution is uniform on exactly
$2^{nH}$ points for every $y$ in the support. The image event for all such
$y$ gives the lower bound $1-2^{nH-k}$ on either error. Bound (4) gives
the upper bound $\tfrac{1}{2} 2^{(k-nH)/2}$ for two-universal hashing.
At fixed error these yield $nH+O(1)$, using the single output symbol
when necessary. This proves Theorem 2.

## 7. Relation to earlier bounds

**Fixed reference.** [Watanabe and Hayashi, ISIT 2013, Theorem 3](https://arxiv.org/pdf/1211.5252#page=3)
give the Gaussian expansion for fixed total variation with an
$O(\log n)$ remainder. The manuscript of [Hayashi, Section III,
Proposition 2 (16) and Theorem 1 (24)](https://arxiv.org/pdf/1811.00262#page=6)
already implies the fixed-reference converse to within $O(1)$ for his
operational length. The achievable lower estimates in (25) and (26)
include logarithmic losses of $\log n$ and $\tfrac{1}{2}\log n$,
respectively. Our proposed improvement here is achievability to within
$O(1)$ with classical side information, even for a prescribed
two-universal family. Related estimates appear in
[Hayashi and Watanabe, Lemma 26](https://arxiv.org/pdf/1503.04371#page=20)
and [Anshu, Berta, Jain and Tomamichel, Theorem 5 (96)](https://arxiv.org/pdf/1807.05630#page=15).

The preprint of [Regula and Tomamichel, Corollary 24 (148)](https://arxiv.org/pdf/2603.04493#page=38)
reports a logarithmic remainder for the more general setting of
quantum side information under trace distance. The conditional
calculations in Sections 3–5 here use a classical side variable.

[Hayashi, Theorem 25](https://arxiv.org/pdf/1309.1596#page=16)
treats the second-order rate for almost dual universal hashing.
A particularly close method occurs in [Yang, Schaefer and Poor,
Appendix VII, equations (268)–(273)](https://arxiv.org/pdf/1706.03866#page=47).
Their bound for a binary symmetric wiretap channel keeps the contribution
from the larger terms inside a second-moment estimate. See also their
[Theorem 19 and Remark 7](https://arxiv.org/pdf/1706.03866#page=31)
for the bounded remainder in total message length. We make no novelty
claim for that use of the second moment. In our setting the conditional
mass $a$ can vary with $y$ and be very small. The change of measure in
Section 4 controls the resulting ratio uniformly on the retained set.

**Optimized reference.** [Hayashi and Watanabe, Remark 5,
equations (180)–(182)](https://arxiv.org/pdf/1503.04371#page=19)
already discuss agreement through second order for deterministic extraction
with optimized reference. The preprint of [Berta, Cheng and Tomamichel,
Corollary 4](https://arxiv.org/pdf/2609.11794#page=9) reports the same
Gaussian second-order profile for the two total variation criteria.
Its [conclusion](https://arxiv.org/pdf/2609.11794#page=23) discusses
third-order control. Our proposed refinement is that the two lengths
differ by at most a bounded amount for $v>0$, while for $v=0<V$ the
difference is $\tfrac{1}{2}\log n+O(1)$. This argument is specific to
total variation and makes no claim for other divergence criteria.

**Without side information.** There is a close special case in the preprint
of [Regula and Cheng, Proposition 3 and Corollary 4 (48)](https://arxiv.org/pdf/2611.33270#page=13).
For a deterministic map chosen for the source, their claimed bound
is $a+u$ in the notation of Section 3. The unit-interval
estimate of Section 4 then gives a bounded length remainder when there
is no side information and $V>0$. This last deduction is our reading
of their bound. We make no priority claim for that special case.
Our proof concerns side information and works in expectation for every
prescribed two-universal family. It does not depend on the cited preprints.

These are information-theoretic statements for a fixed finite classical source.
They do not decide the existence of computational one-way functions.
