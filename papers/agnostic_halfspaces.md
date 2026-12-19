# Agnostic query learning of halfspaces and ordered branching programs

Draft of 19 December 2026, version 0.2.

**Status.** This draft was developed with substantial AI assistance.
Two independent automated reviewers checked the argument and two
others checked version 0.1 of this manuscript. Version 0.2 incorporates
clarifications on attribution and numerical precision. The results
have no external peer review or formal verification. Priority is
unverified.

## Abstract

Let $f$ be an arbitrary Boolean function on $n$ bits. We give a
randomized membership-query algorithm that, under the uniform
distribution, achieves error within $\varepsilon$ of the best
halfspace in time polynomial in $n$ and $1/\varepsilon$. The
hypothesis is improper. The algorithm competes more generally with
every Boolean function whose prefix versus suffix matrices in a given
order have rank at most $r$, in time polynomial also in $r$.
This includes ordered branching programs of width $r$.
The key is to compress a bounded gradient, which may itself have
large rank. At each cut we estimate a small second-moment matrix by
querying two inputs with a shared suffix. Discarded directions have
small correlation with every low-rank comparator. The retained
directions give an efficiently evaluable step for convex optimization.

## 1. The question

Use the uniform measure on $\{0,1\}^n$ and labels in $\{-1,1\}$.
A membership query returns $f(x)$ for an input of the learner's
choice. Throughout, $f$ is one fixed arbitrary labeling. For a class
$\mathcal C$ let $\mathrm{OPT}_{\mathcal C}$ be the minimum of
$\Pr[f(x)\ne h(x)]$ over $h\in\mathcal C$.

For precision, the accuracy and confidence parameters below can
be taken dyadic by rounding down to powers of two at the outset.

**Theorem 1.** For $0<\varepsilon,\eta<1$ and any fixed positive
integer $k$, a randomized algorithm with query access to $f$ outputs,
with probability at least $1-\eta$, a classifier of error at most
$\mathrm{OPT}_{\mathcal C}+\varepsilon$, where $\mathcal C$ consists
of all Boolean functions of $k$ affine halfspaces. Running time,
query complexity and hypothesis evaluation time are polynomial in
$n,1/\varepsilon,1/\eta$ for fixed $k$. Evaluation uses no further
oracle calls.

For $k=1$ this answers the halfspace question in the opening of
[Gopalan, Kalai and Klivans (COLT 2008, Open Problems, pp. 515–516)](https://www.cs.utexas.edu/~klivans/q3a.pdf)
under their definition, which permits an arbitrary hypothesis. The
change from sign inputs to binary inputs preserves affine halfspaces.
Their main question concerns polynomial-size DNF and remains open here.

[De, Mossel, Nadimpalli and Neeman, Theorem 1](https://arxiv.org/pdf/2611.02344#page=4)
report in their preprint a **proper** learner for halfspaces with
polynomial query complexity and real-RAM running time $\mathrm{poly}(n)+2^{\mathrm{poly}(1/\varepsilon)}$.
Theorem 1 above gives polynomial dependence on inverse accuracy while
allowing a more general output. It leaves the analogous polynomial-time
proper question unresolved.

For a real function $h$ write $H_j$ for the matrix with entries
$h(xy)$ indexed by $j$-bit prefixes and $(n-j)$-bit suffixes. The bit
order is given. Write $\mathcal D_r$ for the functions of uniform
$L^2$ norm at most one with $\operatorname{rank}(H_j)\le r$ for all
$j$. Assume $n,r\ge 1$.

**Theorem 2.** The conclusion of Theorem 1 holds for the Boolean
members of $\mathcal D_r$, in time polynomial in $n,r,1/\varepsilon,1/\eta$.

A deterministic layered branching program reading the bits once in
the given order with at most $r$ states per layer belongs to this class
when it outputs signs. At each cut there are at most $r$ different
rows, one per possible state. The learner is given no such program.
This addresses the ordered branching program question of
[Gopalan, Klivans and Meka, COLT 2012, Definition 3 and §4](https://proceedings.mlr.press/v23/gopalan12/gopalan12.pdf#page=9)
in the fixed-label model. We do not claim to recover an unknown
variable order.

**Theorem 2 implies Theorem 1.** We include the approximation argument
to make the common order explicit. Compare [Gopalan, Klivans and
Meka, COLT 2012, Theorems 2 and 5](https://proceedings.mlr.press/v23/gopalan12/gopalan12.pdf#page=4)
and their discussion of adversarial errors. Theorem 5 there credits
[Meka and Zuckerman, extended version, Lemma 2.7 and proof of
Corollary 1.6](https://arxiv.org/pdf/0910.4122v5#page=6)
for the approximation. See also Gopalan, Klivans and Meka, Lemma 15,
for the representative argument.

Fix a halfspace and a cut. All residual accepting sets on the suffix
are nested since the prefix changes only the threshold. Group prefixes
by bins of width $\xi=\varepsilon/(2kn)$ in their suffix acceptance
probability. Two residuals in a bin disagree on at most a $\xi$
fraction of suffixes. Choose one representative per nonempty bin.
From a state on bit $b$, extend its representative by $b$ and move to
the corresponding bin at the next layer. Use the terminal representative
label. Starting from any representative the error is bounded by the
remaining length times $\xi$, by induction. Moving to the new
representative incurs error at most $\xi$ under the remaining uniform
bits, after which the induction bound applies.

Take a product of these programs in the same order and apply the
desired Boolean function to their outputs. The width is at most
$(1+\lceil1/\xi\rceil)^k$ and the error relative to the comparator
is at most $kn\xi$. Apply Theorem 2 with that width and accuracy
$\varepsilon/2$. The representatives serve only to prove existence.
$\square$

## 2. Retaining correlation across every cut

Write $\langle u,v\rangle=\mathbb E[uv]$. A matrix with entries
$g(xy)$ acts by $v\mapsto\mathbb E_y[g(xy)v(y)]$ with uniform
probability on each side. Thus its Hilbert–Schmidt norm equals
$\|g\|_2$, and the inner product of kernels equals the Hilbert–Schmidt
inner product of operators.

**Lemma 3.** Suppose $|g|\le1$ and queries return exact rational
values of polynomial bit length. For $0<\delta,\zeta<1$, in time
polynomial in $n,r,1/\delta,1/\zeta$ and the answer bit bound, one
can produce a rational function $a$ with $\|a\|_2\le1$ such that,
with probability at least $1-\zeta$,

$$
\langle g,a\rangle\le \inf_{h\in\mathcal D_r}\langle g,h\rangle+\delta.
\tag{1}
$$

The output is a product of polynomial-size matrices with one
matrix choice per bit and fixed end vectors. Its description length
is bounded by a polynomial in $n,r,1/\delta$ alone. These size and
norm guarantees hold on every run. The output may have ranks larger
than $r$.

The construction uses successive prefix subspaces as in the tensor-train
decomposition of [Oseledets, SIAM J. Sci. Comput. 33 (2011), Theorem
2.2](https://doi.org/10.1137/090752286). A small Frobenius error
for $g$ would be more than we need. Our error estimate tests the
discarded part against a different tensor $h$.

The closest precedent we found for this step is the improper
matrix product state tomography algorithm of
[Bakshi et al., *Learning the closest product state*, STOC 2025, full version Theorem B.2
and Algorithm B.8](https://www.johnbostanci.com/pdfs/papers/learning_closest_product_state.pdf#page=73).
They successively restrict to high-energy subspaces and control
the error against states of low bond dimension. For a nonzero
gradient, the Gram matrix below divided by $\|g\|_2^2$ is the
reduced density matrix of the normalized amplitude vector with
entries $2^{-n/2}g(z)/\|g\|_2$, compressed to the current prefix
basis. In particular the subspace principle has a direct precedent.
Here we estimate that matrix up to scale by classical paired queries
and retain the sign of the final linear form. The oracle supplies
classical values and the loss concerns classification. See also
[Cedillo Vayson de Pradenne and Cotler, §2.3](https://arxiv.org/pdf/2609.30148#page=10)
for a related truncation analysis in a preprint on proper learning.

[Arunachalam, Dutt, Gheorghiu and De Oliveira, COLT 2026](https://proceedings.mlr.press/v336/arunachalam26a.html)
already apply this quantum perspective to Boolean functions. Their
[full version, introduction item 3 and Appendix A](https://arxiv.org/pdf/2509.14461#page=47)
identifies the largest contiguous matrix rank of a sign function
with the bond dimension of its phase state. It discusses the
implications for juntas, disjunctions and DNF. Our use of these
ranks is in a classical query algorithm for signed gradients.

**Proof.** Set $\tau=\delta/(4nr)$. At depth zero keep the constant
unit vector. At depth $j$, extend every retained orthonormal prefix
function by multiplying it by either $1$ or $(-1)^{x_j}$. Let $b$
be the column of these $D$ orthonormal functions on the first $j$
bits. With $x$ the prefix and $y$ the suffix form

$$
c(y)=\mathbb E_x[b(x)g(xy)],\qquad M=\mathbb E_y[c(y)c(y)^\top].
$$

Bessel's inequality gives $\operatorname{tr}(M)\le1$. Section 3
implements the following step. Keep an orthonormal family of at most
$4/\tau^2$ linear combinations of the entries of $b$, so that every
discarded unit combination with coefficient vector $u$ satisfies
$u^\top M u\le\tau^2$. An empty retained family stays empty.

Let $Q_j$ project onto the retained prefix space tensored with
the entire suffix space and put $Q_0=I$. Before pruning at depth $j$
the extended functions tensored with the suffix space span exactly
the range of $Q_{j-1}$. These projections therefore have nested ranges.
At cut $j$ the discarded kernel $(Q_{j-1}-Q_j)g$ has operator norm
at most $\tau$. Indeed, applying its adjoint to a unit discarded
prefix combination gives the suffix function $u^\top c(y)$ of squared
norm $u^\top M u$. The adjoint vanishes on the orthogonal complement
of the discarded prefix space.

For any $h\in\mathcal D_r$ at this cut the sum of its singular values
is at most $\sqrt r$ by Cauchy–Schwarz. Pairing with each singular
direction and telescoping gives

$$
|\langle g-Q_n g,h\rangle|\le n\tau\sqrt r\le\delta/4. \tag{2}
$$

Estimate the coefficients of $Q_n g$ in the final basis to Euclidean
error $\delta/8$. Minimize this estimated linear form on the unit ball
of the final subspace to accuracy $\delta/4$. This costs at most
$\delta/2$ for the true linear form there, including both coefficient
error charges. Since $Q_n h$ is feasible, (2) proves (1). Return zero
if the final space is empty. Store the basis changes and final
coefficients. At evaluation each new bit extends the current vector
by signed copies and then applies a fixed linear transformation,
giving the claimed matrix product. $\square$

## 3. Sampling and finite arithmetic

We specify the implementation of Lemma 3. Treat accuracy and
confidence parameters by rounding down to nearby powers of two if
necessary. At each step the prefix basis is fixed before the new
samples are drawn.

**Estimating the uncentered second moment.** For independent uniform $x,x',y$ of the
appropriate lengths, use

$$
b_u(x)g(xy)b_v(x')g(x'y)
$$

to estimate $M_{uv}$. Averaging over the independent prefixes
conditional on the shared suffix proves unbiasedness. The second
moment is at most $\mathbb E[b_u(x)^2 b_v(x')^2]=1$.
The basis can have very large individual entries. Its normalization
suffices for this estimate.

For Boolean $g$ and $b_u=b_v$ a Walsh character this is exactly
the estimator in [O’Donnell, *Analysis of Boolean Functions*,
Proposition 3.40](https://arxiv.org/pdf/2105.10386#page=84).
Taking free coordinates first with the singleton Walsh characters
as basis gives the vector of restricted degree-one coefficients.
Zero-pad to all coordinates and average the resulting second-moment
matrix over the random free set to recover the statistic of
[De et al., Definition 11](https://arxiv.org/pdf/2611.02344#page=20).
Here the algorithm estimates cross terms for a sequence of bases
chosen from earlier observations.

Estimate the upper triangle to entry error $\tau^2/(16D)$ and reflect.
The resulting symmetric $A$ satisfies $\|A-M\|_{\rm op}\le\tau^2/16$.
For final coefficients use the sample mean of a final basis function
times $g$, again with second moment at most one. In final dimension
$d>0$, take sample errors and subsequent dyadic rounding errors each
at most $\delta/(16d)$ per coefficient. Choose the coarsest dyadic grid with spacing
at most $\delta/(16d)$ for this rounding. This gives the required
Euclidean error. At most $n(2+8/\tau^2)^2+4/\tau^2$ scalar estimates
are needed with the caps below. Calling this bound $L$, take at least
$L/(\zeta e^2)$ independent trials per scalar of required sample
accuracy $e$. Conditional Chebyshev bounds and a union bound give
total failure probability at most $\zeta$.

**Rational rotations.** Return zero if $\|A\|_F>2$. Otherwise
orthogonally conjugate $A$ until the off-diagonal Frobenius norm is
at most $\tau^2/16$. Keep the coordinates whose diagonal entries are
at least $\tau^2/2$ and abort to zero if more than $4/\tau^2$ survive.
On accurate samples neither abort occurs. Indeed the initial matrix
has Frobenius norm at most $1+\tau^2/16$ by the entry error bound.
Each retained direction has true energy at least $7\tau^2/16$ and
their total is at most one. On the discarded coordinates, adding
the off-diagonal and estimation errors to the diagonal bound gives
energy at most $10\tau^2/16$ for every unit vector.

Here are details of a polynomial implementation. If the stopping
test fails, a largest off-diagonal entry has magnitude exceeding
$\tau^2/(16D)$. Rotate its two coordinates using cosine
$(1-s^2)/(1+s^2)$ and sine $2s/(1+s^2)$. Search a uniform rational
grid on $[-1,1]$ of spacing at most $\tau^2/(1024D)$, using the
smallest even number of equal subdivisions meeting this bound.
Some real angle of magnitude at most $\pi/4$ zeros the entry.
Rounding its parameter $s$ changes the rotation in operator norm
by at most twice the spacing, by differentiating the angle
$2\arctan(s)$. Hence the conjugated matrix changes by at most
eight times the spacing in operator norm. The grid minimizer of
the entry magnitude more than halves it. The squared cross entries
with all other coordinates have invariant sum. Thus squared
off-diagonal mass decreases by at least $(\tau^2/(16D))^2$ each
time, starting at most four.

**Output and precision.** For the rounded final vector $v$ return
zero if $v=0$ or $\|v\|_2>2$. The latter cannot occur on accurate
samples. Otherwise return coefficients $-v/t$ for a rational upper
approximation $t$ to $\|v\|_2$ within $\delta/4$, found by bisecting
$[0,2]$ until the interval width is at most $\delta/4$ and using
the upper endpoint. The linear form loses at most $t-\|v\|_2$. All comparisons
of norms can use their squares. A common denominator for the rotation
products is the product of the individual rotation denominators.
Their number and bit lengths are polynomial. Intermediate basis
entries have polynomial bit lengths as well, since each extension
and rotation stage involves only polynomial-dimensional matrices
and their denominators can be cleared per stage. Sampled values of
$g$ enter rational sums of polynomial length and influence which
rotations are chosen. Only grid rotations and rounded final
coefficients determine the stored representation. Thus the bounds
on the returned description are independent of the bit lengths of
the queried values.

## 4. From correlation to agnostic error

**Proof of Theorem 2.** For $\lambda=\varepsilon/4$ use the convex loss

$$
L(A)=\mathbb E H_\lambda(A-f),\qquad
H_\lambda(z)=
\begin{cases}
z^2/(2\lambda) & |z|\le\lambda,\\
|z|-\lambda/2 & |z|>\lambda .
\end{cases}
$$

Its scalar derivative has absolute value at most one and Lipschitz
constant $1/\lambda$. In particular

$$
L(A+u)\le L(A)+\langle H'_\lambda(A-f),u\rangle
                 +\|u\|_2^2/(2\lambda).
$$

Use a conditional gradient iteration, compare
[Jaggi, ICML 2013, Algorithm 1](https://proceedings.mlr.press/v28/jaggi13.pdf).
For the freedom to update in a larger set than the comparator
class see [Goel, Gollakota and Klivans, NeurIPS 2020, Algorithm 1
and Theorem 2.5](https://proceedings.neurips.cc/paper_files/paper/2020/file/17257e81a344982579af1ae6415a7b8c-Paper.pdf#page=5).
Start with $A=0$ and set $\gamma=\varepsilon\lambda/32$. At each
iteration query Lemma 3 on $g=H'_\lambda(A-f)$ to accuracy
$\delta=\varepsilon/8$, then replace $A$ by $(1-\gamma)A+\gamma a$.
Every iterate lies in the unit ball. The linear optimization competes
with $\mathcal D_r$, even though its output need only lie in the
larger unit ball. For any Boolean $h\in\mathcal D_r$, convexity
gives $\langle g,h-A\rangle\le L(h)-L(A)$. Consequently, on each
successful call,

$$
L(A_{\rm next})-L(h)
\le (1-\gamma)(L(A)-L(h))+\gamma\delta+2\gamma^2/\lambda.
$$

Take $T$ the first integer with $(1-\gamma)^T\le\varepsilon/8$,
and assign failure probability $\eta/(2T)$ to each call. The initial
excess is at most one. Summing the geometric series gives excess
at most $\varepsilon/8+\delta+2\gamma/\lambda\le\varepsilon/2$ with
probability at least $1-\eta/2$.

Store the $T$ matrix products separately. To evaluate any new gradient
entry, evaluate earlier products at that input, combine their outputs
with the fixed step weights and query $f$ once. No earlier gradient
oracle is called. Lemma 3 bounds each stored product independently
of the input precision to that call. The fixed rational step weights
have polynomial-bit powers and the derivative is piecewise linear.
Thus all oracle answers and all intermediate calculations have
polynomial bit complexity.

For the conversion to classification compare [Gopalan, Kalai and
Klivans, STOC 2008, Lemma 17](https://www.microsoft.com/en-us/research/wp-content/uploads/2008/05/2008-Agnostically_Learning_Decision_Trees.pdf#page=8).
Their decision-tree comparator class with $t$ leaves also lies in
$\mathcal D_t$ since each signed leaf indicator factors across
every cut.

Finally clip the last iterate to $[-1,1]$ to obtain $p$. Clipping
cannot increase absolute error, and $|z|-\lambda/2\le H_\lambda(z)
\le |z|$. Hence $\mathbb E|p-f|\le2\mathrm{OPT}+\varepsilon/2+\lambda/2$.
Thresholding $p$ at a uniform point of $[-1,1]$ gives expected
classification error $\mathbb E|p-f|/2$. Use instead the midpoints
of $\lceil8/\varepsilon\rceil$ equal intervals. For each input only
the interval containing $p(x)$ can cause a discrepancy, so average
error increases by at most $\varepsilon/8$. Estimate all these
threshold errors to $\varepsilon/8$ simultaneously on fresh uniform
inputs, with failure probability at most $\eta/2$ by Hoeffding and a
union bound. Choose the empirical minimizer. The total excess is
at most $\varepsilon/4+\lambda/4+\varepsilon/8+2\varepsilon/8
<\varepsilon$, as required. $\square$
