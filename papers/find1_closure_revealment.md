# Pseudodeterministic FIND1, support closure, and the revealment of bounded-error evaluation

Draft of 17 December 2026.

**Status.** Not peer reviewed. Checked by automated review only. Not machine-checked. Priority is not confirmed for any
result marked new. A read by an outside expert is needed before any result here is claimed.
- Results marked *proof sketch* rest on longer proofs that are not part of this draft. Those proofs, and the other
  results, were checked by two independent automated reviews (an adversarial review and one given only the text).
  Neither review found a mathematical error in the main theorems. Repairs the reviews asked for were applied and were
  not re-checked. *One reader* marks a statement derived by only one of the two reviews. *Unreviewed* marks a statement
  checked by nobody but its author.
- A reader can check in full only the results whose proofs are given here. The barrier theorems (Theorems 5.1–5.2,
  Proposition 5.0), the parity substitution (Theorem 6.4) and the equivalence c_out = b (Theorem 6.5) are given as proof
  sketches only, and are not claimed as proved in this draft.
- Several statements are supported by exact or numerical computations. The code for these is not published with this
  draft; they are evidence, not parts of proofs.
- This text is a condensed rewrite of the reviewed material, and the rewrite itself has not been re-checked.
- Section 10 lists what each result rests on.

Bibliographic details marked "not checked" were taken from secondary records and not confirmed at source.

## Abstract

FIND1 asks for a position of a 1 in an n-bit string with at least n/2 ones. Goldwasser, Impagliazzo, Pitassi and
Santhanam (CCC 2021) proved that its pseudodeterministic query complexity is Ω(√n), and conjectured Ω(n). We study a
closure formulation of this question. A distribution over decision trees and a threshold π are fixed. A set F of
positions is *closed* if, on the input 1_F, no position outside F is queried (query form) or output (output form) with
probability π or more. Small closed sets for every distribution of depth τ give FIND1 lower bounds. For thresholds
π ∈ (1/2, 1), output-form closure at size τ^{γ+o(1)} is equivalent to a pseudodeterministic FIND1 lower bound
n^{1/γ−o(1)}. One direction loses a logarithm (Corollary 6.2).

Our results:
1. Polynomial closure for fully adaptive trees by a Brouwer fixed point over product measures and replica rounding
   (moments computed from k independent runs of the family on one random input). The size is O(Mτ² log(Mτ/π)/π) for M
   distributions of depth τ, with no dependence on the number of positions. Two-batch trees have closed sets of size O(A
   log A/log log A), A = Mτ/π. These give FIND1 bounds of order (z/log z)·log log z for two rounds of queries, where z
   is the number of zeros allowed.
2. A two-run first-intersection identity. It gives closed sets of size (τ/π)² and the bound q + 1 ≥ ρ√((z+1)/L) for
   FIND1 algorithms of depth q whose output lies in a list of L valid positions with probability ρ. This holds in any
   universe size and below majority. At half weight it gives a classical-only, elementary proof of the GIPS Ω(√n) bound.
3. Barriers. A natural strategy rounds a product fixed point and looks for a closed set inside its support. In query
   form this strategy cannot beat the quadratic size scale for general trees, at every π ≤ 1 (proof sketch), by
   low-revealment constructions adapted from Benjamini, Schramm and Wilson (STOC 2005). In output form the same
   constructions, with one module per window, bar the strategy at every π ≤ 1/2 (the π-weak regime). They do not apply
   at π ∈ (1/2, 1), the pseudodeterministic regime that the FIND1 lemma needs.
4. For the output form at π ∈ (1/2, 1), the threshold exponent of the same strategy equals b (proof sketch): the
   worst-case-depth revealment exponent of balanced Boolean functions evaluated with bounded error. b ≥ 1/2 follows from
   refereed results [BSW05]; b ≤ 1 is Lemma 6.3. A proof of b < 1 would give pseudodeterministic FIND1 lower bounds
   n^{1/(1+b)−o(1)}, beyond √n. b = 1 holds iff a worst-case-depth version of Benjamini–Schramm–Wilson's Theorem 1(1)
   holds (Proposition 6.7; one reader).
5. Partial results on b. We prove a weighted cubic inequality for bounded-error trees. It gives a bounded-error form of
   Theorem 2.1 of O'Donnell, Saks, Schramm and Servedio (FOCS 2005): D ≥ (κ⁴Var(f)/(4p(1−p)))^{1/3} N^{2/3} for monotone
   transitive f under the iid law of bias p. Here D is the expected number of distinct reads and κ = 1 − 2ε for
   per-input error ε, so D = Ω(N^{2/3}) when Var(f) is bounded below; priority not confirmed. It also gives the bracket
   [1/3, 1/2] for unate functions and necessary conditions for transitive witnesses of b = 1.

The value of b and the linear FIND1 conjecture remain open.

## 1. Introduction

### 1.1 Pseudodeterministic FIND1

A pseudodeterministic algorithm is a randomized algorithm that outputs one canonical solution with high probability on
each input [GG11; GGR13]. GIPS define the query version as follows [GIPS21, §2, p. 36:6]: "A bounded-error
pseudo-deterministic decision tree for S is a distribution over decision trees with the following property: For every
input x, there is a canonical value o ∈ O such that with probability at least 2/3, T(x) = o." FIND1 is their Definition
2 [GIPS21, p. 36:7]: inputs x ∈ {0,1}^n with |x| ≥ n/2, and (x, i) is a solution iff x_i = 1. Randomized algorithms
solve it with O(1) queries. GIPS prove psP^dt(FIND1) = Ω(√n) [GIPS21, Theorem 4(2), p. 36:8] through Nullstellensatz
degree and Huang's sensitivity theorem. Their argument also covers quantum algorithms. There it is tight up to a
logarithmic factor: binary search with Grover gives Õ(√n) [GIPS21, p. 36:11]. Aaronson, Gur and Li state that the
logarithm can be removed [AGL26, p. 3:4, fn. 3]. GIPS write [GIPS21, §7, p. 36:19]: "We conjecture that the bound for
both FIND1 and S_C can be improved to Ω(n) for pseudo-determnistic [sic] query complexity. Such an improvement would
have to bypass sensitivity (and approximate degree) since both incur a quadratic loss." Ben-David and Ebtehaj describe
the complexity as "only known to be between Ω(√n) and O(n)", and argue that any lower bound "must be nonconstructive"
[BDE26, p. 39:6].

We use a slightly more general promise. FIND1(N, z) has N positions and at most z zeros, with 0 ≤ z < N. GIPS's case is
z = ⌊n/2⌋, N = n. A **universe-free** bound depends on z only, and holds for every N > z.

### 1.2 Closure

Complementing the input turns FIND1 into the task of finding a zero. A FIND1 algorithm, run on the complement of 1_F,
must then output (and so may be made to query) a position outside F, for every F with |F| ≤ z. If every distribution over
trees of depth τ has a set F of size s(τ) on whose indicator no outside position is that heavy, then depth τ cannot solve
FIND1 with z ≥ s(τ). We call such an F *closed*. Section 2 makes this precise, in a query form and an output form.

A natural strategy for proving small closure is to pick a product measure p that is a fixed point of a "ramp" map
(positions queried often get probability near one), round it, and find a closed set inside its support. Its support has
size O(τ/θ) when the ramp starts near θ. A *window* is the ramp level θ (for the ratio-two ramp of Section 2.3) or,
more generally, the interval [a, a + η] over which the ramp rises. The strategy proves closure at size τ^{1+c} exactly
when it works at windows θ ≈ τ^{−c}. The *threshold exponent* c is the subject of Sections 4–6.

### 1.3 Results and labels

Labels follow three axes. **Label**: KNOWN RESULT (the statement is in the literature), or NEW RESULT (known technique)
(we found no published statement; the methods are known). **Provenance** of the method: *standard* (already used for
this kind of problem), *import* (from another field, first use here as far as we searched), *invented*. **Status**:
see the Status paragraph. "Proved" means the full proof is in this text. "Proof sketch" means it is not, and a reader
cannot check the result from this text alone.

| # | Result | Label | Provenance | Status |
|---|---|---|---|---|
| Lemmas 2.1–2.3 | closure ↔ FIND1 | NEW RESULT (known technique); Lemma 2.1 is a reformulation, stated for completeness | standard | proved; two reviews |
| Thm 3.2 | polynomial query closure, adaptive trees | NEW RESULT (known technique) | import (Brouwer fixed point over product measures, rounding) + standard (replica moments) | proved; two reviews |
| Thm 3.3 | two-batch closure | NEW RESULT (known technique) | standard (Finner's inequality) | proved (asymptotic form); two reviews |
| Cor 3.4 | two-round and list FIND1 | NEW RESULT (known technique) | standard | proof sketch; two reviews |
| Cor 3.5 | π-weak and list FIND1, any rounds | NEW RESULT (known technique) | standard | proved; two reviews |
| Lemma 4.1, Thm 4.2–4.3 | two-run identity, (τ/π)² closure, list FIND1 | NEW RESULT (known technique) | standard; BSW §3 is a direct antecedent | proved; two reviews |
| Cor 4.4 | Ω(√n) at half weight | **KNOWN RESULT** [GIPS21, Thm 4(2)]; new classical-only proof | standard | proved; two reviews |
| Prop 4.5 | window form, c*(π) ≤ 1 | NEW RESULT (known technique) | standard | proved; two reviews |
| Prop 5.0 | elementary query-form barrier, fixed-ratio ramps | NEW RESULT (known technique) | standard (recursive majority with randomized evaluation order) | proof sketch; full proof not included; asymptotic |
| Thm 5.1 | query-form barrier, π ≤ 1/2 | NEW RESULT (known technique) | import (BSW all-paths walk; matching-pennies probe) + invented (equalizer probe, abort target) | proof sketch; full proof not included; asymptotic |
| Thm 5.2 | query-form barrier, every π ≤ 1 | NEW RESULT (known technique) | as 5.1, plus invented (marker-gated scan) | proof sketch; full proof not included; asymptotic |
| Cor 5.3 | output-form barrier, π ≤ 1/2 | NEW RESULT (known technique) | as 5.1 | derivation; not checked |
| Thm 6.1 | sparse → half-weight FIND1, one log | NEW RESULT (known technique) | standard (union-bound frame of GIPS Thm 3) + invented (discovery bound) | proved; two reviews |
| Cor 6.2 | output closure ⇔ FIND1 up to log | NEW RESULT (known technique) | standard | derivation by both reviews |
| Lemma 6.3 | Dδ ≥ 4/81, so b ≤ 1 | NEW RESULT (known technique): depth form of [BSW05, Theorem 2(1)] | standard | proved; two reviews |
| Thm 6.4 | parity substitution | NEW RESULT (known technique) | standard + invented (domination by marks) | proof sketch; full proof not included |
| Lemma 6.5a | θτ > π² at a failing point | NEW RESULT (known technique) | standard | proved; reviewed as part of Thm 6.5 |
| Thm 6.5 | c_out(π) = b on (1/2, 1) | NEW RESULT (known technique) | standard; the bracket imports BSW | proof sketch; full proof not included (second direction rests on Thm 6.4) |
| Prop 6.6 | β_F(1+b) ≥ 1 | NEW RESULT (known technique) | standard | one reader (uses only the first direction of Thm 6.5) |
| Prop 6.7 | b = 1 ⇔ worst-case BSW | NEW RESULT (known technique) | standard | one reader; rests on the sketched Thm 6.4 |
| Thm 7.1, Cor 7.2 | weighted cubic inequality; bounded-error OSSS Thm 2.1 | NEW RESULT (known technique); κ = 1 case KNOWN [OSSS05 Thm 2.1] | standard | proved; two reviews |
| Cor 7.3 | unate bracket [1/3, 1/2]; transitive-witness conditions | NEW RESULT (known technique) | standard | proved (from Thm 7.1 and [BSW05, Thm 1(3)]) |
| Props 7.4–7.5 | DNF/CNF exclusions | NEW RESULT (known technique); balanced order a corollary of KNOWN results | standard | proved; two reviews |
| Prop 7.6 | pointer-function exclusion | NEW RESULT (known technique) | standard | proof not included; two reviews; model checked against its source by one reader |
| Prop 7.7 | standard-rank barrier | NEW RESULT (known technique) | standard | proof sketch; full proof not included; limits one reader |
| Remark 7.8 | monotone graph properties | NEW RESULT (known technique), priority not confirmed; novelty depends on the error model of [Haj91], not checked at source | standard | one reader |

What the paper contributes: sharper bounds in restricted models, a new proof of a known bound, and barriers and
equivalences that locate what a proof of the GIPS conjecture by this strategy would need.

### 1.4 What this does not do

Nothing here improves the exponent 1/2 for pseudodeterministic FIND1 in the unrestricted model. Nothing here settles b.
The barriers of Section 5 concern one proof strategy (the support test with linear ramps of ratio at most 2), in query
form at every π ≤ 1 and in output form at π ≤ 1/2; they are not lower bounds on FIND1. Pseudodeterministic algorithms
were introduced with cryptographic applications in view [GG11], but this paper is not a route to one-way functions or to
P ≠ NP by itself. The questions are unrelativized query questions.

## 2. Definitions and the closure lemmas

### 2.1 Trees, reads and outputs

Fix a finite set V of positions. A *family* is a probability distribution, with arbitrary real weights, over
deterministic Boolean decision trees on V of worst-case depth at most τ. A tree may also designate an output position
on each leaf. When it does, we append a query of the output whose answer is ignored. The appended query counts toward
depth. For x ∈ {0,1}^V write

    h_i(x) = Pr[the tree queries i at least once on x],     o_i(x) = Pr[the tree outputs i on x],

so o_i ≤ h_i. For a product measure Prod(p) on {0,1}^V write μ_i(p) = E_{X∼Prod(p)} h_i(X). Caching repeated queries,
Σ_i h_i(x) ≤ τ for every x, so Σ_i μ_i ≤ τ.

**Definition 2.0.** F ⊆ V is **π-closed** (query form) if h_i(1_F) < π for every i ∉ F. It is **π-output-closed** if
o_i(1_F) < π for every i ∉ F. Query-closed implies output-closed.

A FIND1(N, z) algorithm has **success π** if on every promised input some single valid position is output with
probability at least π. For π > 1/2 this is pseudodeterminism with error 1 − π. For π ≤ 1/2 we call it π-weak. It has
**L-list success ρ** if on every promised input some set of at most L valid positions carries output probability ≥ ρ.
The k-pseudodeterminism of Dixon, Pavan, Vander Woude and Vinodchandran [DPVV22, §3] is L = k, ρ = (k+1)/(k+2).

### 2.2 Closure and FIND1

**Lemma 2.1 (output closure is sparse FIND1).** Fix N > z ≥ 0 and π ∈ (0, 1]. There is a FIND1(N, z) algorithm of depth q
with success π iff there is a family with outputs on N positions, of depth q (q + 1 with the appended query), that has
no π-output-closed set of size at most z.

*Proof.* Given the algorithm A, let the family run A on the complemented input. For |F| ≤ z the complement of 1_F has
zeros exactly on F, so it is promised. A outputs a canonical position c with (1_F)_c = 0, that is c ∉ F, with
probability ≥ π, so F is not output-closed. Conversely, given the family, on a promised x let F be its zero set and run
the family on 1_F, the complement of x. Some i ∉ F has o_i(1_F) ≥ π. Since i ∉ F, x_i = 1. Off the promise, paths are
completed arbitrarily within the depth cap. ∎

**Lemma 2.2 (closure size gives FIND1 lower bounds).** Let s be non-decreasing. Suppose every family of depth τ, on
every finite V, has a π-output-closed set of size at most s(τ). Then every FIND1(N, z) algorithm with success π has
depth q with s(q + 1) > z. In particular closure at size O(τ^γ) gives depth Ω(z^{1/γ}), universe-free, and at π = 2/3
and z = ⌊n/2⌋ it gives psP^dt(FIND1) = Ω(n^{1/γ}). The same holds with L-list success ρ in place of success π, with
π = ρ/L.

*Proof.* Append the output query to the family of Lemma 2.1. It has depth q + 1 and no output-closed set of size ≤ z.
For lists, the most likely member has probability ≥ ρ/L. ∎

Lemma 2.2 is often read with query-form closure. Since o_i ≤ h_i, query-form closure implies output-form closure; the
lemma needs only the latter. For pseudodeterministic algorithms (π > 1/2), constant majority amplification moves any
fixed π ∈ (1/2, 1) to 2/3 at constant cost. Neither direction of Lemma 2.1 needs the output to be unique, so the π-weak
and list forms come for free.

**Lemma 2.3 (heavy touch).** If a depth-τ algorithm, on every input of FIND1(N, z), *queries* some valid position i(x),
depending on the input, with probability ≥ π (no output required), then every π-closed set of its complemented family
has size > z. ∎

GIPS's degree-and-sensitivity route needs a canonical function computed with bounded error. It does not apply to the
heavy-touch form or the π-weak form.

### 2.3 Ramp fixed points and the support test

For a > 0 and η ≥ 0 call p ∈ [0,1]^V a **ramp point** if for each i

    p_i = 0 ⇒ μ_i(p) ≤ a,     0 < p_i < 1 ⇒ μ_i(p) = a + η p_i,     p_i = 1 ⇒ μ_i(p) ≥ a + η.

For η > 0 this is the fixed-point equation of the clipped linear ramp from a to a + η. The means μ_i(p) are multilinear
in p, so Brouwer's theorem gives a ramp point, and at η = 0 a limit of ramp points as η → 0 is a ramp
point. The **ratio-two ramp** at θ is a = η = θ/2, that is p_i = min(1, max(0, 2μ_i/θ − 1)). Write
S(p) = {i : p_i > 0}. Since Σ μ_i ≤ τ, |S(p)| ≤ τ/a, strictly when η > 0. Every i with p_i < 1 has μ_i ≤ a + η,
strictly when η > 0.

The **support test** asks for a closed F ⊆ S(p). Rounding X ∼ Prod(p) and taking F = {X = 1} is one way to find such an
F.

**Definition 2.4.** For fixed π, the **threshold exponent** c*(π) (query form) is the infimum of c ≥ 0 for which some
C > 0 has the following property. For all sufficiently large τ, every family of depth ≤ τ, every 0 < θ ≤ Cτ^{−c} and
every ratio-two ramp point at θ, the support contains a π-closed set. The output-form exponent c_out(π) is defined the
same way with output-closed sets. The means μ still count all reads.

If the support test succeeds at θ = Cτ^{−c}, closure holds at size 2τ^{1+c}/C. Lemma 2.2 then gives FIND1 lower bounds
z^{1/(1+c)}. Section 4 shows c*(π) ≤ 1 at every π, which recovers the square-root scale. Section 5 shows c*(π) = 1 in
query form. Section 6 identifies c_out(π) for π ∈ (1/2, 1).

## 3. Polynomial closure for adaptive trees

### 3.1 The ramp fixed point

Fix M families on V, each of depth ≤ τ, with read functions h_{je}, and fix 0 < θ < π. Let φ be zero on [0, θ/2],
linear from θ/2 to θ, and one above θ. Brouwer gives p with p_e = φ(max_j μ_{je}(p)) for every e.

**Lemma 3.1.** |supp p| < 2Mτ/θ, and μ_{je}(p) < θ for every j and every e with p_e < 1. ∎

(If p_e > 0 then max_j μ_{je} > θ/2, and Σ_{j,e} μ_{je} ≤ Mτ.) The fixed point is fixed before any rounding or tree is
drawn. No algorithm for computing it is claimed. Brouwer does not choose among fixed points.

### 3.2 Theorem

**Theorem 3.2.** Let A = Mτ/π and k = 2 + ⌈log₂ A⌉. For all M, τ ≥ 1, π ∈ (0, 1], every finite V and every M families of
depth ≤ τ on V, there is a set F ⊆ supp p, closed at π for all M families simultaneously, with

    |F| < 4A(1 + (k − 1)τ) = O(Mτ² log(2Mτ/π)/π).

The bound does not depend on |V|.

*Proof.* Take the fixed point of Lemma 3.1 with θ = π/[2(1 + (k − 1)τ)]. Fix j and abbreviate h_e = h_{je}, μ_e = μ_{je}.

*Conditional query estimate.* Draw X ∼ Prod(p) once and k independent trees from family j, and run them on X in order.
Condition on the descriptions and full transcripts of the first t runs. This fixes at most tτ coordinates D with
0 < p < 1. Because the trees are independent of X, the conditioning event is a cylinder, and the coordinates of X
outside D keep their independent laws. Couple the conditional input with an independent draw Y ∼ Prod(p) by overwriting
the coordinates in D with their recorded values. A fresh tree runs identically on both until its first query in D.
Hence for any e with p_e < 1, even one chosen as a function of the history,

    Pr[tree t + 1 queries e | history] ≤ μ_e + Σ_{d∈D} μ_d ≤ (1 + tτ)θ.

*Moment.* Given X the k events "tree i queries e" are independent, so E h_e(X)^k is the probability that all k trees
query e. The first event has probability μ_e after averaging. Chaining the estimate,

    E h_e(X)^k ≤ μ_e [(1 + (k − 1)τ)θ]^{k−1} = μ_e (π/2)^{k−1}.

*Rounding.* By Markov, Pr[h_e(X) ≥ π] ≤ (μ_e/π)·2^{−(k−1)}. Summing over j and over e with p_e < 1, and using
Σ_{j,e} μ_{je} ≤ Mτ, the probability that some pair violates closure is at most A·2^{−(k−1)} ≤ 1/2. Choose a good
realization and let F be its set of ones. Every e ∉ F has p_e < 1 and h_{je}(1_F) < π. ∎

The first factor μ_e in the moment pays for the union over targets e. This is why the bound
is universe-free. The result is an existence proof (Brouwer and the probabilistic method).

**Remark 3.2a (one reader; checked by brute-force computation).** The term Σ_{d∈D} μ_d in the conditional query
estimate is tight at k = 2. Take c disjoint cycles of
length L with bits of bias p. A tree starts at a uniform bit, walks its cycle while it reads ones (at most L reads), and
queries a target e if all L reads are one. Then E h_e² − μ_e² = (1 − p) μ_e Lθ exactly, where θ is the common read
probability of the cycle bits. So the τ in Theorem 3.2 cannot be removed by sharpening the conditional estimate in terms
of (μ_e, θ, τ) alone. The same family has two ramp fixed points, one tight and one empty, which illustrates that
Brouwer does not select.

### 3.3 Two batches

A **two-batch** tree chooses a first batch of queries without answers, then, after the answers, a second batch. Coins
are drawn in advance. For a fixed tree, the event "queries e" depends only on the first-batch bits, even when e is
queried in the second batch. So the dependency sets are static.

**Theorem 3.3.** Let M two-batch families on V each have depth ≤ τ and expected first-batch size ≤ b₁, and put A = Mτ/π.
Then some set is π-closed for all M families and has size at most Mb₁v/π + 2Au, for any real u > ℯ and v ≥ 1 with
Au(ℯ/u)^v < 1 (ℯ is Euler's number). In particular the size is O(A log A/log log A) as A → ∞.

*Proof.* First force to one every coordinate that some family queries in its first batch with probability greater than
π/v; there are at most Mb₁v/π of them. Apply Lemma 3.1 to the rest with θ = π/u. Write h_{je}(X) = Σ_t w_t Y_t(X), where
t ranges over the deterministic trees of family j, w_t is the weight of t, and Y_t indicates that t queries e. Each
fractional coordinate now lies in first batches of total weight at most π/v. Finner's inequality [Fin92], in the form
restated in [PRW15, Theorem 2.1] (for nonnegative functions g_t of the first-batch bits and exponents a_t with Σ_{t ∋ i}
a_t ≤ 1 for every coordinate i, E Π_t g_t^{a_t} ≤ Π_t (E g_t)^{a_t}) with g_t = exp(λY_t) bounds the moment generating
function of h_{je}v/π. This gives the weighted read-k tail Pr[h_{je}(X) ≥ π] ≤ (ℯμ_{je}/π)^v, a weighted form of the
read-k bound of Gavinsky, Lovett, Saks and Srinivasan [GLSS15, Theorem 1.1] with a weaker exponent. Summing with
μ_{je}^v ≤ μ_{je}θ^{v−1} gives failure probability ≤ Au(ℯ/u)^v. For large A take u = v = 3 ln A/ln ln A. ∎

The finite condition for these u, v was checked numerically for A ∈ [3, 10^12]. We claim only the asymptotic statement.
For three or more batches the dependency sets include contingent batches, and the argument does not apply.

### 3.4 FIND1 consequences

Count q individual queries in the worst case. Let the error on each promised input be at most ε < 1/2, and put
π = 1 − 2ε.

**Corollary 3.4 (two rounds).** A two-round FIND1(N, z) algorithm with success 1 − ε needs

    q = Ω_ε(z log log z/log z)     and     q + b₁ log(2 + q) = Ω_ε(z),

where b₁ is the expected size of the first batch. Both are universe-free. With at most k valid outputs carrying mass
ρ > 1/2 on every promised input (1 ≤ k ≤ z/2), q = Ω(((2ρ − 1)z/k)·(log log z/log z)).

*Proof sketch.* Complement the input and apply Theorem 3.3 with one family and threshold π. No appended query is used,
so two rounds stay two rounds. Suppose a closed F has |F| ≤ z − 1. Its complement x is promised, with canonical
position i ∉ F. Flipping x_i to zero gives a second promised input, on which i is invalid. Under common coins the output
probability of i drops by at least π, and runs that differ must query i. So h_i(1_F) ≥ π, contradicting closure. Hence
the closure size is at least z. For lists, flip all k members at once. The old list then carries mass ≤ 1 − ρ, so some
member is queried with probability ≥ (2ρ − 1)/k, and Theorem 3.3 is applied with that threshold. ∎

The explicit π-dependence (q = Ω(πz ln ln z/ln z)) is linear through A = q/π. That form is an unreviewed derivation. For
one round there is prior art: Goldreich, Goldwasser and Ron state a non-adaptive |x|/6 bound for the majority version of
this problem, as an extension of their Theorem 4.1, Item 2. The proof is not written out (Section 8). We found no
published bound for two or more rounds other than through the adaptive clause discussed in Section 8.

**Corollary 3.5 (unrestricted rounds, π-weak and lists).** If a depth-q FIND1(N, z) algorithm outputs (or, by
Lemma 2.3, queries) some valid position i(x), depending on the input, with probability ≥ π on every promised input, then

    q + 1 = Ω(√(zπ/log(2(z + 1)/π))).

In particular k-pseudodeterministic algorithms (π ≥ 2/(3k)) need q = Ω(√(z/(k log(zk)))).

*Proof.* Theorem 3.2 with M = 1 and depth q + 1, and Lemmas 2.2–2.3. ∎

For constant π this is below the GIPS √n. Section 4 removes the logarithm. Corollary 3.5 is better than Section 4 when
π is small (π ≪ 1/log z). Neither depends on N.

## 4. A two-run first-intersection identity

### 4.1 The identity

**Lemma 4.1.** Fix a family and a product law Prod(p), and let U ⊇ {i : 0 < p_i < 1} be any set containing all
fractional coordinates. Run two independent trees on one input X ∼ Prod(p). Let R be the event that their query sets
meet in U. Then

    Pr_{one input}[R] = Pr_{independent inputs}[R] ≤ Σ_{i∈U} μ_i².

*Proof.* Condition on the first tree and its full transcript. This fixes the queried bits of X (a cylinder), and the
other bits stay independent with law Prod(p). Generate the input of the second run by taking an independent draw X′ and
overwriting the first transcript's U-bits with the recorded answers. Outside U the bits are deterministic, so this has
the correct conditional law. The second tree sees the same answers on both inputs until its first query in the
recorded U-set. So the event of hitting that set has the same probability with and without overwriting. In the
independent experiment the union bound gives Σ_U μ_i². ∎

The equality can fail if U omits a fractional coordinate (checked by exact rational computation on small random
families). The identity concerns the existence of a common query; the expected number of common queries can differ after
the first hit. Because it uses cylinder transcripts, the argument is classical. It is therefore not limited by the
quantum upper bound psQ(FIND1) = Õ(√n) [GIPS21, p. 36:11], or O(√n) by [AGL26, fn. 3].

**Antecedent.** Benjamini, Schramm and Wilson, in the proof of their Theorem 2(1), consider two runs with independent
coins on independent uniform inputs. They bound the number N of positions read by both through
Pr[N > 0] ≤ E N = Σ_i δ_i², and form a hybrid input from the first run's reads and the second input [BSW05, §3, p. 9].
They then bound output collisions: Pr[A(r, z) = A(s, z)] ≤ Pr[A(r, x) = A(s, y)] + Pr[N > 0]. Lemma 4.1 is the same
coupling, for a general product law, one shared input and the event "ever queried". We regard BSW §3 as the direct
method antecedent of this section.

### 4.2 Closure at size (τ/π)²

**Theorem 4.2.** For one family of depth τ and π ∈ (0, 1] there is a π-closed set of size at most ⌊τ²/π²⌋. It is
obtained by rounding a ramp point (a = τ/(s + 1), η → 0) and lies between {p = 1} and S(p). For M families there is a
set closed for all of them of size at most ⌊(Mτ/π)²⌋.

*Proof.* Fix s ≥ 0, η > 0 and a = τ/(s + 1), and take a ramp point p. Each support member has μ_i > a, and Σ μ_i ≤ τ, so
|S| ≤ s. Put U = {p < 1}. By Lemma 4.1, Pr[R] ≤ Σ_U μ_i² ≤ (a + η)τ. Suppose no set of size ≤ s is closed. Then every
realization X has a zero bit i with h_i(X) ≥ π. Such a bit has p_i < 1, so it lies in U. Both runs query it with
conditional probability ≥ π². So π² ≤ (a + η)τ for every η > 0, that is π² ≤ τ²/(s + 1). Taking s = ⌊τ²/π²⌋ is a
contradiction. For M families use the maximum mean in the ramp, a = Mτ/(s + 1), and one independent pair of runs per
family. ∎

For large M or small π, Theorem 3.2 can be smaller.

### 4.3 FIND1 with lists, in any universe

**Theorem 4.3.** Let a FIND1(N, z) algorithm of worst-case depth q, with arbitrary adaptivity, have L-list success ρ.
Then

    q + 1 ≥ ρ √((z + 1)/L).

The list may depend on the input, and outputs off the list may be arbitrary. A single valid position of mass π gives
q + 1 ≥ π√(z + 1), including below majority. For k-pseudodeterministic algorithms,
q + 1 ≥ ((k + 1)/(k + 2))√((z + 1)/k).

*Proof.* Take s = z in the proof of Theorem 4.2, for the complemented family with the appended output query, so
τ = q + 1. Off-promise paths are completed within the depth cap before the ramp point is chosen. Every rounding has at
most z ones, so its complement is promised. Given X, two independent runs output the same list member with probability
≥ Σ_ℓ P_ℓ² ≥ ρ²/L by Cauchy–Schwarz. Valid positions are zeros of X, hence in U, and both runs query them. So
ρ²/L ≤ Pr[R] ≤ (a + η)τ, and as η → 0, ρ²/L ≤ (q + 1)²/(z + 1). ∎

Two sanity checks show the bound is consistent. Querying the first z + 1 positions has L = 1, ρ = 1 and q = z + 1.
Outputting a uniform position among the first z + 1 with no queries has ρ = 1/(z + 1). Consistent with Ben-David and
Ebtehaj's remark, the proof shows only that a hard input exists. The ramp fixed point is not known to be efficiently
computable from oracle access to the algorithm.

**Corollary 4.4 (KNOWN statement, new proof).** At half weight (z = ⌊n/2⌋, ρ = 2/3, L = 1),
q + 1 ≥ (2/3)√(⌊n/2⌋ + 1) ≈ 0.471√n. This is the classical half of GIPS's Theorem 4(2) [GIPS21, p. 36:8]. The proof here
is elementary and classical-only. GIPS's proof also covers quantum algorithms, which this one does not. We found no
collision proof of this bound in [GIPS21; GGR13; GG11; BDE26; AGL26]. Whether the method is new is not confirmed.

### 4.4 Window form and the exponent bound

**Proposition 4.5.** At a ratio-two ramp point at θ, for M families of depth τ,

    Pr_X[{X = 1} is not π-closed] ≤ Mτθ/π².

So every ratio-two ramp point with θ < π²/(Mτ) has a π-closed subset of its support. In particular c*(π) ≤ 1 and
c_out(π) ≤ 1 at every π, with any C < π².

*Proof.* Lemma 4.1 with U = {p < 1}, where μ < θ, gives Σ_U μ_i² < θτ per family, and a nonclosed realization forces a
common query with conditional probability ≥ π². ∎

**Remark 4.6 (energy).** Let U = {i : p_i < 1}, and take a product law Prod(p) on the complemented input, supported on
promised inputs. The probability that two runs output the same
valid position is at most Σ_{0<p_i<1} μ_i² + max_{i∈U} μ_i (two reviews). An energy bound Σ_{0<p<1} μ_i² ≤ Cθ at a
suitable window would therefore give a linear bound. *Unreviewed beyond one reader:* no such C exists uniformly over
low-cost algorithms. Padding an algorithm with ignored random reads of new positions, at cost about doubled up to a log
factor, forces Σ_{0<p<1} μ² ≥ qθ/2 at every window. So an energy argument at one product law is capped at Õ(√z).

**Remark 4.7 (k-run collisions; one reader).** One might hope that k runs share a coordinate of U with probability at
most C_k Σ_U μ_i^k. With bounded C_k this would give c*(π) ≤ 1/(k − 1). The family of Theorem 5.2 rules this out
asymptotically. There, any m runs share the common target with probability one, while Σ_U μ^m ≤ θ^{m−1}τ.

## 5. Barriers for support closure

The barriers are in query form at every π ≤ 1, and in output form only at π ≤ 1/2 (Corollary 5.3). The results of this
section are given with proof sketches only; the full proofs are not part of this draft. The constructions of this
section have a small closed set (size O(k) plus a constant depending on π), but none inside the support of any ramp
point. They therefore bar only the support test. They do not refute small closure, and they are not FIND1 lower bounds.

### 5.1 An elementary construction

**Proposition 5.0 (proof sketch; two reviews).** For every k ≥ 2 there is a family of depth 2^{Θ(k)} such that, for
every π ∈ (0, 1], every θ ∈ [2^{−k}, 1/2] and every ratio-two ramp point at θ, no subset of the support is π-closed. The
window floor is 2^{−k} = τ^{−c_A(k)} with c_A(k) → 1/(4 log₂ 3) ≈ 0.158.

*Proof sketch.* The modules evaluate recursive majority-of-three over parity leaves, with the randomized evaluation
order described by Magniez et al. [MNSSTX16, §1]. They then query a target indexed by the m-bit root address.
Even-length parity blocks force every leaf parity to be nearly fair at every fixed point. The address is then nearly
uniform, so all targets have p = 0, while on every supported input the selected target is queried with probability one.
A geometric grid of modules makes one family work for all θ. The result is specific to the ratio-two (or any
fixed-ratio) ramp. Narrow ramps (η → 0 after the trees are fixed) escape it for almost every a. Theorems 5.1 and 5.2
supersede it in exponent.

### 5.2 Exponent one at π ≤ 1/2

**Theorem 5.1.** For each integer k ≥ 2 there is one family of depth τ_k = O(2^k(k + 1)^5) such that, for every
π ∈ (0, 1/2], every 2^{−k} ≤ a ≤ 1/2, every 0 ≤ η ≤ a and every ramp point p, no F ⊆ S(p) is π-closed. The family is
fixed before π and the window. It also has an unrestricted π-closed set of size O(k) + C_π. Consequently c*(π) = 1 for
every π ∈ (0, 1/2], even if the guarantee is relaxed to some ramp point per window.

The theorem covers the ratio-two ramp (a = η = θ/2), the narrow ramp of Theorem 4.2 (η → 0 after the trees) and
windows chosen after inspecting the trees. The window ratio is at most 2. *Unreviewed:* the same proof should extend to
η ≤ Ka for any fixed K.

*Proof sketch.* **Walk.** A module has H = 2^h cyclic layers of H vertices. Each vertex has its own block of input bits
encoding either "failure" or a successor in the next layer and a label in [H]. Choose the start layer uniformly, start
with all its vertices active, read all active blocks of a layer, move to their distinct successors, and continue for H
layers. This adapts the Las Vegas all-paths algorithm of [BSW05, §§2.1–2.2], which follows "all the paths forward in
time until the starting time slice is reached" and selects "the lexicographically smallest vertex that is in a cycle
and in time slice 0". With ideal uniform successors, E[D_{t+1} | D_t = s] ≤ s − s(s − 1)/(3H) for the number D_t of
active vertices. This gives expected total reads B = 4H(h + 1) and per-vertex read probability ≤ B/H², matching
[BSW05, Lemma 4] at W = H. A deadline of L = 3Bh block reads aborts with probability ≤ 1/H. For this, split the walk into
segments, each ending once 2B blocks have been read, and apply Markov's inequality to each segment conditionally on
the past.

**Canonical witness.** On abort (deadline or failed block) the module queries an abort target y_⊥. Otherwise it finds
the lexicographically first vertex on a directed cycle and queries the target y_j for its label j. Every cycle of the
partial graph meets the start layer, so all successful starts select the same target. Hence on **every** input
h_{y_⊥}(x) + h_{y_{t(x)}}(x) = 1, and one of the two targets is read with probability ≥ 1/2.

**Keeping blocks random at every fixed point.** Blocks have n = 128h² bits, decoded by von Neumann's trick (first
unequal pair in each of 2h groups of 32h pairs). Conditional on success, the 2h output bits are independent and fair for
any common bias in the block. Two probes run after the walk, with independent coins and ignoring its results. (i) A
*paired probe* with parameter r pairs blocks as (A, B). A pair of type A reads block A, and also reads block B if A's
first bit is 0. A pair of type B reads block B, and also reads block A if B's first bit is 1. For biases u, v the means
are about r(1 + v) and r(2 − u). One block's mean increases in its partner's bias, and the other's decreases, as in
matching pennies. For a given window, call the module whose r satisfies 0 ≤ a + η/2 − 3r/2 ≤ 3r/256 the *matching
module*. At the matching module no ramp point can be pure, and all biases lie strictly between 1/4 and 3/4. An exact
linear program sharpens this to within 0.038 of 1/2. (ii) An *equalizer probe* reads a uniform bit of a uniform block
and, if it is 1, a different uniform bit of that block. This gives a strictly smaller mean to a higher-bias bit, so all
biases within a block are equal at every ramp point, including ties at η = 0.

**Targets.** With biases in (1/4, 3/4), any encoding failure has probability ≤ 1/H, so μ(y_⊥) ≤ 2/H, and each label is
fair, so μ(y_j) ≤ 1/H. Both are below a, so every target has p = 0 and lies outside S. On every input supported on S,
some absent target is read with probability ≥ 1/2 ≥ π.

**One family for all windows.** Use modules with r_j = (1/2)(128/129)^j down to (2/3)2^{−k}, about 89k modules, run on
disjoint coordinates. For each window the first r ≤ 2(a + η/2)/3 matches. The depth is O(r^{−1}(h + 1)^5) per module,
and the total is O(2^k(k + 1)^5). **Exponent.** The lower bound uses θ = 2^{1−k} = o(τ_k^{−c}) for every c < 1. The
upper bound is Proposition 4.5. **A small closed set outside the support.** Freeze to one the modules with r ≥ π/4 and
every abort target. The walk then aborts immediately, and the success targets are never read. ∎

The result is asymptotic. With c_eff(k) = (k − 1)/log₂ τ_k, the family refutes closure only below c_eff = 0.23, 0.59,
0.92 at k = 20, 100, 1000. The size C_π of that closed set is large (about 2.9·10^18 coordinates at π = 1/2).
Restricting windows to a + η/2 ≤ 3/16 removes it.

**The theorem stops at π = 1/2.** Each module reads one of two targets on every input: it is a list-size-2 procedure. An
input can make about half the starts abort, and then both targets are read with probability about 1/2. On the matching
module there are closed subsets of the support for every π > 1/2 + r + 1/H + O(H^{−2}) (computed exactly on a reduced
module, that is, a single module with small H and short blocks; the code is not published).

### 5.3 Exponent one at every π, query form

**Theorem 5.2.** For each k ≥ 2 there is one family of depth τ_k = O(2^k(k + 1)^5) such that, for every 2^{−k} ≤ a ≤ 1/2,
every 0 ≤ η ≤ a, every ramp point p and every F ⊆ S(p), some i ∉ S(p) has h_i(1_F) = 1. So no F ⊆ S(p) is π-closed in
query form for any π ∈ (0, 1]. For each π there is an unrestricted closed set of size O(k) + C_π. Consequently
c*(π) = 1 for every π ∈ (0, 1] (asymptotically).

*Proof sketch.* Modify each module of Theorem 5.1 in one place. On abort, query the abort target y_⊥ (now a *marker*),
and if its answer is 0, query all H success targets y_1, …, y_H, ignoring their answers. The vertex-bit means do not
depend on the marker or the targets, so the fixed-point analysis of Theorem 5.1 is unchanged for vertex bits. With D the
abort event and C_j success with label j, μ(y_⊥) = Pr(D) ≤ 2/H and μ(y_j) = Pr(C_j) + Pr(D, X_⊥ = 0) ≤ 3/H < r ≤ a. So
the marker and all targets have p = 0. For any F ⊆ S(p), the marker is 0 on 1_F. If some start layer succeeds, with
canonical label j, then every success reads y_j and every abort also reads y_j. If all layers abort, every target is
read. Either way some target outside S is read with probability one. The small closed set outside the support freezes
the large modules and every marker; one marker at 1 switches the scan off. ∎

The scan adds at most H queries per module. An alternative for π < 1 runs t = ⌈log₂(1/(1 − π))⌉ independent walks on the
same blocks, giving one family per π (two reviews). *Unreviewed:* with labels decoupled from H (labels of k + 3 bits,
with more redundancy per block) the construction should cover every window ratio.

### 5.4 Query form against output form

The scan touches every candidate label on abort, but it never determines which label is canonical. Determining it would
cost a whole module, about H²n reads, not H. So Theorem 5.2 gives no output-form barrier.

**Corollary 5.3 (output form, π ≤ 1/2; derivation, not checked).** Fix k ≥ 2 and a window with 2^{−k} ≤ a ≤ 1/2 and
0 ≤ η ≤ a. Modify the matching module of Theorem 5.1 to output its target, and so query it. Then, for every
π ∈ (0, 1/2] and every ramp point p, no F ⊆ S(p) is π-output-closed. Hence c_out(π) = 1 on (0, 1/2].

*Proof sketch.* On every input the modified module has o_{y_⊥}(x) + o_{y_{t(x)}}(x) = 1, and both targets have p = 0, so
both lie outside S(p), and one of them is output with probability ≥ 1/2 ≥ π on 1_F for every F ⊆ S(p). Definition 2.4
quantifies over all families, so one module per window suffices for the exponent; the upper bound is Proposition 4.5. ∎

One module per window is needed, because a tree outputs a single position: the multi-module family of Theorem 5.1 has no
output-form version. The output form is what Lemma 2.2 needs. At π ∈ (1/2, 1), which is the pseudodeterministic regime
after amplification, the output-form exponent is not barred by Section 5. Section 6 identifies it.

On a *half-abort input* of a reduced module (one on which about half the start layers abort), an exact computation finds
that the natural output rule ("the canonical label if some walk succeeds, else y_⊥") stays at 1/2 + O(t/H) with t walks
(0.527 at H = 16, 0.5001 at H = 1024, t = 2), while the scan reads the canonical target with probability 1 (code not published).

## 6. Output closure and revealment

### 6.1 Sparse universes against half weight

Let Q(N, z) be the minimum depth of a FIND1(N, z) algorithm with success 2/3, without an appended query. Put
Q_*(z) = min_{N>z} Q(N, z) (the universe-free complexity) and P(n) = Q(n, ⌊n/2⌋). Q(N, z) is non-increasing in N
(restrict to a prefix), and Q_*(z) ≤ z + 1.

**Theorem 6.1.** For z ≥ 1 and n ∈ {2z, 2z + 1},

    Q_*(z) ≤ P(n) ≤ O((Q_*(z) + 1) log(Q_*(z) + 2)).

*Proof.* The first inequality holds by definition. For the second, fix N and a solver for FIND1(N, z). Amplify it to
success ≥ 5/6 by constant repetition and majority, and append the output query. Call the result A and let D ≥ 1 bound
its depth. Fix A first. For each virtual position v ∈ [N] choose a list of d = ⌈log₂(256D)⌉ independent uniform positions
of [n], independently across v. For a half-weight x, let virtual bit v be the OR of x over its list. The set Z of
virtual zeros then has independent membership, each with probability ≤ 2^{−d} ≤ 1/(256D). Z may have far more than z
members.

Call Z *bad* if for every R ⊆ Z with |R| ≤ z, a fresh run of A on y_R (the virtual string with zeros exactly R) touches
Z ∖ R with probability > ε = 1/6. To bound bad events without counting the possible R, run trials. Start with R = ∅. Run
A on y_R with fresh coins, testing membership in Z along its transcript. At the first hit of Z ∖ R, add the hit to R and
begin a new trial. Stop at a failed trial or after s = z + 1 successes. Given a bad Z, s successes occur with
probability ≥ ε^s. Unconditionally there are at most Ds membership tests, and untested indices give independent
Bernoulli answers even under adaptive selection. Each success uses a distinct positive answer. Hence

    ε^s Pr[Z bad] ≤ Pr[Bin(Ds, 2^{−d}) ≥ s] ≤ (ℯ D 2^{−d})^s,

and Pr[Z bad] ≤ (6ℯ/256)^s < 4^{−s}. Since n < 2s, a union bound over the at most 2^n promised x gives one fixed encoding
with no bad Z for any x. N does not enter.

The simulator, on input x, runs A on y_Z, answering each virtual query by the OR of its list. For analysis take a
witness R for x. Couple A on y_Z with A on y_R under identical coins. They differ only if a run touches Z ∖ R, which
has probability ≤ ε. So with probability ≥ 5/6 − ε = 2/3 the simulation outputs the canonical v of y_R. That v is not in
Z ∖ R: it is output and queried with probability ≥ 5/6, while Z ∖ R is touched with probability ≤ 1/6. So its virtual bit
is 1. Two witnesses give the same v, since both have probability > 1/2 on the same y_Z. Return the first actual 1 in v's
list. The cost is at most Dd. ∎

The union-bound frame is the one GIPS use for their Theorem 3 [GIPS21, p. 36:7]:
"If we uniformly and independently pick a subfamily F′ of cn trees from F for large enough constant c, it follows using
Chernoff bounds and a union bound that with positive probability over the choice of F′, for each x ∈ X of length n, a
uniformly chosen tree from F′ solves S on x with probability at least 2/3."
(There the family first succeeds with probability 3/4 and is then subsampled.)
The new step is the bound on adaptive discoveries. We make no claim that the logarithm is necessary.

**Corollary 6.2 (derived by both reviews).** For π ∈ (1/2, 1), output-form closure and half-weight pseudodeterministic
FIND1 are equivalent up to one logarithm. A linear output-form closure bound s(τ) = O(τ) implies psP^dt(FIND1) = Ω(n),
by Lemma 2.2. Conversely psP^dt(FIND1) = Ω(n) implies Q_*(z) = Ω(z/log z) by Theorem 6.1, and so output-form closure at
size O(τ log τ) in every universe, by Lemma 2.1. At polynomial scales, closure at size τ^{γ+o(1)} is equivalent to
psP^dt(FIND1) ≥ n^{1/γ−o(1)}. So the output form is not an easier target than FIND1 itself. Only proof strategies for
it, such as the support test, can be easier or harder.

### 6.2 The revealment exponent b

Let A be a randomized decision tree computing a total Boolean function f on N independent fair bits. Assume error at
most 1/3 on **every** input, worst-case depth at most D, and 1/3 ≤ Pr[f = 1] ≤ 2/3. Its **revealment** is
δ = max_i Pr[A reads i], averaged over input and coins.

**Definition 6.2a.** b is the infimum of c ≥ 0 for which some C > 0 has the following property. For all sufficiently
large D, every such algorithm (with any N) has δ ≥ C·D^{−c}.

The admissible set is closed upward. *One reader:* changing the balance interval to [1/4, 3/4] does not change b. An OR
or AND of two disjoint copies moves the mean into [1/3, 2/3] at constant cost.

**Lemma 6.3 (basic bound).** Dδ ≥ 4/81. Hence b ≤ 1.

*Proof.* Let g(x) = Pr[A(x) = 1]. Two runs on the same input agree with probability exceeding that for independent
inputs by 2 Var(g). By the hybrid coupling of [BSW05, §3, proof of Theorem 2(1)] (as in Lemma 4.1), the excess is at
most the probability of a common read, Σ_i δ_i² ≤ Dδ. The conditional means of g given f differ by at least 1/3, so
Var(g) ≥ Var(f)/9 ≥ (1/9)(2/9). ∎

[BSW05, Theorem 2(1)] gives Pr[wrong] ≥ Var(f)/8 − nδ²/4, where n is the number of variables. Lemma 6.3 replaces n by
the depth D, which is what Definition 6.2a needs. For zero-error trees the same form, Var(f) ≤ δD for ±1-valued f on
fair bits, follows from OSSS (Var f ≤ Σ δ_i Inf_i) and Inf_i ≤ δ_i [ABF, Ex. 8.45(a)].

A second route is [OSSS05, Theorem 3.2] (approximation version) after constant amplification. A third is the
distributional-error inequality of Jain and Zhang [JZ11] (see [ABF, Ex. 8.46(c)]): amplify to per-input error 1/12;
then (1/2)Σ δ_i Inf_i ≥ 1/3 − 1/12, so δ·I[f] ≥ 1/2; and I[f] ≤ s(f) ≤ bs(f) = O(R_ε(f)) = O(D) by Nisan's bound
[Nis91], so δ = Ω(1/D). (This route is unreviewed; Nisan's bound was not re-checked at source.)

**Bracket.** [BSW05, Theorem 1(1)] gives exactly balanced functions (their Lemma 3) evaluated with zero error on every
input, with revealment O(√(log N/N)) averaged over input and coins. Caching bounds the depth by N, so δ = O(√(log D/D)).
Hence **b ∈ [1/2, 1]**: b ≥ 1/2 from refereed results [BSW05] and the arithmetic above, and b ≤ 1 from Lemma 6.3. We
found no published statement of b or of its value. b is **open in both directions**.

### 6.3 Parity substitution

**Theorem 6.4 (proof sketch; full proof not included).** Let A be as above with D large. Substituting for each variable
a parity of d = O(log D) new bits, with O((D/δ) log D) new bits in total, some fixed substitution gives a composed total
function with Pr[1] ∈ [1/4, 3/4], computed by direct simulation with depth ≤ Dd, error ≤ 1/3 on every input, and maximum
revealment O(δ log D).

*Proof sketch.* Take k = ⌈10 log₂ D⌉, d = 4k and w = ⌈D/δ⌉. Use d disjoint blocks of w new bits. Each old variable gets
an independent row of d uniform slots, one per block, and its value is their XOR. Draw k independent new inputs. Except
with probability 2d·2^k ℯ^{−w/8} (Hoeffding), every nonzero parity of the columns has small bias in each block. Then
each row's k-bit vector has probability within 2^{−k}(1 ± 2^{k−d}), and the chance of using a given slot is ≤ 2/w even
given the vector. Comparing with an ideal experiment (likelihood ratio ≤ 2 over at most kD rows) and dominating slot use
by independent Bernoulli(2/w) marks bounds E R_j^k ≤ 2[(10kδ)^k + (ℯδ/4)^{8k}] + 2d·2^k ℯ^{−w/8} for the read
probability R_j of a new slot j. Markov at 40kδ and a union bound over the O(D² log D) slots give the revealment bound.
A second moment of the acceptance probability gives the balance. ∎

### 6.4 The output-form exponent equals b

A *failing point* is a ratio-two ramp point at which the support test fails.

**Lemma 6.5a (θτ > π² at a failing point).** If the output-form support test fails at a ratio-two ramp point at θ for a
family of depth τ with π > 1/2, then θτ > π².

*Proof.* At a failing point, on every supported assignment a unique canonical output J outside the ones has mass ≥ π, and
J ∈ U = {p < 1}. Both of two runs output, and hence query, J with probability ≥ π². Lemma 4.1 gives π² ≤ Σ_U μ_i² < θτ. ∎

**Theorem 6.5 (proof sketch; full proof not included).** For every fixed π ∈ (1/2, 1), c_out(π) = b. The second
direction rests on Theorem 6.4.

*Proof sketch.* **c_out ≤ b.** Suppose the support test fails at depth τ and small θ. Fix the bits of bias 0 or 1. On
every assignment to the fractional bits a unique canonical output J has mass ≥ π, and the appended query gives
Pr[J = i] ≤ μ_i/π < θ/π for each i. Group labels greedily until their J-mass first reaches 1/2. Membership of J in the
group is a total Boolean function with mean in [1/2, 1/2 + θ/π], computed with success π on every assignment. Simulate
each fractional bit by a block of ℓ = ⌈log₂(1000(τ + 1)/θ)⌉ fair bits compared with ⌊2^ℓ p_i⌋. There are at most 2τ/θ
blocks, so the laws couple with mismatch ≤ 1/500, and each new bit has revealment ≤ θ + τ2^{−ℓ}. Constant amplification
gives error ≤ 1/3, depth O_π(τ log(τ + 2)) and revealment O_π(θ). With Lemma 6.5a (θ ≥ π²/τ), failures at θ ≤ τ^{−c}
for c > b contradict an admissible exponent between b and c.

**c_out ≥ b.** Fix c < c′ < b. There are arbitrarily large D with algorithms of revealment δ ≤ D^{−c′}. Apply
Theorem 6.4. Take m = ⌈10 log₂ D⌉ disjoint copies, compute each with error ≤ D^{−4} by O_π(log D) repetitions, use the m
true values as an address, and output and query the target it indexes. On every input the true target has mass
≥ 1 − mD^{−4} > π. Set the data biases to 1/2 and the target biases to 0. Each target mean is ≤ (3/4)^m + mD^{−4}. Each
data bit has read mean u ≤ K_π δ log² D. Put θ = 4K_π δ log² D. Add an input-independent probing stage that reads each
data bit with marginal (3θ/4 − u)/(1 − u), selected with at most ⌈Σ⌉ probes by systematic sampling. Then every data mean
is exactly 3θ/4, so p is an exact ramp point. Every F inside its support lacks every target, and the true target is
output with probability > π. The depth is O_π(D log⁴ D), and θτ^c = o(1). ∎

**Scope.** The second direction exhibits one failing point. It does not defeat the selection of a favourable fixed point.
At π = 1/2 the canonical output need not be unique, and at π = 1 amplification to exact success needs another
argument; neither endpoint is covered. Together with Corollary 5.3, the π-dependence of the output form is the difference
between canonical evaluation (π > 1/2) and list-size-2 evaluation (π ≤ 1/2).

### 6.5 Consequences

Write β_F for the exponent of psP^dt(FIND1) at half weight (read with lim inf / lim sup if the limit does not exist).

**Proposition 6.6 (one reader).** β_F ≥ 1/(1 + b). (This uses only the first direction of Theorem 6.5.) The same
inequality also follows directly. A depth-τ half-weight solver on n bits makes every ramp point fail at θ = 4τ/n, since
then |S| ≤ n/2, so c_out ≥ 1/β_F − 1. No upper bound on β_F in terms of b is claimed. Hence
psP^dt(FIND1) = n^{1/2+o(1)} implies b = 1, and b = 1/2 would give psP^dt(FIND1) ≥ n^{2/3−o(1)}.

So the support test needs b < 1. That implies FIND1 bounds beyond √n; whether the converse holds is not known.
Low-revealment constructions can only give lower bounds on b. A proof of b < 1 needs a revealment lower bound.

**Worst-case depth against average cost (one reader).** The proof of [BSW05, Lemma 4] states that the expected number of
bits read is O(H log H + W). With BSW's parameters this is Θ(√(n log n)), while δ = O(√(log n/n)). So δ·E[cost] = O(log
n): under average cost the revealment exponent is 1 up to logarithms. The whole bracket [1/2, 1] is the gap between
worst-case depth and average cost. Moreover the worst case of BSW's own algorithm reads everything. BSW's layer maps are
h ↦ 2h + x_{h,t} mod H. Setting x_{h+H/2,t} = 1 − x_{h,t} makes every layer a permutation. The all-paths walk then never
merges paths and reads all n bits (checked by computation, exhaustively for H ≤ 16 and by sampling up to H = 256; code
not published). Capping by Markov's inequality (output a fair coin when the expected-cost budget is exceeded threefold)
turns a Las Vegas algorithm of worst-case expected cost E into a bounded-error algorithm of depth 3E with no larger
revealment. So b ≥ lim inf log(1/δ)/log E_max. Recursive majority and NAND-tree designs give 0.17–0.41 this way, below
BSW's 1/2.

**Proposition 6.7 (one reader; rests on the sketched Theorem 6.4).** b = 1 iff for every ε > 0 there are arbitrarily
large n and functions f on n bits with Pr[f = 1] ∈ [1/4, 3/4], computed with bounded error at worst-case depth n^{1/2+ε}
and revealment n^{−1/2+ε}. That is, b = 1 is a worst-case-depth version of [BSW05, Theorem 1(1)] up to n^{o(1)}. (Use
Theorem 6.4 for one direction and Lemma 6.3 for the other.)

A transitive f balanced under some product law μ_p, with bounded-error randomized complexity N^{1/2+o(1)}, would give
b = 1: symmetrizing over the automorphism group gives δ = R/N, and the block simulation of Theorem 6.5 moves μ_p to fair
bits.

**Remark (techniques).** GIPS remark that a linear FIND1 bound "would have to bypass sensitivity (and approximate
degree)". By Proposition 6.6, a proof of b < 1 gives FIND1 beyond √n, so it cannot be a direct application of
sensitivity or approximate degree to FIND1 (such measures could still be used for other functions inside such a proof).
It must also fail in the average-cost model, so it has to use Σ_i h_i(x) ≤ D at every input x, not only on average. This
is a remark, not a theorem.

## 7. Partial results on b

### 7.1 A weighted cubic inequality

Let f be a total function into {−1, 1} on independent bits with biases 0 < p_i < 1. Fix a randomized tree with error at
most ε < 1/2 on every input, and put κ = 1 − 2ε and v_i = p_i(1 − p_i). Write δ_i = E h_i(X), δ = max δ_i and
D = Σ δ_i (expected distinct reads; a worst-case budget may replace it). Let P_i be the event that flipping bit i changes
f. Fix an orientation of each bit. Call r **admissible** if it is increasing and r(upper) − r(lower) ≥ 1_{P_i} on every
edge in direction i.

**Theorem 7.1.** For every admissible r,

    16 Var(r) Σ_i v_i δ_i³ ≥ κ⁴ Var(f)².          (7.1)

For monotone or unate f, in a suitable orientation,

    4 Σ_i v_i δ_i³ ≥ κ⁴ Var(f),     hence δ √D ≥ κ² √Var(f).          (7.2)

*Proof.* The decision to read i is independent of x_i when the coins and the other bits are fixed. On a pivotal edge the
two endpoints must give different answers with probability ≥ κ under common coins, so h_i ≥ κ at both endpoints. (The
zero-error form is Inf_i ≤ δ_i, [ABF, Ex. 8.45(a)].) For weights w_i ≥ 0, let M = Σ_{i read} w_i(X_i − p_i), exposing
fresh bits in query order. Its increments form a martingale with E M² = Σ v_i w_i² δ_i. Bernoulli integration by parts
and the own-bit independence give

    κ Σ w_i v_i Pr(P_i) ≤ Σ w_i v_i E[h_i ∂_i r] = E[r M] ≤ √(Var(r) Σ v_i w_i² δ_i).

Let Y be the output. Its conditional means given f = ±1 differ by ≥ 2κ, so Cov(Y, f) ≥ κ Var(f). Apply the covariance
form of OSSS Theorem 3.2 [OSSS05, §3.3, inequality (6)] to each deterministic tree, for the function
that tree computes, with comparison function f; its ρ₁-influence equals 4v_i Pr(P_i) for ±1-valued f. Averaged over
coins this gives Cov(Y, f) ≤ 4 Σ δ_i v_i Pr(P_i). Set w_i = δ_i and square. For unate f take r = (1 + f)/2. ∎

The standard admissible r is the **standard chain rank**: the maximum number of changes of f along an increasing chain
from the bottom to x. Its range is [0, L], where L is the alternation, so δ√D·L ≥ κ² Var(f). By Markov's bound L =
O(2^t) for functions with t negations ([Mar58]; stated as [GMOR15, Prop. 4.3]), so balanced functions with t = o(log D)
have δ ≥ D^{−1/2−o(1)}.

The method is the read-sum martingale of O'Donnell and Servedio [OS07, Theorems 3 and 7], which is stated for
deterministic trees and exact computation, combined with OSSS Theorem 3.2 and the pivotal-read step.

### 7.2 Monotone and transitive functions

For transitive f, symmetrizing over a uniform automorphism preserves per-input error, expected cost under an iid law and
worst-case depth, and makes δ_i = D/N [ABF, Ex. 8.37(a)] (expected-cost zero-error form).

**Corollary 7.2 (bounded-error OSSS Theorem 2.1).** For monotone transitive f with per-input error ε, under the iid law
of bias p,

    D ≥ (κ⁴ Var(f)/(4p(1 − p)))^{1/3} N^{2/3}.

At κ = 1 and Var(f) = 1 this is exactly [OSSS05, Theorem 2.1] = [ABF, Theorem 8.66], which are stated for zero-error
trees (checked at source). The bounded-error form is, as far as we found, new. Its covariance step is known for
bounded error ([OSSS05, (6)]; [JZ11]). The new step is the pivotal-read bound h_i ≥ κ on pivotal edges, which replaces
exact computation in the O'Donnell–Servedio bound [OS07]. Targeted searches found no published
bounded-error version, but they were not exhaustive. Priority is not confirmed.

**Corollary 7.3.** (a) The bounded-error revealment exponent of unate functions lies in **[1/3, 1/2]**. The upper end is
(7.2). The lower end is [BSW05, Theorem 1(3)]: a balanced monotone function evaluated with zero error at revealment
n^{−1/3+o(1)}, with depth ≤ n by caching. (b) A transitive witness for b = 1 (balanced under some μ_p, worst-case cost
N^{1/2+o(1)}) needs alternation L ≥ N^{1/4−o(1)} in every orientation, hence at least (1/4 − o(1)) log₂ N negations. It
also needs Var(r) ≥ N^{1/2−o(1)} for every admissible r. (From (7.1): D³ ≥ κ⁴ Var(f)² N²/(4p(1 − p)L²).)

**Scope (one reader).** Theorem 7.1 is compatible with average cost, since D is expected reads. Applied to BSW's
algorithm (expected reads O(√(n log n)), δ = O(√(log n/n))), it forces the minimum variance of an admissible potential
for f_BSW to be at least Ω(√n/(log n)^{3/2}) = D_avg^{1−o(1)}. So no bound of the form "minimum potential variance
≤ D_avg^{1−α}" holds, and any argument from (7.1) to b < 1 must bound the potential variance using worst-case depth.

### 7.3 Exclusions for transitive witnesses

**Proposition 7.4.** For any product measure, any DNF of M terms with acceptance probability a ∈ (0, 1), and any
algorithm as in Section 7.1,

    δ ≥ κ(1 − a)/ln(M/a).

*Proof.* Select a satisfied term J on each accepted input by a fixed rule. Every pivotal variable occurs in J (the proof
idea of [ABF, Prop. 4.7]). For any term of positive probability, the probabilities that fresh bits violate its literals
sum to at most −ln of its probability, by 1 − u ≤ −ln u. With q_j = Pr[J = j | f = 1],
Σ_i v_i Pr(P_i) ≤ a(H(q) + ln(1/a)) ≤ a ln(M/a), in nats. The covariance bound of Theorem 7.1 and Var(f) = 4a(1 − a)
finish. ∎

At balanced order this is a corollary of known results: the DNF total-influence bound I[f] ≤ O(log s) [ABF, Theorem
4.20], OSSS Theorem 3.2, and an exact restriction identity from biased to fair bits. The new part is the entropy form.
For a transitive witness of b = 1, δ = N^{−1/2+o(1)}, so Proposition 7.4 forces **DNF size and CNF size at least
exp(N^{1/2−o(1)})**.

**Proposition 7.5.** If a transitive f has f(0^N) = f(1^N) = 0 and a DNF of M terms, then Pr_p[f = 1] ≤ M·4^{−κN/R} for
every iid bias p, where R is the worst-case randomized depth at error ε. (In the symmetrized algorithm each coordinate is
read with probability ≤ R/N at the all-zero input, so every term has at least κN/R positive literals, and likewise at
least κN/R negative literals.) ∎

**Proposition 7.6 (proof not included).** In the square Type 1 pointer construction with n rows and columns, the
acceptance probability is O(log² n/n) for any iid law on decoded cells. This applies to the transitive F_{1.1} of
Chakraborty, Kayal and Paraashar [CKP, Theorem 1.1, Definitions 2.36 and 2.38, §4.1], under the model as described here.
(Only one reader checked the model against the source.) ∎

The circular functions of Sun, Yao and Zhang [SYZ04, §3] and the minterm-cyclic functions [Cha05; Dru11] are excluded by
Proposition 7.5 or by (7.2). Collecting these, a transitive witness for b = 1 must be non-unate, of alternation
N^{1/4−o(1)}, of DNF and CNF size exp(N^{1/2−o(1)}) and of μ_p-total influence N^{1/2−o(1)}. BSW-type coalescing-walk
designs satisfy all of these. So, for the natural candidates we know, the search for a transitive witness for b = 1
reduces to a worst-case-depth BSW (Proposition 6.7). This is not a claim that no other candidates exist.

### 7.4 What the inequality can and cannot give for b

Theorem 7.1 would give b < 1 if every failing point (Section 6.4) of Theorem 6.5 admitted a balanced cut with an
admissible potential of variance O(D^{1−α}). Then δ = Ω(D^{−1+α/2}). We do not prove this.

**Proposition 7.7 (standard-rank barrier; proof sketch, full proof not included).** The low-revealment families of the
second direction of Theorem 6.5 can be modified, at the same power scales, so that every nonconstant balanced grouping
of the address labels is invariant under complementing all data bits and is at distance ≥ 1/8 from every unate function.
Moreover, in every orientation, its standard chain rank has L = Ω(D) and Var(r) = Ω(D²).

*Proof sketch.* Replace each data bit by the XOR of two bits. Add two banks of rare gadgets (a gate of D parity blocks
that opens with probability 2^{−D}, two parity-coded addresses and a switch of about D bits) and two markers whose XOR
selects a bank. Raising a marker lets a chain open the selected gate and toggle the cut once per switch bit, so the
standard rank jumps by about s/3 across the marker. Harris's inequality gives the distance bound. ∎

**Limits (one reader each).** The barrier is for the *standard* rank only. A separable potential removes the marker
term. A clamp potential that counts odd gate blocks makes each bank contribute o(1). So the minimum admissible variance
rises by at most 1/2 + o(1) under the modification. A one-line relaxation of Theorem 7.1, which imposes the edge
constraint only on a subset E_i ⊆ P_i at an additive cost 4Σ δ_i v_i Pr(P_i ∖ E_i), also removes it. What survives is
parity substitution itself: composing with XOR can raise the minimum potential variance (for example MAJ_n ∘ XOR_2 has
minimum variance Ω(n), against ≤ 1/4 for MAJ_n). However, b is invariant under parity substitution (answer block bits
with fresh coins until the last unread bit of a block). So any potential method must be applied after undoing
substitutions.

### 7.5 Remark 7.8 (monotone graph properties; one reader; priority not confirmed)

Let f be a nontrivial monotone property of n-vertex graphs on N = n(n − 1)/2 edge bits, with critical probability p_c
and q_c = 1 − p_c. Symmetrizing over S_n, Corollary 7.2 at p = p_c gives the bounded-error bound

    R_ε(f) ≥ (κ⁴/(4p_c q_c))^{1/3} N^{2/3} = Ω(n^{4/3}/(p_c q_c)^{1/3}).

O'Donnell, Saks, Schramm and Servedio prove this form for zero error [OSSS05, p. 1]. An exact computation covers four
properties on 4 vertices (code not published). The randomized decision-tree complexity of monotone graph properties
(the Yao–Karp conjecture) has a long literature. King [Kin91], Hajnal [Haj91] and Chakrabarti and Khot [CK07] give
bounds whose error models we have not checked at source. Whether this remark is new depends on the error model of
Hajnal's Ω(n^{4/3}), and secondary sources disagree: OSSS present their zero-error bound as superseding Hajnal's
[OSSS05, abstract and §2.3], Buhrman, Cleve, de Wolf and Zalka list Ω(n^{4/3}) as the best general zero-error bound
[BCWZ99, pp. 2 and 7], and the preprint [SW26] lists it as a bound on R(f). If Hajnal's bound holds with bounded error,
the new content here is only the p_c-dependence, and for p_c q_c bounded below the bound is Hajnal's. This needs
checking at source. A preprint of Sun and Wang [SW26] claims a bounded-error Ω(n^{3/2}) bound. If that
claim and the error models are as described there, the bound above is larger only when p_c q_c = o(n^{−1/2}). We rely on
none of these statements. Any of them may already contain a p_c-dependent bounded-error bound.

## 8. Prior art and related work

**Goldreich, Goldwasser and Ron.** ECCC TR12-101, footnote 8 (read at source; the ITCS 2013 version [GGR13] was not
checked) states that the majority version of FIND1 "cannot be solved by a non-adaptive pseudodeterministic algorithm
that makes less than |x|/6 queries". It adds that "the claim extends to adaptive algorithms by observing that any
adaptive pseudodeterministic algorithm for this problem can be converted into a non-adaptive one, while maintaining the
query complexity (cf. [2])", where [2] is Bar-Yossef, Kumar and Sivakumar, "Sampling algorithms: lower bounds and
applications" (STOC 2001) [BKS01] (record taken from GGR's reference list; not read). No proof of the non-adaptive bound
is written out; it is stated as an extension of their Theorem 4.1, Item 2.
- The non-adaptive linear bound, stated with its proof indicated as an extension of their Theorem 4.1, is prior art for
  the one-round case of Corollary 3.4.
- The adaptive clause, read literally, would give a linear bound for adaptive algorithms. Later refereed papers state
  that only Ω(√n) is known: GIPS [GIPS21, §7, p. 36:19] (Goldwasser is an author of both) and Ben-David and Ebtehaj
  [BDE26, p. 39:6]. We have not checked whether the cited conversion preserves canonical outputs.
- **This paper relies on the clause in neither direction.** If the adaptive clause holds as stated, the GIPS question is
  answered and Corollaries 3.4–3.5 and Theorem 4.3 are superseded at half weight. They would not be superseded in their
  universe-free, π-weak and list forms unless the conversion covers those settings.
- The same report's Theorem 4.1 (a heavy set of size ≤ 3q and a flip argument; a non-adaptive canonical searcher made
  deterministic) is the ancestor of the flip step in Corollary 3.4. It contains no two-run or collision argument.

**GIPS and later work.** [GIPS21] prove Ω(√n) for classical and quantum pseudodeterministic FIND1, and give a matching
quantum upper bound up to a logarithm. [AGL26, fn. 3] remove the logarithm, with details in their full version.
Aaronson, Gur and Li [AGL26] also restate the classical Ω(√N). Chattopadhyay, Dahiya and Mahajan [CDM23] study the
colouring formulation. They also show that BalancedFind1 = {(x, i) : (|x|₁ = |x|₀ ∧ x_i = 1) or |x|₁ ≠ |x|₀} has
randomized complexity O(1) and pseudodeterministic complexity Ω(n) [CDM23, ECCC TR23-039 rev. 1, Prop. 4.1]. There
pseudodeterminism is required on every input, including inputs on which every answer is valid, and the proof reduces to
a promise-Majority decision problem. Promise FIND1 has no canonicity requirement off the promise, so that reduction does
not apply; this is where the difficulty of the GIPS question sits. Goldreich, Goldwasser and Ron give a linear
pseudodeterministic lower bound for approximating the Hamming weight [GGR13, ECCC TR12-101, Cor. 4.2]; GIPS note that it
is not for a problem with easily verifiable solutions [GIPS21, fn. 1]. The problem Find-Support-Elem of Goldwasser,
Grossman, Mohanty and Woodruff [GGMW20], in the streaming model, is the one GIPS call similar [GIPS21, fn. 2]. We found
no bounded-round, list or universe-free statement for FIND1 in GIPS.

**Lists and replicability.** k-pseudodeterminism is Goldreich's multi-pseudodeterminism [Gol19, Def. 2.1]. Dixon et al.
[DPVV22] prove lower bounds for k-pseudodeterministic algorithms in the uniform and non-adaptive query models, for
k-dimensional Hamming weight, by Sperner's lemma. They note that their non-adaptive bound implies an Ω(log n) bound in
the adaptive model, and they conjecture Ω(n) there [DPVV22, §8]. We found no published adaptive k-pseudodeterministic
FIND1 bound (targeted searches only). Impagliazzo, Lei, Pitassi and Sorrell say their reproducibility definition "is
inspired by the literature on pseudodeterministic algorithms" [ILPS22, p. 2]. Running two trees on one input with fresh
coins is the defining concern of pseudodeterminism, so we tag the two-run step as standard. Topological methods in
replicability (Sperner, KKM, Borsuk–Ulam; for example [DPVV22] and list-replicability work [DPWV23]) force outputs to be
spread. Our Brouwer step instead shows that a hard input exists, before probabilistic rounding. The overlap is at the
level of method families.

**Revealment.** The term "revealment" was introduced by Schramm and Steif [SS10] (see [ABF, chapter notes, p. 245]).
Benjamini, Schramm and Wilson [BSW05] introduced low-revealment evaluation of balanced functions and the two-run overlap
bound (Section 4.1). O'Donnell, Saks, Schramm and Servedio [OSSS05] relate variance, revealment and influences. Garban
and Steif [GS14] survey the subject. Gross asks whether BSW's Theorem 2(1) extends to fractional algorithms that may err
[Gro22, §1.3, Q3] (preprint), so bounded-error revealment questions are raised there too. We found no prior use of
revealment for pseudodeterministic search lower bounds, and no published statement of b, of Theorems 5.1, 5.2, 6.1, 6.5,
Corollary 5.3, or of the two-round and list FIND1 bounds. These were targeted searches, including the list of works
citing BSW, and not an exhaustive priority search.

## 9. Open problems

1. **The value of b.** Is b < 1? By Proposition 6.6 this would give pseudodeterministic FIND1 lower bounds
   n^{1/(1+b)−o(1)}, beyond √n. A clean target is: every balanced function on O(D² log D) bits computed with bounded
   error at worst-case depth D has revealment ≥ D^{−1+α} for some α > 0 (Theorem 6.4 reduces to this dimension).
2. **A worst-case-depth BSW.** Is there a balanced function evaluated with bounded error at worst-case depth
   n^{1/2+o(1)} and revealment n^{−1/2+o(1)}? By Proposition 6.7 this is b = 1. It would eliminate the output-form
   support test as a strategy beyond √n, while leaving FIND1 open. The obstruction for BSW-type designs is inputs on
   which different start layers disagree about aborting. A fallback would have to be determined by the input, not by the
   random start.
3. **Output-collision bounds that charge only pivotal overlaps.** BSW's output-collision inequality charges every common
   read. A bound that charges only reads that change the output, for example Σ_i μ_i² Pr[i pivotal | both runs read i],
   could give c_out < 1 when the pivotal mass is small. Prior art for such a refinement was not searched.
4. **Potential variance under worst-case depth.** Does every bounded-error algorithm of worst-case depth D and
   revealment ≤ D^{−1+α′} compute a function with an admissible potential (after undoing parity substitutions) of
   variance ≤ D^{1−α}? By (7.1) this gives b < 1. The scope remark of Section 7.2 shows it fails with average cost.
5. **The GIPS conjecture**, psP^dt(FIND1) = Ω(n), is untouched by this paper.
6. **Removing logarithms.** The log factor of Theorem 6.1, the log log factor of Theorem 3.3, and the (log τ)^5 gap
   between the windows at which Theorems 5.1–5.2 fail and Proposition 4.5 succeeds.
7. **Selection.** Theorem 6.5 defeats the all-points support test. Whether a specially chosen fixed point or repair
   outside the support can do better is open. Repair outside the support at size O(τ polylog τ) is, in general,
   equivalent to near-linear closure, so it is a proof strategy rather than a weaker target.

## 10. Review status and limitations

The status at the top applies. In detail:
- **Lemmas 2.1–2.3.** Lemma 2.2 had three independent reviews of an unpublished longer proof. Lemma 2.1 and Corollary
  6.2 were derived independently by both reviews of Section 6.
- **Section 3.** Theorems 3.2–3.3 and Corollaries 3.4–3.5 had two independent reviews, each re-deriving every step. The
  explicit π-form after Corollary 3.4 is unreviewed. Remark 3.2a is one reader's derivation, checked by brute-force
  computation. Finner's inequality is used in the form restated in [PRW15]; the original was not read. The moment
  inequality was tested numerically by an adversarial hill-climb (non-vacuous cases, maximum ratio 0.53).
- **Section 4.** Lemma 4.1 and Theorems 4.2–4.3 had two reviews. Proposition 4.5 was re-derived independently several
  times. Remark 4.6's padding statement and Remark 4.7 are one reader's.
- **Section 5.** Proposition 5.0 and Theorems 5.1–5.2 had two reviews each, of longer proofs that are not included here;
  this draft gives proof sketches only. All are asymptotic. The "every ramp point" quantifier rests on the analytic
  argument. No computation enumerates a fixed point at these sizes. The window-ratio extensions are unreviewed.
  Corollary 5.3 is a derivation that has not been checked.
- **Section 6.** Theorems 6.1, 6.4, 6.5 and Lemma 6.3 had two reviews; Theorems 6.4 and 6.5 are given here as proof
  sketches only. Theorem 6.1 was also run end to end on a toy solver. No computation exercises the first direction of
  Theorem 6.5. Propositions 6.6, 6.7 and the worst-case/average-cost paragraph are one reader's.
- **Section 7.** Theorem 7.1, (7.2) and Propositions 7.4–7.7 had two reviews; Propositions 7.6 and 7.7 are given here
  without full proofs. Corollary 7.2 was derived by both reviews. The limits paragraph after Proposition 7.7 and Remark
  7.8 are one reader's. Proposition 7.6's model was checked against its source by one reader only.
- The code for the computations mentioned in the text is not published with this draft.
- The repairs made after the reviews were not re-checked, and this text is itself unchecked.
- Nothing here is machine-checked.

**Limitations.**
- *Prior art.* Searches were targeted, not exhaustive. Section 8's conflict with [GGR13] is unresolved.
- *Scope.* The barriers of Section 5 are about one strategy (the support test with linear ramps of ratio at most 2), in
  query form at every π ≤ 1, and in output form only at π ≤ 1/2 (Corollary 5.3). The equivalence of Theorem 6.5 is for
  the all-points support test at π ∈ (1/2, 1).

**What to attack first.** (1) The conditional query estimate in Theorem 3.2 (the cylinder argument and history-dependent
targets). (2) The equalities of Lemma 4.1 and Lemma 6.5a, and the requirement that U contain all fractional coordinates.
(3) The paired-probe argument of Theorem 5.1. (4) The discovery bound in Theorem 6.1. (5) The padding stage in the second
direction of Theorem 6.5, which makes p an exact ramp point. (6) The covariance step of Theorem 7.1 for bounded error.

## References

- [ABF] R. O'Donnell. *Analysis of Boolean Functions.* Cambridge University Press, 2014. Numbering and pages as in the
  author version, arXiv:2105.10386 (2021): Prop. 4.7 (p. 95), Theorem 4.20 (p. 99), Theorem 8.66 (p. 232),
  Ex. 8.37(a) (p. 241), Ex. 8.45(a) and 8.46(c) (p. 243), chapter notes (p. 245).
- [AGL26] H. Aaronson, T. Gur, J. Li. Pseudo-deterministic quantum algorithms. ICALP 2026, LIPIcs 374, paper 3;
  arXiv:2602.17647. p. 3:4, footnote 3.
- [BCWZ99] H. Buhrman, R. Cleve, R. de Wolf, C. Zalka. Bounds for small-error and zero-error quantum algorithms. FOCS
  1999; arXiv cs/9904019 v2, pp. 2 and 7.
- [BDE26] S. Ben-David, M. H. Ebtehaj. Faux determinism. CCC 2026, LIPIcs 383, 39:1–39:25,
  DOI 10.4230/LIPIcs.CCC.2026.39. p. 39:6.
- [BKS01] Z. Bar-Yossef, R. Kumar, D. Sivakumar. Sampling algorithms: lower bounds and applications. STOC 2001,
  pp. 266–275. (Record from the reference list of [GGR13]; not read.)
- [BSW05] I. Benjamini, O. Schramm, D. B. Wilson. Balanced Boolean functions that can be evaluated so that every input
  bit is unlikely to be read. STOC 2005, pp. 244–250, DOI 10.1145/1060590.1060627; arXiv math/0410282 v1. Theorems 1–2,
  §§2.1–2.2, Lemmas 3–4, §3 (proof of Theorem 2(1), p. 9).
- [CDM23] A. Chattopadhyay, Y. Dahiya, M. Mahajan. Query complexity of search problems. MFCS 2023, LIPIcs 272,
  34:1–34:15; ECCC TR23-039 rev. 1 (Prop. 4.1 there; numbering in the MFCS version not checked).
- [Cha05] S. Chakraborty. On the sensitivity of cyclically-invariant Boolean functions. CCC 2005, pp. 163–167,
  DOI 10.1109/CCC.2005.38; Discrete Mathematics & Theoretical Computer Science 13(4), 2011, DOI 10.46298/dmtcs.552;
  arXiv cs/0501026, §3. (Refereed records not checked.)
- [CK07] A. Chakrabarti, S. Khot. Improved lower bounds on the randomized complexity of graph properties. Random
  Structures & Algorithms 30(3), pp. 427–440, 2007, DOI 10.1002/rsa.20164. (Record not checked; error model not checked.)
- [CKP] S. Chakraborty, C. Kayal, M. Paraashar. Separations between combinatorial measures for transitive functions.
  Discrete Mathematics & Theoretical Computer Science 27:2, 2025, DOI 10.46298/dmtcs.11133; arXiv 2103.12355. Theorem
  1.1, Definitions 2.36, 2.38, §4.1. (Record not checked; arXiv version for this numbering not pinned.)
- [DPVV22] P. Dixon, A. Pavan, J. Vander Woude, N. V. Vinodchandran. Pseudodeterminism: promises and lowerbounds. STOC
  2022, pp. 1552–1565, DOI 10.1145/3519935.3520043. §3, Theorems 7.2, 7.8, §8.
- [DPWV23] P. Dixon, A. Pavan, J. Vander Woude, N. V. Vinodchandran. List and certificate complexities in replicable
  learning. NeurIPS 2023 (Advances in Neural Information Processing Systems 36), pp. 30784–30806; arXiv 2304.02240.
  (Record not checked; Definitions 3.1–3.2 not checked.)
- [Dru11] A. Drucker. Block sensitivity of minterm-transitive functions. Theoretical Computer Science 412(41),
  pp. 5796–5801, 2011, DOI 10.1016/j.tcs.2011.06.025; arXiv 1001.2052, §4. (Refereed record not checked.)
- [Fin92] H. Finner. A generalization of Hölder's inequality and some probability inequalities. Annals of Probability
  20(4), pp. 1893–1901, 1992, DOI 10.1214/aop/1176989534. (Original not read; used in the form restated in [PRW15];
  cited for this use in [GLSS15, p. 3].)
- [GG11] E. Gat, S. Goldwasser. Probabilistic search algorithms with unique answers and their cryptographic
  applications. ECCC TR11-136. §1.
- [GGMW20] S. Goldwasser, O. Grossman, S. Mohanty, D. P. Woodruff. Pseudo-deterministic streaming. ITCS 2020, LIPIcs
  151, 79:1–79:25. (Record from the reference list of [GIPS21]; not read.)
- [GGR13] O. Goldreich, S. Goldwasser, D. Ron. On the possibilities and limitations of pseudodeterministic algorithms.
  ECCC TR12-101 (footnote 8, Theorem 4.1 and Corollary 4.2 read at source); ITCS 2013, pp. 127–138 (record from the
  reference list of [GIPS21]; not checked).
- [GIPS21] S. Goldwasser, R. Impagliazzo, T. Pitassi, R. Santhanam. On the pseudo-deterministic query complexity of NP
  search problems. CCC 2021, LIPIcs 200, pp. 36:1–36:22. §2 (p. 36:6); Definition 2, Theorem 3 (p. 36:7); Theorem 4
  (p. 36:8); p. 36:11; §7 (p. 36:19); footnotes 1–2.
- [GLSS15] D. Gavinsky, S. Lovett, M. Saks, S. Srinivasan. A tail bound for read-k families of functions. Random
  Structures & Algorithms 47(1), pp. 99–108, 2015, DOI 10.1002/rsa.20532; arXiv 1205.1478 v1, Theorem 1.1.
- [GMOR15] S. Guo, T. Malkin, I. C. Oliveira, A. Rosen. The power of negations in cryptography. TCC 2015, LNCS,
  pp. 36–65, DOI 10.1007/978-3-662-46494-6_3; ECCC TR15-008, Prop. 4.3.
- [Gol19] O. Goldreich. Multi-pseudodeterministic algorithms. ECCC TR19-012, revision 2, Definition 2.1.
- [Gro22] R. Gross. Noise sensitivity from fractional query algorithms and the axis-aligned Laplacian. arXiv 2201.10350
  v1, §1.3. Preprint.
- [GS14] C. Garban, J. E. Steif. *Noise Sensitivity of Boolean Functions and Percolation.* Cambridge University Press,
  2014; Ch. VIII (lecture-note version read).
- [Haj91] P. Hajnal. An Ω(n^{4/3}) lower bound on the randomized complexity of graph properties. Combinatorica 11(2),
  pp. 131–143, 1991, DOI 10.1007/BF01206357. (Record not checked; error model not checked at source, see Remark 7.8.)
- [ILPS22] R. Impagliazzo, R. Lei, T. Pitassi, J. Sorrell. Reproducibility in learning. STOC 2022; arXiv 2201.08430 v2,
  pp. 2, 5, 32.
- [JZ11] R. Jain, S. Zhang. The influence lower bound via query elimination. Theory of Computing 7, pp. 147–153, 2011,
  DOI 10.4086/toc.2011.v007a010.
- [Kin91] V. King. An Ω(n^{5/4}) lower bound on the randomized complexity of graph properties. Combinatorica 11(1),
  pp. 23–32, 1991, DOI 10.1007/BF01375470. (Record not checked; error model not checked.)
- [Mar58] A. A. Markov. On the inversion complexity of a system of functions. Journal of the ACM 5(4), pp. 331–334,
  1958, DOI 10.1145/320941.320945. (Record not checked.)
- [MNSSTX16] F. Magniez, A. Nayak, M. Santha, J. Sherman, G. Tardos, D. Xiao. Improved bounds for the randomized
  decision tree complexity of recursive majority. Random Structures & Algorithms 48(3), pp. 612–638, 2016,
  DOI 10.1002/rsa.20598; arXiv 1309.7565, §1. (The ICALP 2011 version is by Magniez, Nayak, Santha and Xiao.)
- [Nis91] N. Nisan. CREW PRAMs and decision trees. SIAM Journal on Computing 20(6), pp. 999–1007, 1991. (Not re-checked
  at source.)
- [OS07] R. O'Donnell, R. A. Servedio. Learning monotone decision trees in polynomial time. SIAM Journal on Computing
  37(3), pp. 827–844, 2007, DOI 10.1137/060669309. Theorems 3 and 7.
- [OSSS05] R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio. Every decision tree has an influential variable. FOCS
  2005; arXiv cs/0508071. Abstract; Theorems 1.1, 2.1, 3.2; §§2.2–2.3; §3.3, inequality (6).
- [PRW15] C. Pelekis, J. Ramon, Y. Wang. Hölder-type inequalities and their applications to concentration and
  correlation bounds. arXiv 1511.07204, Theorem 2.1.
- [SS10] O. Schramm, J. E. Steif. Quantitative noise sensitivity and exceptional times for percolation. Annals of
  Mathematics 171(2), pp. 619–672, 2010. (Record not checked.)
- [SW26] X. Sun, C. Wang. An Ω(n^{3/2}) randomized query lower bound for monotone graph properties. arXiv 2612.06110 v2,
  pp. 1–2, Theorems 1–2. Preprint; its claims are not relied on.
- [SYZ04] X. Sun, A. C. Yao, S. Zhang. Graph properties and circular functions: how low can quantum query complexity
  go? CCC 2004, §3, Definition 4, Theorem 3.
