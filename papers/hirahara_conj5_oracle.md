# An oracle relative to which Hirahara's coNP/poly reduction conjecture for Gap-MINKT fails

[author]

Draft of 5 December 2026.

**Status.** Not peer reviewed. Checked by automated review only (two independent automated
reviews of the argument, and further automated reviews of this text; Section 9). Not
machine-checked. A read by an outside expert is needed before the result is
claimed.

Citations marked [verify] were not confirmed at source.

## Abstract

Hirahara (FOCS 2018) proved a non-black-box worst-case to average-case reduction for an
approximation problem Gap_{σ,τ}MINKT on time-bounded Kolmogorov complexity, and proposed, as a
route to excluding Heuristica, that Gap_{σ,τ}MINKT is NP-hard under coNP/poly-Turing reductions.
He noted that a relativization barrier applies to P/poly reductions but that "it is not known
whether a similar barrier applies to coNP/poly reductions".

We give such a barrier. Impagliazzo (CCC 2011, Theorem 3) built an oracle from random one-to-one
maps F_n : {0,1}^n → R_n into a range with Δ_n = ⌊2^{n^{1/8}}⌋ more points than the domain,
together with a censored NP oracle, and showed that DistNP ⊆ AvgP relative to it. We take this
oracle with the restrictions under which the range points outside the image of F_n (the
*holes*) stay hidden at every level (Proposition 3.2), and show that, with probability 1, the
language of holes is in coNP but, for every c < 1/8, is not decided at infinitely many input
lengths m by any nondeterministic machine of time 2^{m^{1/4}/2} with 2^{m^c} bits of advice, nor
by nondeterministic oracle circuits of size 2^{m^c}. So, relative to this oracle, DistNP ⊆ AvgP
and coNP ⊄ i.o.-NP/poly hold together. The proof is an encoding argument: if a nondeterministic
procedure with few queries decides the holes, then off a block of the domain that none of its
certificates touches, the procedure itself names all Δ_n holes among 2Δ_n candidates, which saves
about 2Δ_n bits in describing F_n.

Two consequences follow. (i) Combined with Hirahara's theorem, which he states relativizes, the
conjecture is false relative to this oracle for all parameters at least as large as those his
theorem yields there; this includes the wording "arbitrary parameters" of the ECCC revision of his
paper. (ii) Independently of Hirahara's theorem, "NP ⊄ coNP/poly ⇒ DistNP ⊄ AvgP", the
consequence of the conjecture that Hirahara states, has no relativizing proof (for the sampler
conventions of Section 2); the same holds for
every hypothesis H that holds at the oracle, in particular every H implied by a relativizing
argument from coNP ⊄ i.o.-NTIME[2^{n^{1/4}/2}]/2^{n^c} for some c < 1/8.

The proof uses standard oracle-construction techniques; we did not find the statement in the
literature. The result does not concern the conjecture for small time parameters τ, and it does
not answer Open Problem 1.20 of Ren and Santhanam, whose Gap-MINKT has a smaller gap.

## 1. Introduction

### 1.1 Hirahara's conjecture

Logarithms are to base 2. For a string x and a time bound t, K^t(x) is the length of a shortest
program M such that a fixed universal machine U outputs x from M within t steps. Hirahara [Hir18]
uses the following notions.
- MINKT[r] := {(x, 1^t) : K^t(x) < r(|x|)}, an NP language for every polynomial-time computable
  r.
- D_u generates an instance (x, 1^t) of size m by choosing t ∈ {1, …, m} and x ∈ {0,1}^{m−t}
  uniformly at random.
- For δ : ℕ → [0, 1], Avg_δP is the class of distributional problems (L, D) with an errorless
  heuristic polynomial-time algorithm: on every input it outputs L(x) or a failure symbol, and it
  fails with probability at most δ(m) over x ∼ D_m, for every instance size m. AvgP :=
  ⋂_{c∈ℕ} Avg_{m^{−c}}P.
- Promise-ZPP is the class of promise problems decided on every promise input by a zero-error
  randomized polynomial-time algorithm (correct answer, or "?" with probability at most 1/2).
- Gap_{σ,τ}MINKT is the promise problem on inputs (x, 1^t, 1^s) with YES instances K^t(x) ≤ s and
  NO instances K^{τ(|x|,t)}(x) > σ(|x|, s).

His main theorem, in the conference version [Hir18, p. 249], reads:

> **Theorem I.1 (Main).** Let r : ℕ → ℕ be any function such that for some constant c > 0, for
> all large n ∈ ℕ, n − c√n log n ≤ r(n) < n. Assume that (MINKT[r], D_u) ∈ Avg_{1/6m}P. Then,
> for some function σ(n, s) = s + O((log n)√s + (log n)²) and some polynomial τ(n, t), there
> exists a zero-error randomized polynomial-time algorithm that, on input (x, 1^t), outputs a
> program M of size |M| ≤ σ(|x|, K^t(x)) such that M outputs x in τ(|x|, t) steps.

His Corollary I.2 lists four statements with 1 ⇒ 2 ⇒ 3 ⇒ 4: (1) DistNP ⊆ AvgP; (2)
(MINKT[r], D_u) ∈ Avg_{1/6m}P for some admissible r; (3) the search version is solved by a
zero-error algorithm; (4) Gap_{σ,τ}MINKT ∈ Promise-ZPP, for some σ of the above form and some
polynomial τ. In §I.G he proposes a research program towards excluding Heuristica (the world in
which DistNP ⊆ AvgP but P ≠ NP), observes that "our proofs do relativize", recalls that
Impagliazzo's oracle [Imp] gives a relativization barrier against NP-hardness of
Gap_{σ,τ}MINKT under P/poly-Turing reductions, and then states [Hir18, p. 250]:

> **Conjecture I.5.** Let σ, τ be the parameters as in Theorem I.1. Gap_{σ,τ}MINKT is NP-hard
> under coNP/poly-Turing reductions. That is, NP ⊆ coNP^A/poly for any oracle A solving
> Gap_{σ,τ}MINKT.
>
> Note that the choice of reducibility is somewhat subtle: The relativization barrier applies to
> P/poly reductions, but it is not known whether a similar barrier applies to coNP/poly
> reductions. […]
>
> A positive answer to Conjecture I.5 implies the following: If NP ⊄ coNP/poly, then
> DistNP ⊄ AvgP. […] Currently, no worst-case hardness assumption on the polynomial-time
> hierarchy is known to imply DistNP ⊄ AvgP.

The ECCC version [Hir18e], revision 0, states the same text as Conjecture 5. Revision 1 (28
February 2019) renumbers Theorem I.1 as Theorem 4.21 and rewords the conjecture as an open
question [Hir18e, revision 1, p. 9]:

> **Open Question 2.1.** Prove the following (or explain why it is difficult to resolve): Let
> σ, τ be arbitrary parameters as in Theorem 4.21. Gap_{σ,τ}MINKT is NP-hard under
> coNP/poly-Turing reductions. That is, NP ⊆ coNP^A/poly for any oracle A that satisfies the
> promise of Gap_{σ,τ}MINKT.

followed by the same remark that a barrier for coNP/poly reductions is not known. Its §2.2 says
that "most of our results do relativize. (One potential exception is Corollary 4.23, where we use
a nonrelativizing proof technique of [BFP05].)" Corollary 4.23 is not used here. In the
quotations of Conjecture I.5 and Open Question 2.1, A denotes an oracle solving the Gap-MINKT
problem; in the quotation of Hirahara's P/poly barrier in Section 2, A denotes Impagliazzo's whole
oracle. In our own text the Gap-MINKT oracle is Q, Impagliazzo's oracle is 𝒪 = F + A, and A is
its censored NP part.

Ren and Santhanam [RS] restate the question (their Question 1.4, [RS, p. 2]: "Is GapMINKT NP-hard
under coNP/poly-Turing reductions?") and write [RS, p. 6]: "We did not manage to prove
non-hardness results under coNP/poly-Turing reductions, as mentioned in Question 1.4. We leave it
as an open problem."

### 1.2 Results

Let 𝒪 = F + A be Impagliazzo's oracle for his Theorem 3, with the restrictions of Section 3
(Proposition 3.2). Let L_hole be the set of range points of the maps F_n that are not in their
image, and let m denote the input length.

**Theorem 1.** With probability 1 over 𝒪:
1. DistNP^𝒪 ⊆ AvgP^𝒪, for samplers with the convention of Section 2 ([Imp], Theorem 3).
2. L_hole ∈ coNP^𝒪, and for every c < 1/8:
   - L_hole ∉ i.o.-NTIME^𝒪[2^{m^{1/4}/2}]/2^{m^c};
   - no family of nondeterministic 𝒪-circuits of size 2^{m^c}, with 𝒪-gates of fan-in at most
     the circuit size, decides L_hole at infinitely many input lengths.

   In particular coNP^𝒪 ⊄ i.o.-NP^𝒪/poly and coNP^𝒪 ⊄ i.o.-AM^𝒪.

The exponents are nearly tight in this world: L_hole is decided in time 2^{O(m^{1/8})} with
2^{m^{1/8}+O(log m)} bits of advice, and in deterministic time 2^{O(m^{1/4})} with no advice
(Proposition 5.2).

**Corollary 2.** Relative to 𝒪, and assuming Hirahara's statement that his Theorem I.1 and
Corollary I.2 relativize: for every σ ≥ σ_𝒪 and every polynomial τ ≥ τ_𝒪, where σ_𝒪, τ_𝒪 are
the parameters that his theorem yields relative to 𝒪, there is an oracle Q ∈ P^𝒪/poly solving
Gap_{σ,τ}MINKT^𝒪 with NP^𝒪 ⊄ coNP^{𝒪⊕Q}/poly. So Conjecture I.5 fails relative to 𝒪 in the
reading Hirahara uses for his own P/poly barrier, and Open Question 2.1 as worded ("arbitrary
parameters") fails relative to 𝒪. Neither has a relativizing proof.

**Corollary 3.** For every hypothesis H that holds relative to 𝒪, the implication
"H ⇒ DistNP ⊄ AvgP" (for the sampler conventions of Section 2) is false relative to 𝒪 and has no relativizing
proof. This applies to
H = "NP ⊄ coNP/poly", the hypothesis of Hirahara's stated consequence, and to every H implied by
a relativizing argument from X_c := "coNP ⊄ i.o.-NTIME[2^{n^{1/4}/2}]/2^{n^c}" for some
c < 1/8. Corollary 3 does not use [Hir18].

For H = "NP ≠ coNP" the barrier is already implied by [Imp], Theorem 3 (Remark 6.4). What is new
is the advice-robust form.

### 1.3 Why a new argument is needed

- *Impagliazzo's first oracle.* Hirahara's P/poly barrier uses the oracle of [Imp], Theorem 1,
  where each F_n is a permutation. Its hard language (bits of F_n^{−1}(y)) is in
  NP ∩ coNP ⊆ coNP/poly relative to that oracle, so it cannot witness NP ⊄ coNP/poly. Whether
  NP ⊄ coNP/poly holds relative to that oracle is not decided here. The injection construction
  of [Imp], Theorem 3, supplies a coNP predicate (being a hole) with many members per length, all hidden,
  and that is what the argument below uses.
- *Impagliazzo's Theorem 3 does not give it directly.* His average-case lower bound for a Σ₂
  language [Imp, Lemma 13] is against deterministic circuits: its proof simulates the circuit on
  all 2Δ_n inputs. If coNP^𝒪 ⊆ NP^𝒪/poly then Σ₂^𝒪 ⊆ NP^𝒪/poly, but Lemma 13 does not rule
  out NP/poly heuristics, and DistNP ⊆ AvgP does not apply to instances paired with
  oracle-dependent advice, which are not samplable.
- *The tally language of Ren and Santhanam.* Their relativized worlds without robust
  coNP-Turing reductions [RS, §6.1] use a hard language of the form {0^n : 𝒪 ∩ {0,1}^n ≠ ∅},
  which is tally and so in P/1. Advice-robust hardness needs many independent hidden bits per
  length, here Δ_n holes.
- *Single swaps are too weak.* Exchanging one image point with one hole changes the correct
  answer at two inputs. As far as we can see, arguments built on such single exchanges bound the
  success probability of a fixed procedure only by a constant, while the union bound over advice
  needs a bound below 2^{−(advice length)}. The encoding below uses all Δ_n certificates at
  once.

## 2. Preliminaries

**Classes.** NP^𝒪/poly is the class of languages decided by nondeterministic polynomial-time
𝒪-machines with polynomial advice; machines read the advice tape sequentially. A
nondeterministic 𝒪-circuit has ordinary inputs, nondeterministic inputs, Boolean gates of fan-in at
most 2, and 𝒪-gates; it accepts an input if some setting of the nondeterministic inputs makes it output 1.
Its size counts gates, and we require every 𝒪-gate to have fan-in at most the size
(Proposition 5.2(c) shows that some such bound is needed). For a class C, i.o.-C is the class of
languages that agree with some member of C at infinitely many input lengths; L ∉ i.o.-C means
every member of C errs at all but finitely many lengths. We use that AM ⊆ NP/poly length by
length (fix Arthur's coins after amplification), which relativizes.

**Average case.** We use Impagliazzo's convention [Imp, §1.2] (also that of Bogdanov and
Trevisan) for Theorem 1, item 1: a *sampler* S is a probabilistic polynomial-time machine that on
a random string r of length ℓ(n) outputs a string of length exactly n. DistNP is the class of
pairs (L, S) with L ∈ NP. A deterministic polynomial-time *errorless* heuristic for (L, S)
outputs L(x) or "?" on every input x; Avg_δP and AvgP = ⋂_c Avg_{n^{−c}}P are as in Section 1.1,
with n the length of the sampled string. This is the intersection that both [Imp] ("for every
polynomial p") and [Hir18] use. Hirahara's definition of samplability does not fix the output
length. His heuristic receives only x and runs in time polynomial in |x| ([Hir18, p. 248];
[Hir18e, revision 0, Definition 32]), so read literally DistNP ⊆ AvgP would imply NP ⊆ P:
for a sampler whose D_m is uniform on strings of length ⌊log m⌋, each such string has
probability at least 1/m > m^{−2}, so a heuristic with failure probability at most m^{−2} never
fails on them, and every length occurs. We therefore read his D_m as supported on instances of
size m, as his phrase "instance size m" indicates, which is the convention above. Theorem 1, Corollary 3 and
Hirahara's stated consequence "If NP ⊄ coNP/poly, then DistNP ⊄ AvgP" are meant in this sense.
The other standard way to avoid the degeneration, used by Levin and by Bogdanov and Trevisan,
gives the heuristic (x, 1^m) and lets it run in time polynomial in m; Lemma 3.3 holds in that convention
too: on input (x, 1^m), B outputs "?" if |x| > time_S(m) (which never happens on S(1^m)), and
otherwise uses T(m) := max(m, time_S(m)⁴, max_{k ≤ time_S(m)} time_M(k)), a fixed polynomial in
m that does not depend on x or 𝒪; the proof is then unchanged, so Theorem 1, item 1, and Corollary 3 hold there as well. We
refer to both as *the sampler conventions of this section*. Corollary 2 needs only D_u, which we
bring under the fixed-length convention in Section 6.1.

**Time-bounded Kolmogorov complexity relative to an oracle.** K^{t,𝒪}(x) is defined with a
universal machine that has access to 𝒪 as a language (Section 3 fixes the encoding);
Gap_{σ,τ}MINKT^𝒪 is the promise problem with YES instances K^{t,𝒪}(x) ≤ s and NO instances
K^{τ(|x|,t),𝒪}(x) > σ(|x|, s). A language Q *solves* a promise problem if it accepts every YES
instance and rejects every NO instance. Relative to 𝒪, Hirahara's conjecture reads:
NP^𝒪 ⊆ coNP^{𝒪⊕Q}/poly for every Q solving Gap_{σ,τ}MINKT^𝒪, where the reduction has access to
both 𝒪 and Q. This is the reading of his P/poly barrier.

**Readings of "the parameters as in Theorem I.1".** In Theorem I.1, σ and τ are quantified
existentially after the hypothesis, and τ depends on the running time of the assumed heuristic.
Three readings are possible.
- *(R-loc)* Relative to an oracle 𝒪, take σ_𝒪, τ_𝒪 as given by Theorem I.1 relativized to 𝒪.
  Hirahara reads his P/poly barrier this way: "it follows from a relativized version of Theorem
  I.1 that Gap_{σ,τ}MINKT^A is not NP^A-hard under P^A/poly-Turing reductions" [Hir18, p. 250].
- *(R-all)* Every σ of the form s + O((log n)√s + (log n)²) and every polynomial τ with
  τ(n, t) ≥ t. This is the wording of Open Question 2.1 ("arbitrary parameters"), and it is the
  reading under which the conjecture yields "NP ⊄ coNP/poly ⇒ DistNP ⊄ AvgP", since that
  derivation must cover whatever τ an unknown heuristic produces. The restriction τ ≥ t keeps the
  YES and NO sets disjoint; otherwise no Q solves the promise problem and the clause holds
  vacuously.
- *(R-small)* One fixed small τ, for example τ(n, t) = t·poly(n).

*Monotonicity.* Increasing σ or τ leaves the YES set unchanged and shrinks the NO set. So an
algorithm for Gap_{σ,τ}MINKT solves Gap_{σ',τ'}MINKT whenever σ' ≥ σ and τ' ≥ τ pointwise, and
the conjecture becomes stronger as σ, τ grow. Hence (R-all) implies (R-loc) at each oracle, and
(R-loc) implies (R-small) whenever the small parameters lie below σ_𝒪, τ_𝒪. This paper refutes
(R-loc) and (R-all) relative to 𝒪, not (R-small).

**Matching restrictions [Imp, §2].** Let D_1, …, D_k be disjoint finite sets and R_1, …, R_k
disjoint finite sets with |R_j| ≥ |D_j|. The matching variables are x_{a,b} for a ∈ D_j,
b ∈ R_j, with intended meaning "a is mapped to b". A *T-matchings term* is a conjunction of at
most T such variables that forms a partial matching within each pair (D_j, R_j); a
*T-matchings DNF* is a disjunction of such terms. A restriction ρ assigns some variables 0 or 1.
Following [Imp], Φ|ρ = 1 if some term has all its variables set to 1, Φ|ρ = 0 if every term has
a variable set to 0, and Φ|ρ is *constant* if one of these holds. ([Imp] also describes
constancy in terms of the matchings consistent with ρ. We use the syntactic definition above;
every statement below holds under either formulation.)

**Lemma 2.1 ([Imp], Lemma 5).** Let |D_k| = N_k and |R_k| = N_k + Δ_k for k = 1, …, m, and let
1 ≤ K_k ≤ N_k be integers with Δ_k ≤ K_k; let r := max_k K_k²/N_k. Independently for each k,
choose D'_k ⊆ D_k of size K_k and R'_k ⊆ R_k of size K_k + Δ_k uniformly at random, and a uniform
bijection σ_k from D_k ∖ D'_k onto R_k ∖ R'_k. Let ρ set x_{a,b} = 1 if σ_k(a) = b, leave x_{a,b}
unset if a ∈ D'_k and b ∈ R'_k, and set every other variable to 0. Then for every T-matchings DNF
Φ over these variables, Pr[Φ|ρ is not constant] ≤ 8mrT.

## 3. The oracle

We restate the construction of [Imp, §5], with the conventions we fix.

**Parameters.** For n ≥ 1 let
- Δ_n := ⌊2^{n^{1/8}}⌋;
- max_n := ⌊(1/8) log n⌋, N_{n,0} := 2^n, and N_{n,i} := ⌊2^{n/8^i}⌋ for 1 ≤ i ≤ max_n;
- D_{n,0} := {0,1}^n, and R_{n,0} := the first 2^n + Δ_n strings of {0,1}^{n+1} in
  lexicographic order. ([Imp] gives the sizes only; this encoding is our choice.)

Since (1/8) log n − 1 < max_n ≤ (1/8) log n, the size N := N_{n,max_n} satisfies
2^{n^{5/8}} ≤ N ≤ 2^{8n^{5/8}} (up to the rounding of N).

**Random choices.** Independently for each n:
- F_n is a uniformly random one-to-one map from D_{n,0} into R_{n,0};
- D_{n,max_n} ⊂ D_{n,max_n−1} ⊂ … ⊂ D_{n,1} ⊂ D_{n,0} is a uniformly random chain with
  |D_{n,i}| = N_{n,i}, independent of F_n.

Let R_{n,i} := F_n(D_{n,i}) for 1 ≤ i ≤ max_n, and let H_n := R_{n,0} ∖ F_n(D_{n,0}) be the set of *holes*; |H_n| =
Δ_n.

**Restrictions.** For 0 ≤ i ≤ max_n, ρ_{n,i} is the restriction of the matching variables of
(D_{n,0}, R_{n,0}) that
- sets x_{a,b} = 1 if a ∈ D_{n,0} ∖ D_{n,i} and F_n(a) = b;
- leaves x_{a,b} unset if a ∈ D_{n,i} and b ∈ R_{n,i} ∪ H_n;
- sets every other x_{a,b} to 0.

For i > max_n, ρ_{n,i} := F_n, the full assignment (x_{a,b} = 1 iff F_n(a) = b).

So the holes stay unset at every level i ≤ max_n. [Imp, §5] defines ρ_{n,i} as "the restriction
corresponding to D_{n,0}, R_{n,0}, D_{n,i}, R_{n,i}, F_n", by reference to [Imp, §2], which has a
one-family form (unset range of size K) and a multi-family form with range surplus ("R'_i will
be of size K_i + Δ_i"). We use the form with surplus, which is the one the proof of [Imp,
Lemma 13] uses ("the remaining unset queries of F_n form a random 1-1 function from a set of size
N_{n,max_n} into a set of size N_{n,max_n} + Δ_n"). Proposition 3.2 below shows that Theorem 1,
item 2, depends on this choice.

**The censored NP oracle A [Imp, §4–§5].** Write i(T) := ⌊½ log log T⌋ for T ≥ 2. On input
(M, x, 1^{T⁴}) with T ≥ 2, where M describes a nondeterministic oracle machine:
1. Let i := i(T). For each accepting computation path of length T of M^{F'+A}(x), where each
   F'_{n'} ranges over the one-to-one maps D_{n',0} → R_{n',0}, write the term consisting of the
   variables x_{a, F'(a)} for the points a at which the path queries F' (a query to any bit of
   F'(a) contributes the variable x_{a,F'(a)}). Let Φ be the disjunction of these terms, a
   T-matchings DNF over the families n' ≤ T.
2. Restrict Φ by ρ_{n',i} for every n' ≤ T. If the result is constant, return the constant;
   otherwise return "?".

The simulated queries of M to A are answered by A itself. They have length below T, hence time
parameter at most T^{1/4}, so the recursion is well founded. Inputs not of this form, including
those with T < 2, are answered 0. So for 2 ≤ T < 16 a path of length T makes no valid A-query
(a valid query has length at least 2⁴ = 16), and for T ≥ 16 every valid nested query has
2 ≤ T' ≤ T^{1/4}, hence i(T') ≤ i(T) − 1.

**The oracle as a language.** 𝒪 = F + A answers bit queries: (0, a, j) ↦ bit j of F_n(a) for
a ∈ {0,1}^n, and (1, q, k) ↦ bit k of a two-bit code of A(q) ∈ {0, 1, ?}. Machines, 𝒪-gates and
the universal machine for K^{t,𝒪} access 𝒪 in this way. Nothing below depends on this choice: in
A's DNF a path that reads only some bits of F'(a) still contributes the full variable x_{a,F'(a)},
so Φ still expresses "M accepts", and in Lemma 4.1 consistency is checked bit by bit.

**Lemma 3.1 (as [Imp], Lemma 10).** The answer of A to (M, x, 1^{T⁴}) is determined by the set of
restrictions ρ_{n,j} with n ≤ T and j ≤ i(T).

*Proof.* [Imp] states this for the permutation construction (Lemma 10) and defines A for the
injection construction "almost the same as before"; the proof is the same, and we include it. By
induction on T. The queries that M makes to A on paths of length T have length below T, hence
time parameter T' ≤ T^{1/4} and level i(T') ≤ i(T) − 1, and involve only families n ≤ T. By
induction their answers are determined by the ρ_{n,j} with n ≤ T and j ≤ i(T) − 1. These answers
determine Φ, since F' ranges over all one-to-one maps. The answer is Φ restricted by the
ρ_{n,i(T)}, n ≤ T. ∎

**Proposition 3.2 (the choice of restrictions).** Let 𝒪' = F + A' be defined as 𝒪, except that
for 1 ≤ i ≤ max_n the restriction ρ'_{n,i} leaves x_{a,b} unset only for a ∈ D_{n,i} and
b ∈ R_{n,i}, and so sets x_{a,y} = 0 for every hole y and every a. Then, for every choice of F
and of the chains, L_hole ∈ P^{𝒪'}. In particular Theorem 1, item 2, which holds for 𝒪 with
probability 1, fails for 𝒪'.

*Proof.* Let M_∃ be the machine that, on input y of length n+1, guesses a ∈ {0,1}^n, queries
F_n(a) and accepts iff the answer is y. On input y, check y ∈ R_{n,0}, let T := max(16, n,
time_{M_∃}(n)), a polynomial in n with i(T) ≥ 1, and query A' at (M_∃, y, 1^{T⁴}). The DNF is
Φ = ∨_a x_{a,y}, over the length-n family only. If i(T) > max_n, ρ'_{n,i(T)} = F_n and the answer
is truthful. Otherwise, with i := i(T): if y ∈ H_n, every x_{a,y} is set to 0 and the answer is
0; if y = F_n(a₀) with a₀ ∉ D_{n,i}, then x_{a₀,y} = 1 and the answer is 1; if y ∈ R_{n,i}, the
variables x_{a,y} with a ∈ D_{n,i} are unset, the others are 0, and the answer is "?" (with the
semantic notion of constancy it is 1). In either case y is a hole iff the answer is 0. ∎

**The language.** L_hole := {y ∈ {0,1}^{n+1} : n ≥ 1, y ∈ H_n}. A string y of length n+1 is in
L_hole iff y ∈ R_{n,0} (a polynomial-time check) and F_n(a) ≠ y for every a ∈ {0,1}^n. So
L_hole ∈ coNP^F ⊆ coNP^𝒪, and it has instances at every input length m ≥ 2.

**Average-case easiness.** For completeness we give a self-contained proof of the form of
[Imp, Lemma 12] that we use, including the parameters we need, for the oracle of this section. It
uses Lemma 2.1 and Lemma 3.1. [Imp, §5] states that the proof of DistNP^𝒪 ⊆ AvgP^𝒪 for this
oracle "is identical to before".

**Lemma 3.3.** Let M be a nondeterministic polynomial-time oracle machine and S an oracle sampler
with the convention of Section 2. Let B be the deterministic algorithm that, on input x of length
n, sets T := max(n, time_S(n)⁴, time_M(n)), queries A at (M, x, 1^{T⁴}) and returns the answer.
With probability 1 over 𝒪, B never returns a wrong Boolean answer about M^𝒪, and for all large n
it returns "?" with probability at most n^{−ω(1)} on x = S^𝒪(r) for a uniformly random r.

*Proof.* *Errorless.* If A returns 1, some term of Φ has all its variables set to 1 by
restrictions consistent with the true F, so M^𝒪 has an accepting path on x. If A returns 0,
every term has a variable set to 0, so no accepting path of M^𝒪 on x is consistent with the true
F. So every Boolean answer of B is correct.

Fix n, the random string r of S, and write i := i(T). All lengths below are at most T.

*Step 1: the instance is fixed at level i − 1.* The A-queries of S have length at most T^{1/4},
hence time parameter T' ≤ T^{1/16} and level i(T') ≤ i − 2, so by Lemma 3.1 they are determined
by the restrictions ρ_{n',j} with j ≤ i − 2. Condition on all of these. Then S is a decision
tree making at most T^{1/4} queries to F. A query to F_{n'} at a point outside D_{n',i−1} is
answered by ρ_{n',i−1}. If i − 1 > max_{n'}, then ρ_{n',i−1} = F_{n'} answers every query. If
i − 1 ≤ max_{n'}, then n' ≥ 2^{8(i−1)} ≥ log⁴T/2^{16}, and, given the conditioning, D_{n',i−1} is a
uniform N_{n',i−1}-subset of D_{n',i−2}, independent of the values of F_{n'} on D_{n',i−2}
(the chain is independent of F), so the F-answers that S sees do not bias it; each new query
point lies in D_{n',i−1} with probability at most 2N_{n',i−1}/N_{n',i−2} ≤ 2^{2 − 7n'/8^{i−1}}. Since 8^{i−1} ≤ (log T)^{3/2}/8,
this is at most 2^{2 − 56n'/(log T)^{3/2}} = 2^{−Ω(log^{5/2} T)}. By a union bound over the at most
T^{1/4} queries on the path, with probability 1 − T^{−ω(1)} the instance x = S^𝒪(r) is determined
by the restrictions ρ_{n',j} with j ≤ i − 1.

*Step 2: the answer is constant at level i.* Condition further on all ρ_{n',j} with j ≤ i − 1,
and assume x is determined by them. The A-queries of M in the simulation have time parameter at
most T^{1/4}, hence level at most i − 1, so Φ is determined; let Φ' be Φ restricted by the
ρ_{n',i−1}. For each family with max_{n'} < i, the restriction ρ_{n',i} = F_{n'} is a full
assignment; condition on these F_{n'}, which are independent of the other families, and restrict
Φ' accordingly. The result Φ'' is a T-matchings DNF over the families n' ≤ T with
max_{n'} ≥ i, so n' ≥ 2^{8i} ≥ log⁴T/2^8. For each such family, given ρ_{n',i−1}, the map F_{n'}
on D_{n',i−1} is a uniform injection into U_{n'} := R_{n',i−1} ∪ H_{n'}, a set of size
N_{n',i−1} + Δ_{n'}, and D_{n',i} is an independent uniform N_{n',i}-subset of D_{n',i−1}. By
symmetry, the unset range F_{n'}(D_{n',i}) ∪ H_{n'} is then a uniform (N_{n',i} + Δ_{n'})-subset
of U_{n'}, independent of D_{n',i}, and F_{n'} on D_{n',i−1} ∖ D_{n',i} is a uniform bijection onto
its complement. So the new part of ρ_{n',i} is exactly a random restriction of Lemma 2.1 on the
universe (D_{n',i−1}, U_{n'}) with K = N_{n',i} and surplus Δ_{n'} ≤ K (as
N_{n',i} ≥ N_{n',max_{n'}} ≥ 2^{n'^{5/8}} ≥ Δ_{n'}), independently across families. Lemma 2.1, with
at most T families, bounds the probability that Φ'' restricted by these is not constant by
8T² · max_{n'} N_{n',i}²/N_{n',i−1} ≤ 8T² · max_{n'} 2^{2 − 6n'/8^i}. Since 8^i ≤ (log T)^{3/2} and
n' ≥ log⁴T/2^8, this is T^{−ω(1)}.

*Step 3: averaging.* By Steps 1 and 2, for each r, the probability over 𝒪 that B returns "?" on
S^𝒪(r) is at most ε(n) = T^{−ω(1)} = n^{−ω(1)}, since n ≤ T ≤ poly(n). So the expected
probability over r is at most ε(n). By Markov's inequality, the probability over 𝒪 that it
exceeds n²ε(n) is at most 1/n². Since Σ_n 1/n² < ∞, the Borel–Cantelli lemma gives: with
probability 1, for all large n, B returns "?" with probability at most n²ε(n) = n^{−ω(1)}. ∎

Every pair in DistNP^𝒪 has the form (L(M^𝒪), S^𝒪) for some pair (M, S), and there are countably
many pairs. A failure probability of n^{−ω(1)} lies in every Avg_{n^{−c}}P (patch finitely many
lengths by a table), so Lemma 3.3 gives DistNP^𝒪 ⊆ AvgP^𝒪 with probability 1. This is item 1 of
Theorem 1, which is [Imp], Theorem 3.

## 4. The Hole Lemma

### 4.1 Conditioning

Fix n and write Δ := Δ_n, D* := D_{n,max_n} and N := |D*| = N_{n,max_n}. Let Ξ_n consist of:
- F_{n'} and the chain D_{n',·} for every n' ≠ n;
- the chain D_{n,·};
- the values of F_n on D_{n,0} ∖ D*.

Let R* := R_{n,0} ∖ F_n(D_{n,0} ∖ D*); then |R*| = N + Δ.

- **(C1)** Given Ξ_n, f := F_n restricted to D* is a uniformly random one-to-one map from D*
  into R*, and H_n = R* ∖ f(D*). (F_n is a uniform injection independent of the chains;
  conditioning a uniform injection on its values outside D* leaves a uniform injection of D*
  into the unused part of the range.)
- **(C2)** Ξ_n determines ρ_{n,j} for every j ≤ max_n: D_{n,j} ⊇ D*, the values of F_n on
  D_{n,0} ∖ D_{n,j} are given, and the unset range is
  R_{n,j} ∪ H_n = F_n(D_{n,j} ∖ D*) ∪ R*. It also determines ρ_{n',j} for all n' ≠ n and all j.
  (This uses that the holes stay unset at every level; compare Proposition 3.2.)
- **(C3)** Hence, by Lemma 3.1, Ξ_n determines the answer of A to every query
  (M', x', 1^{T⁴}) with T ≤ 2^{n^{1/4}/4}: for such T,
  i(T) ≤ ½ log log 2^{n^{1/4}/4} = (1/8) log n − 1 < max_n.

### 4.2 Local procedures

A nondeterministic 𝒪-procedure P (an oracle machine with a fixed advice string, or a
nondeterministic 𝒪-circuit) is *(n, q)-local* if on inputs of length n+1
- every computation path makes at most q queries to F, and
- every query (M', x', 1^{T⁴}) to A on any path has T ≤ 2^{n^{1/4}/4}.

*Examples.* A nondeterministic machine with running time t ≤ 2^{n^{1/4}} on inputs of length n+1
is (n, t)-local: a query of length at least T⁴ written within time t has T ≤ t^{1/4}. A
nondeterministic 𝒪-circuit of size s ≤ 2^{n^{1/4}} with 𝒪-gate fan-in at most s is
(n, s)-local.

### 4.3 Statement and proof

**Lemma 4.1 (Hole Lemma).** Fix n with Δ_n ≥ 1 and any value of Ξ_n. Let λ := ⌊N/Δ⌋ and let P
be an (n, q)-local procedure with

    q·Δ < λ.    (∗)

Then

    Pr_f[ P decides L_hole correctly on every y ∈ R* ] ≤ λ / C(2Δ, Δ).

*Proof.*

*Step 0: reduction to a query problem.* By (C3), every answer of A that P can receive is a fixed
function of Ξ_n, and so is every answer of F outside D* (at length n or any other length). So,
given Ξ_n, P is a nondeterministic procedure with query access to f only. A *path* of P on input
y records its nondeterministic choices and the answers it receives; call it *consistent* with a
partial map g if every point a ∈ D* at which it queries (a bit of) f lies in the domain of g and
every such answer agrees with g(a). P^f accepts y iff some accepting path for y is consistent
with f, and every path queries f at no more than q points of D*. Let
Acc(f) := {y ∈ R* : P^f accepts y} and H(f) := R* ∖ f(D*). Let 𝒞 be the set of one-to-one maps
f : D* → R* with Acc(f) = H(f). By (C1), H(f) = H_n, so P decides L_hole correctly on R* exactly
when f ∈ 𝒞.

*Step 1: certificates.* For f ∈ 𝒞 and y ∈ H(f), let π_y(f) be the lexicographically first
accepting path for y that is consistent with f, and let X_y ⊆ D* be the set of points of D* at
which it queries f; |X_y| ≤ q. Let X(f) := ∪_{y ∈ H(f)} X_y, so |X(f)| ≤ qΔ.

*Step 2: an untouched block.* Order D* lexicographically and split its first λΔ elements into λ
consecutive blocks Z_1, …, Z_λ of Δ elements each. This partition depends only on D*, which Ξ_n
fixes. X(f) meets at most qΔ blocks, so by (∗) some block is disjoint from X(f); let j(f) be the
least such index.

*Step 3: the description.* For f ∈ 𝒞 write j := j(f), g := f restricted to D* ∖ Z_j, and
W_j := R* ∖ g(D* ∖ Z_j). Then |W_j| = (N + Δ) − (N − Δ) = 2Δ, f maps Z_j into W_j, and
H(f) = W_j ∖ f(Z_j). So β := f restricted to Z_j is a bijection from Z_j onto W_j ∖ H(f), and
f = g ∪ β.

*Step 4: the procedure names the holes.* For an index j and a one-to-one map g from D* ∖ Z_j into
R*, let

    K(j, g) := {y ∈ W_j : some accepting path of P on y is consistent with g}.

We claim K(j(f), g) = H(f) for every f ∈ 𝒞, with g as in Step 3.
- (⊇) For y ∈ H(f), the path π_y(f) queries f only at points of X_y, which is disjoint from Z_j,
  and f agrees with g there. So π_y(f) is consistent with g.
- (⊆) A path consistent with g is consistent with every extension of g, in particular with f. So
  if y ∈ K(j, g) then y ∈ Acc(f) = H(f).

*Step 5: counting.* By Steps 3 and 4, every f ∈ 𝒞 is of the form g ∪ β, where j ranges over λ
values, g over the one-to-one maps from D* ∖ Z_j (size N − Δ) into R* (size N + Δ), of which
there are (N + Δ)!/(2Δ)!, and β over the Δ! bijections from Z_j onto W_j ∖ K(j, g), a set
determined by (j, g). So

    |𝒞| ≤ λ · (N + Δ)!/(2Δ)! · Δ!,

while there are (N + Δ)!/Δ! one-to-one maps from D* into R*. By (C1), f is uniform among them,
so

    Pr[f ∈ 𝒞] ≤ λ · (Δ!)² / (2Δ)! = λ / C(2Δ, Δ). ∎

**Numbers.** With C(2Δ, Δ) ≥ 4^Δ/(2√Δ), λ ≤ N ≤ 2^{8n^{5/8}} and log Δ ≤ n^{1/8},

    λ / C(2Δ, Δ) ≤ 2^{8n^{5/8} + n^{1/8} + 1 − 2Δ_n}.

This uses the upper bound on N. Condition (∗) holds whenever q ≤ N/(4Δ²), which by the lower
bound N ≥ 2^{n^{5/8}} includes every q ≤ 2^{n^{1/4}} for large n.

**Remarks on the hypothesis.**
- The procedure that rejects every input is (n, 0)-local and errs, since Δ_n ≥ 1.
- The coNP procedure that queries all of D_{n,0} is (n, 2^n)-local and always correct. Condition
  (∗) is what excludes it; more generally (∗) fails for any procedure that queries a constant
  fraction of D*.
- For a permutation (Δ = 0) there are no holes, and the argument degenerates, as it must.

## 5. Theorem 1

**Proof of Theorem 1, item 1.** This is [Imp], Theorem 3; Lemma 3.3 and the paragraph after it
give a self-contained proof.

**Proof of Theorem 1, item 2.** Fix c < 1/8 and write m = n + 1 for the input length.
1. *Machines.* Fix a nondeterministic oracle machine M, clocked to run in time
   t(m) := 2^{m^{1/4}/2}, with advice strings of length a(m) := 2^{m^c}.
2. An A-query written within time t(m) has T ≤ t(m)^{1/4} = 2^{(n+1)^{1/4}/8} ≤ 2^{n^{1/4}/4},
   and t(m) ≤ 2^{n^{1/4}} for large n. So for every advice string α the procedure M(·, α) is
   (n, t(m))-local and satisfies (∗).
3. By Lemma 4.1 and a union bound over the at most 2^{a(m)+1} advice strings, for every value of
   Ξ_n,

       Pr[ some α makes M(·, α) decide L_hole on {0,1}^{n+1} | Ξ_n ]
           ≤ 2^{a(m) + 1 + 8n^{5/8} + n^{1/8} + 1 − 2Δ_n} ≤ 2^{−Δ_n}

   for large n, since a(m) = 2^{(n+1)^c} is o(Δ_n). (Correctness on {0,1}^{n+1} implies
   correctness on R* ⊆ {0,1}^{n+1}.)
4. The bound holds for every value of Ξ_n, so it holds unconditionally.
5. Since Σ_n 2^{−Δ_n} < ∞, the Borel–Cantelli lemma gives: with probability 1, for all but
   finitely many n, no advice string makes M correct at length n+1. No independence across n is
   needed.
6. There are countably many machines M; intersect the probability-1 events.
7. *Circuits.* With 𝒪-gate fan-in at most s, a nondeterministic 𝒪-circuit of size s is described
   by O(s² log s) bits, so there are at most 2^{O(s² log s)} of them. For s = 2^{m^c},
   s² log s = 2^{2m^c + O(log m)} = o(Δ_n), and each such circuit is (n, s)-local. The same
   sum converges.
8. Take the intersection over a sequence c_k ↑ 1/8, and with the probability-1 event of item 1. ∎

The consequences coNP^𝒪 ⊄ i.o.-NP^𝒪/poly and coNP^𝒪 ⊄ i.o.-AM^𝒪 follow, the second since
AM^𝒪 ⊆ NP^𝒪/poly length by length. Since machines read their advice sequentially, a machine of
time t uses at most t advice bits, so for time bounds t(m) ≤ 2^{m^c} the advice length in item 2
may be arbitrary.

**Remark 5.1 (the advice exponent 1/8).** At input length n + 1 the argument also works with
advice of length 2^{n^{1/8}}: the union bound is then
2^{2^{n^{1/8}} + 1} · 2^{8n^{5/8} + n^{1/8} + 1 − 2⌊2^{n^{1/8}}⌋} = 2^{−Δ_n + O(n^{5/8})}, which is
still summable.

**Proposition 5.2 (sharpness in this world).** For every oracle in the support:
- (a) *Advice and size.* L_hole is decided at input length n + 1 by table lookup from the list
  of the Δ_n holes, which has Δ_n(n+1) = 2^{n^{1/8} + O(log n)} bits, in time 2^{n^{1/8} +
  O(log n)}; a circuit of size 2^{n^{1/8} + O(log n)} with no 𝒪-gates does the same. Since
  2^{n^{1/8} + O(log n)} ≤ 2^{m^{1/4}/2}, neither the advice exponent nor the circuit-size
  exponent c in item 2 can exceed 1/8.
- (b) *Time.* Let T := 2^{4n^{1/4}}. Then i(T) = ⌊1 + (1/8) log n⌋ = max_n + 1, so ρ_{n,i(T)} =
  F_n. Let M_∃ be the machine that guesses a ∈ {0,1}^n, queries F_n(a) and accepts iff the
  answer is y. Its DNF involves only the variables of the length-n family, which ρ_{n,i(T)} sets
  completely, so A answers (M_∃, y, 1^{T⁴}) truthfully. Checking y ∈ R_{n,0} and negating that
  answer decides L_hole. Hence L_hole ∈ DTIME^𝒪[2^{O(m^{1/4})}]
  with no advice (the query has length about 2^{16n^{1/4}}). The cut-off 2^{n^{1/4}} in the
  definition of locality, and the time bound in item 2, are therefore tight up to the constant
  in the exponent.
- (c) *Fan-in.* With unbounded 𝒪-gate fan-in, one 𝒪-gate holding the query of (b), together
  with O(n) Boolean gates for the check y ∈ R_{n,0} and for decoding the answer, decides L_hole,
  so the circuit statement needs a fan-in bound (fan-in at most the size, or any bound
  well below 2^{16n^{1/4}}).

**Consistency checks.**
- *DistNP^𝒪 ⊆ AvgP^𝒪 is not contradicted.* The holes are a 2^{−n + n^{1/8}} fraction of R_{n,0}.
  For y outside the unset range at the level of a short query, A answers "is y in the image of
  F_n?" correctly, so L_hole is errorlessly easy on average, as the complement of an NP language
  must be at 𝒪.
- *Known relativizing theorems.* Hirahara and Nanashima show, for every oracle and every k ≥ 1,
  that DistΣ_{k+1} ⊆ AvgP implies Σ_k ⊆ DTIME[2^{O(n/log n)}] [HN, Appendix A, Theorem 17]. At 𝒪,
  DistΣ₂^𝒪 ⊄ AvgP^𝒪 by [Imp], Theorem 3, so this does not apply. In any case
  L_hole ∈ DTIME^𝒪[2^{O(m^{1/4})}] by Proposition 5.2(b).

## 6. Corollaries

### 6.1 Hirahara's conjecture

**Corollary 2 (restated).** Let 𝒪 satisfy items 1 and 2 of Theorem 1. Assume that [Hir18,
Theorem I.1 and Corollary I.2 (2 ⇒ 3 ⇒ 4)] relativize, as stated in [Hir18, §I.G] and in
[Hir18e, revision 1, §2.2]. Let σ_𝒪 and τ_𝒪 be the parameters they yield relative to 𝒪. Then
for every σ ≥ σ_𝒪 and every polynomial τ ≥ τ_𝒪 (pointwise) there is a language Q ∈ P^𝒪/poly
that solves Gap_{σ,τ}MINKT^𝒪 and satisfies NP^𝒪 ⊄ coNP^{𝒪⊕Q}/poly.

*Proof.*
1. *The hypothesis of Theorem I.1 at 𝒪.* Let r(n) := max(0, n − 1), which satisfies
   n − c√n log n ≤ r(n) < n for all n ≥ 1. The language MINKT[r]^𝒪 := {(x, 1^t) : K^{t,𝒪}(x) < r(|x|)} is in
   NP^𝒪. Write k for the instance size of D_u (Hirahara's m) and encode the instance (x, 1^t),
   with t ∈ {1, …, k} and |x| = k − t, as the string 1^t 0 x, of length exactly k + 1; the
   encoding determines k, t and x and is computable both ways in polynomial time. Let S_u be the
   sampler that on 2k² random bits chooses t ∈ {1, …, k} by rejection sampling (t := 1 if every
   trial fails) and x ∈ {0,1}^{k−t} uniformly, and outputs the string 0 at n = 1; it follows the
   convention of Section 2 with n = k + 1, and its output distribution is within statistical
   distance 2^{−k} of D_u. The encoded language {1^t 0 x : t ≥ 1, (x, 1^t) ∈ MINKT[r]^𝒪} is in
   NP^𝒪, so item 1, with AvgP = ⋂_c Avg_{n^{−c}}P taken at c = 2, gives a deterministic errorless
   heuristic B whose probability of "?" on S_u is at most (k + 1)^{−2}, hence at most
   (k + 1)^{−2} + 2^{−k} ≤ 1/(6k) on D_u for all k ≥ 7. Answering the sizes k ≤ 6 from a table,
   (MINKT[r]^𝒪, D_u) ∈ Avg_{1/6m}P^𝒪 in Hirahara's sense. No probability-1 event beyond items 1
   and 2 is used. (Remark: Hirahara's step 1 ⇒ 2 reads AvgP ⊆ Avg_{1/6m}P, which is why AvgP is
   the intersection over c; the route above goes to 2 directly.)
2. *Easiness.* Theorem I.1 and Corollary I.2 (2 ⇒ 3 ⇒ 4), relativized, give
   Gap_{σ_𝒪,τ_𝒪}MINKT^𝒪 ∈ Promise-ZPP^𝒪. By monotonicity (Section 2), the same algorithm solves
   Gap_{σ,τ}MINKT^𝒪 for all σ ≥ σ_𝒪 and τ ≥ τ_𝒪.
3. *Adleman's argument, relativized [Adl].* Run the zero-error algorithm 2|z| + 2 times on input
   z and output its first answer other than "?", or 0 if there is none. On each promise input the
   error probability is below 2^{−2|z|−1}. By a union bound over the inputs of each length, one
   string of coins per length is good for all of them. Hard-wiring these coins gives a
   P^𝒪/poly algorithm; let Q be the language it decides. Q agrees with the promise problem on
   YES ∪ NO, so Q solves it, and Q ∈ P^𝒪/poly.
4. *Collapse.* Suppose NP^𝒪 ⊆ coNP^{𝒪⊕Q}/poly, via a co-nondeterministic reduction running in
   time n^c with advice α_n. Replace each Q-query, of length ℓ ≤ n^c, by the P^𝒪/poly
   computation with its advice β_ℓ. The combined advice α_n β_0 β_1 … β_{n^c} has polynomial length,
   so NP^𝒪 ⊆ coNP^𝒪/poly, and by complementation coNP^𝒪 ⊆ NP^𝒪/poly. This contradicts item 2.
   ∎

Corollary 2 uses only Theorem I.1 and Corollary I.2, that is, Theorem 4.21 and Corollary 4.22 of
[Hir18e, revision 1], by the zero-error route. It does not use Corollary 4.23 of that revision,
the one result whose relativization Hirahara leaves open. Hirahara and Nanashima also note that
"the algorithm for GapMINKT in [Hir18] with a worse approximation factor is sufficient, which can
be relativized" [HN, §4, Remark], which supports the same premise.

**What this refutes.** Relative to 𝒪, Conjecture I.5 is false in reading (R-loc), the reading of
Hirahara's P/poly barrier, and in reading (R-all), which is how Open Question 2.1 words it. So
neither has a relativizing proof. In this sense the oracle is the coNP/poly analogue of the
P/poly barrier that Hirahara draws from [Imp], Theorem 1; the barrier is of the same kind,
namely that the gap problem itself is easy relative to the oracle (here
Gap_{σ_𝒪,τ_𝒪}MINKT^𝒪 is solved by a language in P^𝒪/poly). The conjecture quantifies over every
oracle that solves the promise problem, so a single Q refutes it; no robustness condition on the
reduction is involved.

**Remark 6.1 (an AM variant).** The statement "coNP ⊆ AM^Q for every Q solving
Gap_{σ,τ}MINKT", an AM analogue of the conjecture, also fails relative to 𝒪 for σ ≥ σ_𝒪,
τ ≥ τ_𝒪: with Q as in Corollary 2, AM^{𝒪⊕Q} ⊆ AM^𝒪/poly ⊆ NP^𝒪/poly, and item 2 applies.

### 6.2 Hirahara's stated consequence

**Corollary 3 (restated).** Let H be a statement about complexity classes that holds relative to
𝒪. Then the implication "H ⇒ DistNP ⊄ AvgP", with DistNP and AvgP in the sampler conventions
of Section 2, is false relative to 𝒪, since DistNP^𝒪 ⊆ AvgP^𝒪,
and therefore has no relativizing proof.

For c < 1/8 let X_c := "coNP ⊄ i.o.-NTIME[2^{n^{1/4}/2}]/2^{n^c}". By Theorem 1, every X_c holds
relative to 𝒪, so Corollary 3 applies to every H that holds at 𝒪, in particular to every H
implied by a relativizing argument from some X_c, including:
- H = "NP ⊄ coNP/poly", the hypothesis of the consequence Hirahara draws from his conjecture
  ("If NP ⊄ coNP/poly, then DistNP ⊄ AvgP");
- H = "Σ₂ ⊄ NP/poly" and H = "coNP ⊄ i.o.-AM";
- H = X_c itself, which implies NP ⊄ coNP/poly. (We give no oracle separating X_c from it.)

**Remark 6.2 (what is not covered).** Corollary 3 says nothing about hypotheses not shown to hold
relative to 𝒪, for example "PH is infinite", "Σ₂ ≠ Π₂", "Σ₂ ⊄ Π₂/poly", or exponential forms
such as "coNP ⊄ NTIME[2^{n^{0.99}}]/poly". Relativizing routes from these to DistNP ⊄ AvgP are
not barred here.

**Remark 6.3 (Hirahara's exponential-hardness results).** Hirahara [Hir21] proves that
UP ⊄ DTIME[2^{O(n/log n)}] implies DistNP ⊄ AvgP, using a pseudorandom generator construction of
[BFP05] that does not relativize; he notes that the PH version of his theorem relativizes and
that whether the other items relativize is open. Theorem 1 gives no information on that question:
L_hole, and the inversion problem for F_n at input length about n, are in
DTIME^𝒪[2^{O(n^{1/4})}].

**Remark 6.4 (NP ≠ coNP is already known at 𝒪).** If NP^𝒪 = coNP^𝒪 then PH^𝒪 = NP^𝒪, so
DistΣ₂^𝒪 = DistNP^𝒪 ⊆ AvgP^𝒪. This contradicts [Imp], Theorem 3, which gives a Σ₂^𝒪 language
that is hard on average for 𝒪-circuits over a samplable distribution (the uniform choice of an
interval index in Lemma 13). So the barrier of Corollary 3 for H = "NP ≠ coNP" follows from [Imp]
by this folklore, relativizing argument. The new part of Theorem 1 and Corollary 3 is the
advice-robust form, from NP ⊄ coNP/poly upwards.

## 7. Limits and open problems

**The small-τ slice.** Corollary 2 refutes the conjecture only for τ ≥ τ_𝒪, where τ_𝒪 is the
polynomial produced by Hirahara's proof relative to 𝒪. That polynomial depends on the running
time of the heuristic, because the description of x runs the heuristic; at oracles of this type
the padding 1^{T⁴} in the queries to A suggests a dependence of degree at least 4 in t, which we
have not proved. The conjecture for a fixed small τ, such as τ(n, t) = t·poly(n) (reading
(R-small)), is not addressed.

A concrete form of the question uses the mild-gap problem of Goldberg, Hu, Lu, Lyu and Oliveira
[GHLLO] (a preprint, not peer reviewed). For an oracle W and γ(n) = n^d, Mild-Gap_γ-MINKT^W has YES
instances (x, 1^s, 1^t) with K^{t,W}(x) ≤ s and NO instances with K^{t+γ(|x|),W}(x) ≥
s + log γ(t) [GHLLO, Definition 2.7]. Is Mild-Gap_γ-MINKT^𝒪, with deterministic K^t and no further
oracle, in Promise-BPP^𝒪 (written prBPP^𝒪 below) for some d? If so, Adleman's argument and item 2 refute, relative to 𝒪,
NP-hardness of that problem under coNP/poly-Turing reductions, by the steps of Corollary 2.
[GHLLO] also treat deterministic K^t with a SAT oracle: Mild-Gap-MINKT^{SAT} ∈ BPP implies
NP ⊆ BPP [GHLLO, Lemma 4.4, stated without an oracle]. For the probabilistic analogue with a PH
oracle, Mild-Gap-MINpKT^{PH}, they give an oracle W at which Gap-MINpKT^{PH,W} ∈ prBPP^W but
Mild-Gap-MINpKT^{PH,W} ∉ prBPP^W [GHLLO, Theorem 1.3], and state, for every oracle W, that
Mild-Gap-MINpKT^{PH,W} ∈ prBPP^W implies NP^W ⊆ BPP^W [GHLLO, Lemma 6.4]. At 𝒪, NP^𝒪 ⊄ BPP^𝒪 by item 2 (NP ⊆ BPP would give
coNP ⊆ P/poly). So, if their Lemma 6.4 holds as stated, that probabilistic PH-oracle variant is
not in prBPP^𝒪. This does not settle the deterministic variant asked about above.

**Ren–Santhanam Open Problem 1.20 is not answered.** Ren and Santhanam [RS] ask: "Is there a
relativized world where GapMINKT ∉ coNP/poly, and GapMINKT is not NP-complete under robust
coNP/poly-Turing reductions?" Their GapMINKT has YES instances K^{t,Π}(x) ≤ s and NO instances
K^{ct,Π}(x) > s + c log t for a fixed constant c [RS, §6], and they remark that this gap is small
compared to the variants of [Hir18], so their problem is harder to solve. Its NO set contains
Hirahara's whenever τ ≥ ct and σ ≥ s + c log t, so an algorithm for Hirahara's problem need not
solve theirs. At 𝒪, Hirahara's gap problem is easy, but their problem is not known to be easy,
and it is not known to be outside coNP/poly either. So this paper neither answers Open Problem
1.20 nor rules out worlds of this kind, 𝒪 included, as answers to it. Two obstacles are visible.
- Their indistinguishability lemma [RS, Lemma 6.2] charges about (c/3) log t per changed oracle
  point against a gap of c log t, so it absorbs only a constant number of simultaneous changes,
  while Lemma 4.1 needs Δ_n ≫ (advice length) simultaneous holes.
- At 𝒪, holes and image points of R_{n,0} have the same description length (their index), so
  K^t does not see hole status, and L_hole cannot serve directly.
A possible route is a language with many independent blocks per length, each hiding one random
hole between two candidates, so that independence gives one bit per block against the advice and
each block is a one-change world for [RS, Lemma 6.2]. The missing step is a GapMINKT instance
family that is uninformative about every block at once.

**A smaller gap via pseudorandom generators (open idea).** Hirahara [Hir20, Theorem 1.4] shows,
for every oracle W, that DistNP^W ⊆ AvgP implies Gap(K^W vs K) ∈ P. Here, for a polynomial τ,
Gap_τ(K^W vs K) has YES instances (x, 1^s, 1^t) with K^{t,W}(x) ≤ s and NO instances with
K^{τ(|x|,t)}(x) > s + log τ(|x|,t) [Hir20, Definition 1.3], and Gap(K^W vs K) ∈ P means
Gap_τ(K^W vs K) ∈ P for some polynomial τ. With W = ∅ this gives easiness in Heuristica for a
gap problem with a logarithmic additive gap. Its proof removes randomness with the pseudorandom generator of [BFP05],
constructed under DistNP ⊆ AvgP by a non-relativizing (PCP-based) proof [Hir21], [HN]. If that step
could be replaced relative to 𝒪 by a pseudorandom generator built from an exponential circuit
lower bound for E^𝒪 by a relativizing construction [IW], the argument of Corollary 2 might extend
to the log-gap form of the conjecture. We have not established such a lower bound at 𝒪 and state
this only as an idea.

**Other open questions.**
- *Average-case easiness of PH.* An oracle in the style of Hirahara and Nanashima [HN], with
  DistPH ⊆ AvgP, together with a coNP language with many hidden members per length, as the
  holes are here, and a version of Lemma 4.1, would bar "NP ⊄ coNP/poly ⇒ DistPH ⊄ AvgP" as well.
  By [HN, Appendix A, Theorem 17] such a world has coNP ⊆ DTIME[2^{O(n/log n)}], which the
  parameters of Lemma 4.1 respect. The crux is a switching lemma for their large-alphabet
  restrictions that keeps such members hidden.
- *The permutation oracle.* Whether NP ⊄ coNP/poly holds relative to the oracle of [Imp],
  Theorem 1. Lemma 4.1 uses an exact count of unmatched points (Δ among 2Δ candidates), which a
  bijection does not have.
- *The advice threshold.* Lemma 4.1 defeats advice of about 2Δ_n bits, against the upper bound of
  Δ_n(n+1) bits of Proposition 5.2(a). Blocks of size larger than Δ may narrow this gap; we have
  not checked the details.

## 8. Prior work

- **Impagliazzo [Imp].** Oracles relative to which DistNP ⊆ AvgP while UP ∩ coUP ⊄
  SIZE(2^{n^α}) (Theorem 1) and while Σ₂ ⊄ HeurSIZE(2^{n^α}) (Theorem 3). The present oracle is
  that of Theorem 3. The lower bounds there are against deterministic circuits; the paper has no
  statement about coNP versus NP/poly. Its appendix Theorem 14, a bound on inverting a random
  permutation with advice, is proved by counting and Markov's inequality with the subset trick of
  Goldreich, Krawczyk and Luby. Lemma 4.1 is an encoding argument in the line of
  Gennaro–Trevisan [GT] and De–Trevisan–Tulsiani [DTT], applied to nondeterministic
  certificates.
- **Hirahara [Hir18], and later work.** The conjecture, the P/poly barrier from [Imp] Theorem 1,
  and the remark that no coNP/poly barrier is known. His survey [HirS] lists the relativization
  barriers for Heuristica as [Wat], [Imp] and [HN], with no coNP/poly barrier. Hirahara [Hir21]
  bases DistNP ⊄ AvgP on exponential worst-case hardness of UP by a non-relativizing step.
  Hirahara and Nanashima [HN] build an oracle with DistPH ⊆ AvgP and UP ∩ coUP hard for time
  2^{n/ω(log n)}. Their oracle uses a random function f_n : {0,1}^n → Σ_n over a large alphabet
  with a verifier for f_n(x) = y, and their hard language, bits of f_n(x), is in UP ∩ coUP, hence
  in coNP/poly; they make no coNP/poly claim. Hirahara's FOCS 2022 paper [Hir22] gives, in an
  appendix, a Ko-type barrier for a related problem under randomized reductions, with an oracle
  whose second part is sparse; a sparse oracle part is absorbed by polynomial advice, so that
  technique does not give NP ⊄ coNP/poly.
- **Ren and Santhanam [RS].** Relativized worlds in which reductions that are both robust and
  relativizing cannot show "GapMINKT ∈ coNP or GapMINKT is NP-hard under coNP-Turing
  reductions" (their Theorem 1.19), with no advice; they leave the coNP/poly case open (Question
  1.4, Open Problem 1.20). Their hard language is tally (Section 1.3).
- **Goldberg, Hu, Lu, Lyu and Oliveira [GHLLO]** (preprint, not peer reviewed). A relativization barrier
  separating the standard and the mild gap versions of probabilistic time-bounded Kolmogorov
  complexity problems with a PH oracle (Section 7). It concerns BPP-easiness, not coNP/poly
  reductions.
- **Ko [Ko] [verify].** Known to us only through the accounts in [Hir18] and [RS]: a relativized
  world in which MINKT is not NP-hard under P-Turing reductions, and one with NP ≠ coNP in which
  MINKT is NP-complete under coNP-Turing reductions. Neither is known to have DistNP ⊆ AvgP.
- **Watson [Wat].** Oracles relative to which various kinds of worst-case to average-case
  reductions for NP (with the worst-case problem in UP) and for classes above NP do not exist.
  The work is independent of [Imp]; [Imp] subsumes its NP case, but not its results for classes
  above NP. There is no coNP/poly statement.
- **Kurtz, Mahaney and Royer [KMR] [verify].** Relative to a random oracle R, NP^R ⊄ coNP^R even
  when coNP^R is given subexponential advice (by an "average dependence" argument; Bennett and
  Gill [BG] had NP^R ≠ coNP^R). This is the closest advice-robust separation of NP from coNP that
  we know of. A random oracle yields one-way functions, so DistNP ⊄ AvgP there, and it does not
  bear on Hirahara's conjecture.

We searched for a statement of Theorem 1 (DistNP ⊆ AvgP together with coNP ⊄ NP/poly relative
to an oracle), Corollary 2 or Corollary 3, in the papers above and in recent work on relativized
Heuristica, and found none. This is absence of evidence only. In particular [Ko] and [KMR] were
read only through secondary accounts and bibliographic data.

## 9. Review status and limitations

The status at the top applies. Two independent automated reviews re-derived Lemma 4.1, Theorem
1, Corollaries 2 and 3 and the sharpness statements, re-read the quoted passages at source, and
found no failing step. Further automated reviews of earlier drafts of this text, by reviewers
built differently from each other, found no failing step and corrected definitions (the class
AvgP, the sampler conventions, the validity of A-queries), descriptions of prior work, the step
of Corollary 2 that establishes Hirahara's hypothesis, and the sharpness statement for advice;
these corrections are incorporated. The
present text has not itself been reviewed.

**Limitations.**
- *Conditional on Hirahara.* Corollary 2 rests on Hirahara's statement that Theorem I.1 and
  Corollary I.2 relativize; we have not re-verified his proof line by line. Corollary 3 does not
  depend on it.
- *Item 1.* DistNP^𝒪 ⊆ AvgP^𝒪 is [Imp], Theorem 3, for samplers that output strings of a fixed
  length. The self-contained proof of the form we use (Lemma 3.3) has only automated checks.
- *Choice of restrictions.* The oracle is defined with the holes unset at every level, following
  [Imp, §2 (multi-family form) and Lemma 13]; Proposition 3.2 shows that item 2 depends on this.
  The encoding of R_{n,0}, the encoding of 𝒪 as a language and the rounding are our choices.
- *Scope.* Barriers only. Nothing here bears on whether Gap-MINKT is NP-hard, whether DistNP ⊆
  AvgP, or whether Heuristica exists in the real world.

**What to attack first.** (1) Step 4 of Lemma 4.1 and the conditioning (C1)–(C3). (2) Lemma 3.3,
in particular the conditional distribution in its Step 2. (3) Step 1 of Corollary 2 (the passage
from D_u to the sampler convention). (4) The relativization of the route through [Hir18] used in
Corollary 2. (5) Novelty, in particular [Ko] and [KMR], which were not read in full.

## References

- [Adl] L. Adleman. Two theorems on random polynomial time. FOCS 1978, pp. 75–83.
- [BFP05] H. Buhrman, L. Fortnow, A. Pavan. Some results on derandomization. Theory of Computing
  Systems 38(2), pp. 211–227, 2005.
- [BG] C. H. Bennett, J. Gill. Relative to a random oracle A, P^A ≠ NP^A ≠ co-NP^A with
  probability 1. SIAM Journal on Computing 10(1), pp. 96–113, 1981.
- [DTT] A. De, L. Trevisan, M. Tulsiani. Time space tradeoffs for attacks against one-way
  functions and PRGs. CRYPTO 2010, LNCS 6223, pp. 649–665.
- [GHLLO] H. Goldberg, J. Hu, Z. Lu, J. Lyu, I. C. Oliveira. The gap between average-case and
  worst-case complexity. arXiv:2610.19162 (13 October 2026). Preprint, not peer reviewed. Definition 2.7,
  Theorem 1.3, Lemma 4.4, Lemma 6.4.
- [GT] R. Gennaro, L. Trevisan. Lower bounds on the efficiency of generic cryptographic
  constructions. FOCS 2000, pp. 305–313.
- [Hir18] S. Hirahara. Non-black-box worst-case to average-case reductions within NP. 59th IEEE
  Symposium on Foundations of Computer Science (FOCS 2018), pp. 247–258. DOI
  10.1109/FOCS.2018.00032. AvgP on p. 248; Theorem I.1 and Corollary I.2 on p. 249; §I.G and
  Conjecture I.5 on p. 250.
- [Hir18e] S. Hirahara. Non-black-box worst-case to average-case reductions within NP. ECCC
  TR18-138. Revision 0 (10 August 2018): Theorem 1, Corollary 2, Conjecture 5 (p. 7). Revision 1
  (28 February 2019): Theorem 4.21, Corollaries 4.22–4.23, §2.2 (p. 8), Open Question 2.1 (p. 9).
- [Hir20] S. Hirahara. Non-disjoint promise problems from meta-computational view of
  pseudorandom generator constructions. Theory of Computing 19(4), pp. 1–61, 2023; conference
  version CCC 2020. Theorem 1.4.
- [Hir21] S. Hirahara. Average-case hardness of NP from exponential worst-case hardness
  assumptions. STOC 2021, pp. 292–302. DOI 10.1145/3406325.3451065. ECCC TR21-058.
- [Hir22] S. Hirahara. NP-hardness of learning programs and partial MCSP. FOCS 2022, pp. 968–979.
  DOI 10.1109/FOCS54457.2022.00095. ECCC TR22-119. Appendix B.
- [HirS] S. Hirahara. Meta-computational average-case complexity: a new paradigm toward
  excluding Heuristica. Bulletin of the EATCS 136, February 2022.
- [HN] S. Hirahara, M. Nanashima. On worst-case learning in relativized Heuristica. FOCS 2021,
  pp. 751–758. DOI 10.1109/FOCS52979.2021.00078. ECCC TR21-161.
- [Imp] R. Impagliazzo. Relativized separations of worst-case and average-case complexities for
  NP. 26th IEEE Conference on Computational Complexity (CCC 2011), pp. 104–114. DOI
  10.1109/CCC.2011.34. §1.2 (definitions), §2 (Lemmas 4–5), §4 (Lemmas 10–12), §5 (Theorem 3,
  Lemma 13), appendix Theorem 14.
- [IW] R. Impagliazzo, A. Wigderson. P = BPP if E requires exponential circuits: derandomizing
  the XOR lemma. STOC 1997, pp. 220–229.
- [KMR] S. A. Kurtz, S. R. Mahaney, J. S. Royer. Average dependence and random oracles. Proc.
  7th Structure in Complexity Theory Conference, 1992, pp. 306–317. DOI
  10.1109/SCT.1992.215405. Preliminary version: Syracuse University CIS technical report 91-03.
  [verify] (content known from the abstract only)
- [Ko] K.-I. Ko. On the complexity of learning minimum time-bounded Turing machines. SIAM
  Journal on Computing 20(5), pp. 962–986, 1991. DOI 10.1137/0220059. [verify] (content not
  read; known through [Hir18] and [RS])
- [RS] H. Ren, R. Santhanam. A relativization perspective on meta-complexity. STACS 2022, LIPIcs
  219, 54:1–54:13. DOI 10.4230/LIPIcs.STACS.2022.54. Read: ECCC TR21-089 (25 June 2021), whose
  numbering we use: Question 1.4, Theorem 1.19, Open Problem 1.20, §6.
- [Wat] T. Watson. Relativized worlds without worst-case to average-case reductions for NP. ACM
  Transactions on Computation Theory 4(3), 2012. DOI 10.1145/2355580.2355583. Conference version
  APPROX-RANDOM 2010, pp. 752–765. ECCC TR10-042 (revision 3, 10 June 2012), §1.3.
