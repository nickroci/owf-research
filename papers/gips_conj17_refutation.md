# Hypercube colourings with few colours near every heavy point: Conjecture 17 of Goldwasser, Impagliazzo, Pitassi and Santhanam is false

[author]

Draft of 12 December 2026.

> **Update, 15 December 2026.** A [companion draft](gips_conj16_refutation.md)
> proposes a counterexample to Conjecture 16 for single-bit sensitivity.
> The open-problem statements below reflect the date of this earlier draft.

**Status.** Not peer reviewed. Checked by automated review only. Not machine-checked. A read by an
outside expert is needed before any result here is claimed. The status of each result differs and is
stated next to it and in Section 11:
- the refutation of Conjecture 17 as stated (Theorem 5.1, Corollary 5.2) passed two independent
  automated reviews;
- the refutation of the colourful S(C) variant (Theorem 6.2, Corollary 6.3) passed two independent
  automated reviews;
- Lemma 7.2 (a linear block-sensitivity bound gives a linear pseudo-deterministic lower bound for FIND1)
  is a known observation, not a result of this paper; the written proof we include for completeness has
  had one independent automated check.

Citations marked [verify] were not confirmed at source.

## Abstract

Goldwasser, Impagliazzo, Pitassi and Santhanam (CCC 2021) proved Ω(√n) lower bounds on the
pseudo-deterministic query complexity of FIND1, the promise problem of finding a 1 in an n-bit string with
at least n/2 ones. They related the question of a linear bound to an extremal problem on proper colourings
of the Boolean cube: maps c : {0,1}^m − {0^m} → [m] with β_{c(β)} = 1. They proved that every proper
colouring has a point with a constant fraction of ones and block sensitivity Ω(√m) (their Theorem 14). They
also stated two strengthenings: a point with linear sensitivity (Conjecture 16), and a point that is
Ω(n)-colourful, meaning that it and its neighbours carry Ω(n) distinct colours (Conjecture 17).

We show that Conjecture 17, as stated, is false for every constant fraction α > 0 of ones. For every
integer q ≥ 2 and every m ≥ 16(q + 1) we construct a proper colouring of {0,1}^m − {0^m} in which every point
with at least m/q ones is at most 2√((q+1)m) + q colourful. The construction composes blocks of size about
√(qm). Inside each block it uses a choice rule on one layer of the cube: the first minimum of a lattice
walk, as in the cycle lemma of Dvoretzky and Motzkin. Write L(s, k) for the least, over choice functions
on the k-subsets of an s-set, of the most distinct values that the choice takes on the k-sets containing a
fixed (k−1)-set. We prove L(2k, k) = 3 for every k ≥ 2, and L(qa, a) = q + 1 for q, a ≥ 2. Natural rules,
such as choosing the smallest element, give k + 1.

The same method refutes the colourful form of the variant that GIPS's proof actually uses. There the
points are the constraint vectors of a CSP and the neighbours are the flips of one variable. We show that
colourfulness O_{k,γ}(√m) is achievable there for every CSP of arity ≤ k in which every assignment
falsifies a γ fraction of the constraints, with no expansion assumption. Finally, for completeness, we write out a
proof of the known observation (GIPS §1.2; Dahiya's thesis) that a linear block-sensitivity form of their
Theorem 14 implies a linear pseudo-deterministic lower bound for FIND1, with the promise handled. So
Conjecture 16 would imply such a bound. All of our
constructions have large sensitivity. Conjecture 16, its block-sensitivity form and the linear bound for
FIND1 remain open, and nothing here bears on them in either direction.

## 1. Introduction

### 1.1 Pseudo-determinism and FIND1

A pseudo-deterministic algorithm is a randomized algorithm that, on each input, outputs one canonical
solution with high probability. The notion was introduced by Gat and Goldwasser [GG11] and studied by
Goldreich, Goldwasser and Ron [GGR13]. In the query model, GIPS [GIPS, §2, p. 36:6] define it as
follows: "A bounded-error pseudo-deterministic decision tree for S is a distribution over decision trees
with the following property: For every input x, there is a canonical value o ∈ O such that with
probability at least 2/3, T(x) = o." They write psP^dt(S) for the least depth of such a tree.

FIND1 is their Definition 2 [GIPS, p. 36:7]: "Let X = {x ∈ {0,1}^n ; |x| ≥ n/2} … (x, i) ∈ FIND1 if and
only if x ∈ X and x_i = 1." Its randomized query complexity is constant, and its deterministic query
complexity is linear. GIPS show that FIND1 is complete in a query sense: by their Theorem 3 [GIPS,
p. 36:7], a gap between randomized and pseudo-deterministic query complexity for any search problem with
cheap verification gives a gap for FIND1. Applied to the search problems S_C of unsatisfiable expanding
CSPs, this gives their Theorem 4: psP^dt(FIND1) = Ω(√n) [GIPS, p. 36:8]. This bound is tight for
pseudo-deterministic quantum query complexity [GIPS, p. 36:11]. Whether the classical bound can be raised
to Ω(n) is open: "We conjecture that the bound for both FIND1 and S_C can be improved to Ω(n) for
pseudo-determnistic query complexity. Such an improvement would have to bypass sensitivity (and
approximate degree) since both incur a quadratic loss." [GIPS, §7, p. 36:19; spelling as in the source].
Later work restates the gap between Ω(√n) and O(n) as open ([CDM23] and [BDE26] [verify]).

### 1.2 The colouring problem and Conjectures 16 and 17

GIPS connect the linear question to an extremal problem on the hypercube [GIPS, §1.2, p. 36:4]:

> "Our quest for an improved linear lower bound for FIND1 raises an interesting combinatorial question:
> given any coloring of the hypercube (omitting the all zeroes vertex) with n colors such that each vertex
> is colored with the index of one of its 1s, must there be vertex with a constant fraction of 1s so that
> a constant fraction of its neighbours are colored differently from it? If the answer to this question is
> yes, we would be able to show that FIND1 requires linear pseudo-deterministic query complexity."

In §5.1 they prove the block-sensitivity version with a √m bound (Theorem 14). They then state two
strengthenings, quoted in full in Section 2: Conjecture 16 (linear sensitivity) and Conjecture 17 (linear
colourfulness). Conjecture 17 is introduced as a statement "that strengthens the theorem in a different
way". It implies Conjecture 16: each colour other than c(β) seen in the closed neighbourhood of β needs its
own neighbour with a colour different from c(β), so sensitivity ≥ colourfulness − 1.

The route that GIPS describe goes through sensitivity. Their proof of Theorem 14 starts from a solver of
S_C for an expanding k-XOR formula C. It has sensitivity Ω(√n) by Nisan's argument and Huang's theorem
[GIPS, proof of Theorem 7, p. 36:10]. The proof turns it into block sensitivity for the colouring. So a
lower bound on colourfulness is not itself a step in their argument. Conjecture 17 is the strongest of the
proposed statements, and
a proof of it would have given Conjecture 16, and with it (Section 7) the linear
bound for FIND1.

### 1.3 Results

1. **Conjecture 17 is false, at every α > 0 and every large m** (Theorem 5.1, Corollary 5.2). For q ≥ 2 and
   m ≥ 16(q + 1) there is a proper colouring in which every β with |β| ≥ m/q is at most 2√((q+1)m) + q
   colourful. This refutes the conjecture under the standard reading ("for all large m") and under the
   weaker reading "for infinitely many m". It holds for every reading of GIPS's symbol n with √m = o(n),
   including n = Θ(m) (Section 2.3).
2. **One-layer choice functions** (Section 3). L(2k, k) = 3 for every k ≥ 2, and L(qa, a) = q + 1 for
   q, a ≥ 2. More generally L(s, k) ≤ s/gcd(s, k) + 1, and (unreviewed) L(s, k) ≤ ⌈s/k⌉ + 1. A matching
   averaging lower bound gives the exact values.
3. **The colourful S(C) variant** (Section 6). On constraint vectors, with the neighbours given by single
   variable flips, colourfulness O_{k,γ}(√m) is achievable for every CSP of arity ≤ k with falsified
   fraction ≥ γ > 0. GIPS state no S(C) conjecture; this variant is our colourful analogue of the setting of
   their proof.
4. **The FIND1 consequence, written out** (Section 7). A linear block-sensitivity form of Theorem 14
   implies psP^dt(FIND1) = Ω(n); hence so does Conjecture 16. This is a known observation: GIPS state it
   for the sensitivity question in §1.2, and Dahiya's thesis calls it "a straightforward observation"
   [Dah24, §7.7, p. 185]. We include a proof for completeness, because the promise fraction and
   the input lengths need a little care. We claim nothing new here.

### 1.4 What this does and does not settle

This closes one proposed route to a linear bound: linear colourfulness, both on the whole cube and on
constraint vectors. It does not settle the pseudo-deterministic query complexity of FIND1. Our colourings
have sensitivity linear in m (Remark 5.3), so they say nothing about Conjecture 16. They also say nothing
about the linear block-sensitivity form (Section 7) or about the sensitivity variant on constraint vectors.
These are listed in Section 10. Whether the least achievable heavy colourfulness is bounded, Θ(√m) or in
between is also open. Exhaustive search finds 4 at α = 1/2 for every m from 6 to 13 (Section 8).

## 2. Definitions

### 2.1 GIPS's definitions, verbatim

We quote from the LIPIcs version [GIPS], §5.1 "A Related Combinatorial Problem". The copy hosted at
ias.edu is the same file (identical SHA-256). Symbols are transcribed in plain text.

- **Definition 13** (p. 36:11). "A proper coloring of the m-dimensional Boolean cube is any function
  c : {0,1}^m − {0^m} → [m] such that for all β ∈ {0,1}^m − {0^m}, β_{c(β)} = 1."
- **Theorem 14** (p. 36:11). "Let c be any proper coloring of the Boolean cube. Then there must exist
  β ∈ {0,1}^m such that: (i) β contains at least a constant fraction of 1's, and (ii) β has block
  sensitivity d = Ω(√m). That is, there are d disjoint blocks of inputs, B_1, …, B_d such that for all
  i ∈ [d], c(β) ≠ c(β^{B_i})." It is followed by: "We remark that the above theorem implies a lower bound
  of Ω(√n) on the pseudo-deterministic query complexity of FIND1."
- **Definition 15** (p. 36:11). "The constraint vector, β(α) ∈ {0,1}^m associated with α is defined as
  follows. For each j ∈ [m], β(α)_m = 1 if and only if C_j(α) = 0. That is, the constraint vector
  associated with α has a 1 in coordinate j exactly when the j th constraint of C is falsified by α. Let
  S(C) denote the image of this map". (The subscript m in the second sentence is a typo for j in the
  source.)
- **Conjecture 16** (p. 36:12). "Let c be any proper coloring of the Boolean cube. Then there exists an
  assignment β ∈ {0,1}^m such that β has at least a constant fraction of 1's and such that β has Ω(n)
  sensitivity."
- **Colourful** (p. 36:12). "We also state another conjecture that strengthens the theorem in a different
  way. A vector β ∈ {0,1}^m is b-colorful with respect to a proper coloring c if the set of colors
  associated with β plus all of the neighbors of β is at least b."
- **Conjecture 17** (p. 36:12). "Let c be any proper coloring of the m-dimensional Boolean hypercube. then
  there exists β ∈ {0,1}^m such that β has a constant fraction of 1's, and β is Ω(n)-colorful."

Sensitivity and block sensitivity are as in [GIPS, §2, p. 36:6]: a block B is sensitive at x if
f(x ⊕ 1_B) ≠ f(x), and a bit i is sensitive if the block {i} is.

### 2.2 Notation

|β| is the number of ones of β. β^B is β with the coordinates in B flipped, and β^i = β^{{i}}. For a
proper colouring c and β ≠ 0^m, let N[β] be β together with its m Hamming neighbours, and

  col(c, β) := |{c(γ) : γ ∈ N[β], γ ≠ 0^m}|,
  sens(c, β) := |{i : β^i ≠ 0^m, c(β^i) ≠ c(β)}|.

So β is b-colourful exactly when col(c, β) ≥ b. Then sens(c, β) ≥ col(c, β) − 1. We call β *heavy* when
|β| is at least the threshold under discussion.

### 2.3 The formal reading of Conjecture 17

We read Conjecture 17 as:

  (C17) ∃α, δ > 0 ∃M ∀m ≥ M ∀ proper colourings c of {0,1}^m − {0^m} ∃β: |β| ≥ αm and col(c, β) ≥ δm.

Its negation is: ∀α, δ > 0 ∀M ∃m ≥ M ∃c ∀β with |β| ≥ αm: col(c, β) < δm. We prove more: for every α
and δ the colouring exists at **every** m ≥ M(α, δ).

Points of the reading:
- *The neighbourhood.* "Neighbors" means Hamming distance 1, as in §1.2 ("a constant fraction of its
  neighbours"). The colour set is taken over the closed neighbourhood ("the set of colors associated with
  β plus all of the neighbors"). The other conceivable reading counts the neighbours with a different
  colour. That is sensitivity, and it would make Conjecture 17 the same as Conjecture 16, against "in a
  different way".
- *The symbol n.* Conjecture 17 asks for "Ω(n)-colorful" β but colours the m-cube, and n is not defined
  there. In the surrounding text m = O(n): the proof of Theorem 14 fixes "an expanding k-XOR formula C with
  m = O(n) constraints and n variables" [GIPS, p. 36:11]. Our bound is O(√(qm)), so the refutation holds
  for every reading with √m = o(n). This includes n = Θ(m) and m = O(n). The only reading it misses is
  n = O(√m), and nothing in the source suggests it.
- *"A constant fraction of 1's."* We read it as |β| ≥ αm. A two-sided reading αm ≤ |β| ≤ (1 − α)m asks for β
  in a subset of our heavy set, so it is refuted too. For α > 1 there is no heavy β, so (C17) is false
  trivially; we take α ∈ (0, 1].
- *"For infinitely many m."* A weaker reading, ∃α, δ such that for infinitely many m every c has such a β,
  is also refuted, since our colourings exist at every large m.

## 3. One-layer choice functions

Index the coordinates of an s-set by [s] := {0, …, s − 1}. For 1 ≤ k < s, a *choice function* on the
k-subsets of [s] is a map λ with λ(D) ∈ D for every k-set D. For a (k−1)-set Y, its *star* is
{Y + j : j ∉ Y}, and its *up-variety* is

  var_λ(Y) := |{λ(Y + j) : j ∉ Y}|.

Let L(s, k) := min over λ of max over Y of var_λ(Y).

For each Y split the values into B(Y) := {j ∉ Y : λ(Y + j) = j} (self-choices) and A(Y), the other values.
A(Y) ⊆ Y, so the two sets are disjoint and var_λ(Y) = |A(Y)| + |B(Y)|.

**Proposition 3.1** (averaging lower bound). L(s, k) ≥ min(s − k + 1, ⌈(s − k + 1)/k⌉ + 1). In particular
L(2k, k) ≥ 3 for k ≥ 2.

*Proof.* Each k-set D lies in B(Y) for exactly one Y, namely Y = D − λ(D). So Σ_Y |B(Y)| = C(s, k). There
are C(s, k − 1) sets Y, so some Y has |B(Y)| ≥ ⌈C(s,k)/C(s,k−1)⌉ = ⌈(s − k + 1)/k⌉. If A(Y) ≠ ∅ for this Y,
then var_λ(Y) ≥ |B(Y)| + 1. Otherwise every member of the star chooses its new element, and the s − k + 1
values are distinct. ∎

**Rule W.** Let g := gcd(s, k), u := (s − k)/g and v := k/g. For a k-set D let h_D be the walk on {0, …, s}
with h_D(0) = 0 and h_D(i + 1) = h_D(i) + u if i ∈ D, h_D(i + 1) = h_D(i) − v if i ∉ D. Then
h_D(s) = ku − (s − k)v = 0. Set

  λ_W(D) := the first index i ∈ {0, …, s} at which h_D attains its minimum.

At s = 2k the steps are ±1, and λ_W(D) is the start of the first rotation of D that is a Dyck path: the
point given by the cycle lemma [DM47; Ran60] [verify].

*λ_W(D) ∈ D.* The first argmin i is not s, because h_D(s) = h_D(0) and 0 comes first. So i < s and
h_D(i + 1) ≥ h_D(i). Steps are nonzero, so step i is an up-step, and i ∈ D.

**Theorem 3.2** (Theorem W). Rule W has up-variety at most u + v + 1 = s/gcd(s, k) + 1 at every (k−1)-set.
So L(s, k) ≤ s/gcd(s, k) + 1, and L(2k, k) ≤ 3.

*Proof.*
1. Fix a (k−1)-set Y and let g_Y be its walk, with the same steps. Then g_Y(s) = (k − 1)u − (s − k + 1)v =
   −c, where c := u + v. For j ∉ Y the step at j changes from −v to +u. So the walk of Y + j equals g_Y on
   {0, …, j} and g_Y + c on {j + 1, …, s}.
2. Let μ := min g_Y and let p* be its first argmin. Let P(j) := min{g_Y(i) : 0 ≤ i ≤ j}.
3. *Case j ≥ p*.* The prefix part {0, …, j} contains p*, so it reaches μ first at p*. The suffix part is
   ≥ μ + c > μ. So λ_W(Y + j) = p*.
4. *Case j < p*.* The prefix values are > μ, so P(j) > μ. The suffix part has minimum μ + c, first attained
   at p*. If P(j) > μ + c, then λ_W(Y + j) = p*. Otherwise the minimum of the walk of Y + j is P(j),
   attained first in the prefix (a tie with μ + c goes to the earlier index). Then λ_W(Y + j) is the first
   index i with g_Y(i) = P(j), and P(j) ∈ (μ, μ + c].
5. *Counting.* For a level ℓ, the first index at which the prefix minimum of g_Y reaches ℓ depends only on
   ℓ. The levels are integers, so (μ, μ + c] holds at most c of them. With p* this gives at most c + 1
   values. ∎

The self-choices are visible in the proof: λ_W(Y + j) = j exactly when j is a new record low of g_Y.

**Corollary 3.3.** L(2k, k) = 3 for every k ≥ 2. For all q ≥ 2 and a ≥ 2, L(qa, a) = q + 1.

*Proof.* The first claim is Proposition 3.1 and Theorem 3.2. For the second, Theorem 3.2 with
gcd(qa, a) = a gives ≤ q + 1. Proposition 3.1 at s = qa, k = a gives ⌈((q − 1)a + 1)/a⌉ + 1 = q + 1 as its
second term, since a ≥ 2. Its first term is (q − 1)a + 1 ≥ q + 1 when a ≥ 2. ∎

(For a = 1, L(q, 1) = q, since every singleton chooses its element.)

**Proposition 3.4.** L(s, 2) = ⌊s/2⌋ + 1 for s ≥ 3.

*Proof.* The lower bound is Proposition 3.1. For the upper bound, a choice function on pairs is a
tournament on [s]; let λ({y, j}) be the winner. The values in the star of {y} are the vertices that beat
y, plus y itself if y wins at least once. A near-regular tournament has every vertex beaten at most
⌈(s − 1)/2⌉ = ⌊s/2⌋ times. ∎

**Proposition 3.5** (Rule W(a, b); **unreviewed**). For 1 ≤ k < s, L(s, k) ≤ ⌈s/k⌉ + 1. Hence
L(s, k) = s/k + 1 when k divides s and 2 ≤ k ≤ s/2, and L(s, k) ∈ {⌈s/k⌉, ⌈s/k⌉ + 1} when k does not divide s.

*Proof.* Use steps +a on D and −b off D for positive integers a, b with ka ≥ (s − k)b, and choose the first
argmin. Then h_D(s) = ka − (s − k)b ≥ 0 = h_D(0), so the first argmin is not s, and λ(D) ∈ D as before.
Adding j to Y shifts the walk on {j + 1, …, s} by c := a + b. The proof of Theorem 3.2 uses only this shift,
never the value g_Y(s), so the up-variety is ≤ a + b + 1. Take b = 1 and a = ⌈(s − k)/k⌉; then
a + b + 1 = ⌈s/k⌉ + 1. For the exact values: if k | s and 2 ≤ k ≤ s/2, Proposition 3.1 gives s/k + 1 (its
first term s − k + 1 is then at least s/k + 1). If k ∤ s, its second term is ⌈(s + 1)/k⌉ ≥ ⌈s/k⌉, and its
first term is s − k + 1 ≥ ⌈s/k⌉. ∎

This was proposed by the second reviewer of Section 5 as a sketch, and checked by brute force for all
1 ≤ k < s ≤ 20 (Section 8). It is not needed for the main theorem.

*Remark (natural rules).* Rules that choose a fixed-rank element give up-variety k + 1 at every s: take Y
whose gaps put all s − k + 1 outside points in the slot of that rank; then every member of the star
chooses its new element. Exhaustive computation found k + 1 at s = 2k ≤ 16 also for three bracket-matching
rules in the style of Greene and Kleitman (Section 8). So Rule W is not the obvious choice. It was found by
testing cycle-lemma rules.

## 4. Block composition

Fix s, θ with 1 ≤ θ < s, and a choice function λ on the θ-subsets of [s] with up-variety ≤ L at every
(θ−1)-set. Let m = Bs + r with B ≥ 1 and r ≥ 0. The *main blocks* are M_b := {bs, …, (b+1)s − 1} for
0 ≤ b < B. The *padding block* is P := {Bs, …, m − 1}, with r coordinates. Write x_b for the restriction of
x to M_b, read as a subset of [s], and x_P for the restriction to P. A main block is *good* in x if
|x_b| ≥ θ. Define c(x) for x ≠ 0^m by:
1. if some main block is good, let b be the first one: c(x) := bs + λ(x_b) if |x_b| = θ, and the lowest
   coordinate of M_b where x is 1 if |x_b| > θ;
2. otherwise, if x_P ≠ 0, c(x) := the lowest coordinate of P where x is 1;
3. otherwise, c(x) := the lowest coordinate where x is 1.

Each case returns a coordinate where x is 1, so c is a proper colouring of {0,1}^m − {0^m}. Call x
*covered* if case 1 or case 2 applies.

**Lemma 4.1** (Lemma B, with padding). Let t be an integer with B(θ − 1) ≤ t − 2. Then every x with |x| ≥ t
satisfies

  col(c, x) ≤ max(s + 1 + (B − 1)L, r + BL).

If r ≤ s − 1, this is at most s + BL. If r = 0, it is s + 1 + (B − 1)L (Lemma B).

*Proof.*
1. **Coverage.** An uncovered y has |y_b| ≤ θ − 1 for every b and y_P = 0, so |y| ≤ B(θ − 1) ≤ t − 2. Every
   point of N[x] has weight ≥ t − 1 ≥ 1, so every point of N[x] is nonzero and covered.
2. **Case A: x has a good main block.** Let b* be the first. Consider x^i.
   - i in a later main block or in P: b* stays first and x_{b*} is unchanged, so c(x^i) = c(x).
   - i ∈ M_{b*} and |x^i_{b*}| ≥ θ: b* stays first, and c(x^i) ∈ M_{b*}. Together with c(x) ∈ M_{b*}, these
     are at most s colours.
   - i ∈ M_{b*} and |x_{b*}| = θ with x_i = 1: M_{b*} becomes bad. By coverage x^i is coloured by its first
     good main block after b*, or by P. Both have the same content as in x, whatever i is, so all such i
     give one colour.
   - i ∈ M_b with b < b*: |x_b| ≤ θ − 1. The colour changes only if |x_b| = θ − 1 and x_i = 0. Then M_b
     becomes the first good block, with exactly θ ones, and c(x^i) = bs + λ(x_b + i). These are at most L
     values for each such b, and there are at most B − 1 such b.

   Total: at most s + 1 + (B − 1)L.
3. **Case B: no main block is good.** By coverage x_P ≠ 0 and c(x) ∈ P.
   - i ∈ P: the main blocks stay bad. Removing a 1 from P cannot empty x_P, since x^i would be uncovered.
     So c(x^i) ∈ P. With c(x), these are at most r colours.
   - i ∈ M_b: either all main blocks stay bad and the colour stays c(x), or |x_b| = θ − 1, x_i = 0, and
     c(x^i) = bs + λ(x_b + i). These are at most L values for each of the B blocks.

   Total: at most r + BL.
4. Since L ≥ 1, if r ≤ s − 1 both totals are ≤ s + BL. If r = 0, P is empty and Case B cannot occur for x
   (x is covered). ∎

The bound has an in-block term s and a cross-block term about BL. With L bounded and s ≈ √m both are
O(√m). This is the whole idea. Without the blocks it fails: Rule W applied to the whole cube (at layer
m/2, lowest set bit above it) has heavy colourfulness m/2 + 2 at the values of m from 8 to 20 that we computed,
because neighbours that remove a 1 leave the layer.

## 5. Main theorem: Conjecture 17 is false

**Theorem 5.1.** Let q ≥ 2 be an integer and m ≥ 16(q + 1). Put a := ⌈√((q+1)m)/q⌉, s := qa, θ := a,
B := ⌊m/s⌋ and r := m − Bs. Let λ be Rule W on the θ-subsets of [s], and let c be the colouring of Section 4.
Then c is a proper colouring of {0,1}^m − {0^m}, and every β with |β| ≥ m/q satisfies

  col(c, β) < 2√((q+1)m) + q.

*Proof.*
1. gcd(qa, a) = a, so Theorem 3.2 gives L ≤ q + 1. Also 1 ≤ θ < s.
2. √((q+1)m) ≤ s < √((q+1)m) + q. Since m ≥ 16(q + 1), √((q+1)m) ≤ m/4 and q < m/4. So s < m/2, hence
   B ≥ 2, and r ≤ s − 1.
3. Let t := ⌈m/q⌉. Then Bθ = Bs/q ≤ m/q ≤ t, so B(θ − 1) ≤ t − B ≤ t − 2. Every β with |β| ≥ m/q has
   |β| ≥ t. Lemma 4.1 applies.
4. col(c, β) ≤ s + B(q + 1). Here s < √((q+1)m) + q, and B ≤ m/s ≤ m/√((q+1)m) = √(m/(q+1)), so
   B(q + 1) ≤ √((q+1)m). ∎

**Corollary 5.2** (Conjecture 17 is false for every α > 0). For every α ∈ (0, 1] and δ ∈ (0, 1], let
q := max(2, ⌈1/α⌉) and M(α, δ) := ⌈16(q+1)/δ²⌉ + 1. For every m ≥ M(α, δ) there is a proper colouring c_m of
{0,1}^m − {0^m} such that every β with |β| ≥ αm satisfies col(c_m, β) < δm.

*Proof.* α ≥ 1/q, so |β| ≥ αm implies |β| ≥ m/q. Also M(α, δ) ≥ 16(q + 1), so Theorem 5.1 applies. For
m ≥ 16(q+1)/δ², squaring shows 2√((q+1)m) ≤ δm/2. Since δ ≤ 1, m ≥ 16(q+1)/δ² > 2q/δ, so q < δm/2. Add the
two. (For δ > 1 the claim is trivial, since col ≤ m.) ∎

So (C17) fails for every α and δ, at every large m. By Section 2.3 this covers the "infinitely many m"
reading, the two-sided reading of "constant fraction", and every reading of n with √m = o(n). For
α = p/q in lowest terms, ⌈1/α⌉ ≤ q, and the heavy points are O(√(qm)) colourful. At α = 1/2 the bound is
2√(3m) + 2.

**Remark 5.3** (sensitivity is large). The colourings of Theorem 5.1 do not bear on Conjecture 16. Take x
whose first B − 1 main blocks each have θ − 1 ones and whose last main block and padding are full. For
large m it is heavy, and each of the (B − 1)(s − θ + 1) zeros in the first B − 1 blocks is sensitive. This
is Θ(m) at s ≈ √((q+1)m). The same holds for every "first good block" composition. Computed maximum
sensitivities at heavy points were 8 to 22 for m = 12 to 30 (Section 8).

**Remark 5.4** (consistency with Theorem 14). Every proper colouring has a heavy point of block sensitivity
Ω(√m) by GIPS's Theorem 14. Colourfulness counts distinct colours in the closed neighbourhood; block
sensitivity counts disjoint colour-changing blocks. Each additional colour in the neighbourhood gives
a distinct sensitive singleton, so colourfulness minus one is at most sensitivity, which in turn is at
most block sensitivity. An upper bound on colourfulness is therefore consistent with Theorem 14.

**Remark 5.5** (the order of the bound). One-level block compositions pay about s inside a block and about
(m/s)L across blocks, so √m looks like their natural limit. This is a heuristic, not a claim. Whether some
other colouring has heavy colourfulness o(√m), or even O(1), is open (Section 10).

## 6. The colourful S(C) variant

GIPS apply the colouring problem only to constraint vectors. Let C be a CSP on n variables with m
constraints C_1, …, C_m, each depending on at most k variables. β(α) is the constraint vector of
Definition 15. Let γ(C) := min_α |β(α)|/m, and assume γ(C) > 0, so β(α) ≠ 0^m. Write α^i for α with x_i
flipped, and B(x_i) ⊆ [m] for the set of constraints containing x_i. For k-XOR, β(α^i) = β(α)^{B(x_i)}
exactly [GIPS, p. 36:12]. For k-CNF, β(α^i) differs from β(α) on a subset of B(x_i). For a proper colouring
c of {0,1}^m − {0^m}, put

  bcol_c(α) := |{c(β(α))} ∪ {c(β(α^i)) : i ∈ [n]}|,
  bsens_c(α) := |{i : c(β(α^i)) ≠ c(β(α))}|.

The map α ↦ c(β(α)) solves S_C, since c(β(α)) is a falsified constraint. GIPS's proof of Theorem 14 bounds
the sensitivity of this solver from below by Ω(√n), then turns sensitivity into block sensitivity through a
disjointness property of the expanding formula [GIPS, pp. 36:11–12].

**The variant.** GIPS state no conjecture on S(C). Their proof suggests a sensitivity form, discussed in
Section 10. Its colourful analogue is the following statement. It is ours: it is not read off their proof,
which never uses colourfulness.

  (SC17) There are k, γ > 0, δ > 0 and a family (C_n) of CSPs of arity ≤ k, defined for all large n, with
  m(n) = O(n) constraints and γ(C_n) ≥ γ, such that for all large n every proper colouring c of
  {0,1}^{m(n)} − {0^{m(n)}} has some α with bcol_c(α) ≥ δn.

**Theorem 6.2** (Theorem SC). Let C be a CSP of arity ≤ k with |β(α)| ≥ γm for every α. Let q ≥ 2 and a ≥ 1
be integers, s := qa, and let W be any set of variables (the *wild* variables). Suppose that
- M_1, …, M_B ⊆ [m] are disjoint blocks of s constraints each;
- within each block, no two constraints share a variable outside W;
- P := [m] − ∪_b M_b satisfies B(a − 1) + |P| < γm.

Let c be the colouring of Section 4 with the coordinates relabelled so that the main blocks come in the
order M_1, …, M_B, each in a fixed order of its coordinates, followed by P; take layer θ := a and Rule W
on the a-subsets of [qa]. Then c is a proper colouring of {0,1}^m − {0^m}, and for every α ∈ {0,1}^n

  bcol_c(α) ≤ 1 + |vars(M_{b*}) − W| + (q + 1)·|{e < b* : |β_e| = a − 1}| + |W|
           ≤ 1 + ks + (B − 1)(q + 1) + |W|,

where β = β(α), β_e is its restriction to M_e, and b* is the first main block with at least a ones in β.

*Proof.*
1. *b\* exists.* Otherwise |β| ≤ B(a − 1) + |P| < γm, a contradiction. So c(β) is decided inside M_{b*},
   and every earlier main block has at most a − 1 ones.
2. *Flips of wild variables* give at most |W| colours, one each.
3. *Flips of non-wild variables that occur in a constraint of M_{b\*}.* There are at most
   |vars(M_{b*}) − W| ≤ ks of them, one colour each.
4. *Flips of a non-wild variable x_i that occurs in no constraint of M_{b\*}.*
   - The block M_{b*} is unchanged, so it is still good with the same content.
   - By the disjointness hypothesis, x_i lies in at most one constraint of each block. So the flip changes
     at most one coordinate in each earlier block.
   - An earlier block e becomes good only if |β_e| = a − 1 and the changed coordinate j becomes 1. It then
     has exactly a ones, and its colour is λ_W(β_e + j).
   - If no earlier block becomes good, b* stays first and the colour is c(β). Otherwise the colour is
     λ_W(β_e + j) for the first such e.
   - For fixed β_e these values number at most the up-variety of Rule W at β_e, which is ≤ q + 1 by
     Theorem 3.2 (for a = 1 it is ≤ q). So this step gives at most 1 + (q + 1)·|{e < b* : |β_e| = a − 1}|
     colours, counting c(β).
5. Add the counts. The second inequality uses |vars(M_{b*}) − W| ≤ ks and b* ≤ B. Properness was shown in
   Section 4. ∎

**Corollary 6.3.** Let k ≥ 1 and γ ∈ (0, 1]. Fix an integer q > 1/γ and put η := γ − 1/q > 0. For every CSP
C of arity ≤ k with |β(α)| ≥ γm for all α, and with m ≥ (4qk/η)², there is a proper colouring c of
{0,1}^m − {0^m} with

  bcol_c(α) < (η + k + 2k(q+1)/η)·√m + 2k(q+1)/η + 1   for every α ∈ {0,1}^n.

*Proof.*
1. *Wild variables.* Let D₀ := ⌈√m⌉, and let W be the variables that occur in more than D₀ constraints. The
   degrees sum to at most km, so |W| < km/D₀ ≤ k√m.
2. *Conflict graph.* Join two constraints when they share a variable outside W. Each constraint has at most
   k such variables, each in at most D₀ constraints, so the maximum degree Δ satisfies Δ + 1 ≤ kD₀.
3. *Block size.* Let a := ⌊ηm/(qkD₀)⌋. Since D₀ ≤ 2√m and √m ≥ 4qk/η, ηm/(qkD₀) ≥ η√m/(2qk) ≥ 2. So a ≥ 2
   and a ≥ ηm/(2qkD₀).
4. *Greedy blocks.* While at least s(Δ + 1) constraints remain, pick an independent set of size s in the
   conflict graph on the remaining constraints, greedily (each pick excludes at most Δ + 1 constraints),
   and remove those s constraints. The rest is P, with |P| < s(Δ + 1) ≤ qa·kD₀ ≤ ηm.
5. *Coverage.* B ≤ m/s, so B(a − 1) + |P| < (m/(qa))·a + ηm = m/q + ηm = γm. Theorem 6.2 applies.
6. *The bound.* ks = kqa ≤ ηm/D₀ ≤ η√m. (B − 1)(q + 1) < (m/(qa))(q + 1) ≤ (2kD₀/η)(q + 1)
   ≤ 2k(q + 1)(√m + 1)/η. |W| < k√m. Add these and 1. ∎

**Consequence.** For every family with fixed k, fixed γ > 0 and √m = o(n), Corollary 6.3 gives colourings
with bcol = O_{k,γ}(√m) = o(n) at every α (for the finitely many m below (4qk/η)², bcol ≤ m is bounded). So
no family satisfies (SC17), and (SC17) is false. This needs no expansion and no degree bound, so it covers
GIPS's expanding k-XOR formulas and the random formulas of their Corollary 8.

The constants are large. At k = 3, γ = 1/4 the best choice is q = 8, and the coefficient of √m is 435.125.
The result is asymptotic only.

**Remark 6.4.** Two further readings are refuted by the same tools. (i) β ∈ S(C) with single-bit
neighbours in the m-cube: this is the literal Conjecture 17 with β restricted to S(C), and Theorem 5.1
refutes it once q ≥ 1/γ. (ii) For XOR, the proof of Theorem 6.2 uses β ∈ S(C) only to obtain a good main
block. So the bound holds
at every β ∈ {0,1}^m with |β| > B(a − 1) + |P|, with the neighbours β^{B(x_i)} that are not 0^m
(observation of the first reviewer of this section; not separately reviewed). The exclusion matters: when
B(x_i) = supp β the flip gives 0^m, where c is undefined. For a non-wild x_i and a ≥ 2 this cannot happen,
since |B(x_i)| ≤ B + |P| < |β|; for a wild x_i, or a = 1, it can.

**Status of Section 6.** Theorem 6.2 and Corollary 6.3 passed two independent automated reviews. The first
checked every step and the arithmetic and ran independent code (Section 8); the second, given only the
text, re-derived every inequality and found no gap.

## 7. From block sensitivity to FIND1

GIPS assert, in §1.2 and after Theorem 14, that colouring bounds imply bounds for FIND1, without a written
proof. Dahiya's thesis states the block-sensitivity form: "It is a straightforward observation that
showing every proper colouring is d-sensitive implies a lower bound of d on the pseudo-deterministic query
complexity of PromiseFIND1." [Dah24, §7.7, p. 185]. (PromiseFIND1 is FIND1.) The statement below
is therefore known. We include a proof for completeness, because the heavy point given by a colouring
bound has only a constant fraction α₀ of ones, which may be below FIND1's promise of 1/2, and because the
lengths need padding.

For a proper colouring c and β ≠ 0^m, let bs(c, β) be the largest d such that there are pairwise
disjoint B_1, …, B_d ⊆ [m] with β^{B_i} ≠ 0^m and c(β^{B_i}) ≠ c(β). (At most one block can have
β^B = 0^m, so excluding it changes bs by at most 1.)

**Statement 7.1** (BS-lin, the linear block-sensitivity form of Theorem 14). There are α₀, δ > 0 and M such
that for all m ≥ M and every proper colouring c of {0,1}^m − {0^m}, some β with |β| ≥ α₀m has
bs(c, β) ≥ δm.

Theorem 14 is the same statement with δm replaced by Ω(√m). Conjecture 16 implies BS-lin, since singleton
blocks are blocks (s ≤ bs). Corollary 5.2 does not bear on BS-lin.

**Lemma 7.2** (Lemma BF; known [GIPS, §1.2; Dah24, §7.7]; proof included for completeness, with one
independent automated check). BS-lin implies psP^dt(FIND1) = Ω(n).

*Proof.*
1. **Setup.** Put α′ := α₀/2. Let FIND1_{α′} be FIND1 on m bits with the promise |x| ≥ α′m. Let 𝒜 be a
   bounded-error pseudo-deterministic decision tree for FIND1_{α′}, with canonical solution f(x) on each
   promise input; f(x) is a coordinate where x is 1. Extend f to all nonzero x by the lowest set bit. This
   is a proper colouring c.
2. **Blocks inside the promise.** For m ≥ M, BS-lin gives β with |β| ≥ α₀m and disjoint blocks B_1, …, B_d,
   d ≥ δm, with c(β^{B_i}) ≠ c(β). The blocks are disjoint, so fewer than 2/α₀ of them meet the support of
   β in more than α₀m/2 coordinates. Every other block has |β^{B_i}| ≥ |β| − α₀m/2 ≥ α′m. So β and β^{B_i}
   are both promise inputs, c = f at both, and f(β^{B_i}) ≠ f(β).
3. **Nisan's argument at β** (the argument behind "s(f) = O(BPP^dt(f))" [Nis91], as used in [GIPS, proof of
   Theorem 7]). Fix such a block B_i, and let Q_i be the event, over the randomness of 𝒜, that 𝒜 on input
   β queries a coordinate in B_i. A run outside Q_i follows the same path on β and on β^{B_i}, and gives
   the same output. So
   Pr[𝒜(β) = f(β) and not Q_i] = Pr[𝒜(β^{B_i}) = f(β) and the run on β^{B_i} avoids B_i]
   ≤ Pr[𝒜(β^{B_i}) ≠ f(β^{B_i})] ≤ 1/3,
   and Pr[Q_i] ≥ 2/3 − 1/3 = 1/3. The blocks are disjoint, so the expected number of queries on β is at
   least Σ_i Pr[Q_i] ≥ (δm − 2/α₀)/3. The depth is at least this. Hence psP^dt(FIND1_{α′}) = Ω(m).
4. **Back to FIND1 (promise 1/2).** FIND1_{α′} has a weaker promise than FIND1, so step 3 does not bound
   FIND1 directly. GIPS's Theorem 3 does: "Let r, q, v : N → N be reasonable functions. Let S be a search
   problem verifiable with v(n) queries such that BPP^dt(S) ≤ r(n) and psP^dt(S) ≥ q(n). Then
   psP^dt(FIND1) = Ω(q(n)/(r(n) + v(n)))." [GIPS, p. 36:7]. Take S := FIND1_{α′}. It is verifiable with
   v = 1 query. BPP^dt(S) ≤ r := ⌈ln 4/α′⌉: query r uniformly random coordinates and output the first 1;
   this fails with probability ≤ (1 − α′)^r ≤ 1/4, which is the success probability 3/4 that the proof of
   Theorem 3 starts from. q(m) = Ω(m), and r and v are constants. So psP^dt(FIND1) = Ω(m) at lengths c·m,
   where c is the constant of that proof.
   - *Reading of Theorem 3 for a promise problem.* GIPS define psP^dt for total search problems [p. 36:6],
     and FIND1 itself is a promise problem. The proof of Theorem 3 uses S only through a family of depth-r
     trees that solves S with probability ≥ 3/4 on each input of length n in the domain ("for each x ∈ I of
     length n"; I is not defined in the text), a Chernoff and union bound over those inputs, the
     v-query verifier, and the hypothesis psP^dt(S) ≥ q. It never uses totality. The FIND1 inputs that it
     builds have at least 2/3 ones, so they satisfy FIND1's promise. The automated check of this proof
     confirmed this reading against GIPS's text.
   - *Every length.* For length N let n := ⌊N/c⌋, and pad the length-cn FIND1 instances of that proof with
     N − cn < c zeros. They still have at least (2/3)cn ≥ N/2 ones once n ≥ 3. A pseudo-deterministic
     algorithm for FIND1 on length N outputs, on them, a canonical coordinate where the input is 1, hence
     not a padding coordinate. So the reduction of Theorem 3 goes through, and psP^dt(FIND1) = Ω(N) at every
     large N. ∎

The same proof with δm replaced by any reasonable d(m) → ∞ gives psP^dt(FIND1) = Ω(d(m)). At d = √m this is
GIPS's remark after Theorem 14.

**Consequences.**
- Conjecture 16 implies psP^dt(FIND1) = Ω(n) (s ≤ bs, then Lemma 7.2). This is GIPS's §1.2 claim.
- BS-lin is the weakest colouring premise for the linear bound among the statements in this paper.
  Theorem 14 (bs = Ω(√m) at a point with a constant fraction of ones) and the result of Chattopadhyay,
  Dahiya and Mahajan (Section 9) are partial results toward it. They are incomparable: CDM's bound is
  weaker in scale (n^{1/3}), but holds at weight ≥ n/2 and for one-sided blocks.
- Conjecture 17 no longer offers a route, by Corollary 5.2. This does not weaken the route through
  Conjecture 16 or BS-lin.

## 8. Computational evidence

All checks below are exhaustive over the stated ranges and used small single-core runs. The programs (C and
Python; a SAT solver for the exact values, with every model re-verified by an independent brute-force
checker) are not part of this repository. Appendix A gives a self-contained Python check of the main
construction.

**Rule W.**
- Up-variety exactly 3 at s = 2k for every s from 4 to 26 (independent code of the first reviewer; the
  author's code covers s = 6 to 24). At s = 26 this is about 9.7 million sets Y. The number of Y with
  up-variety 2 is the Catalan number C_k.
- The bound s/gcd(s, k) + 1 has no violation for 2 ≤ k ≤ s/2, s ≤ 22, nor for all 1 ≤ k < s ≤ 20.
- Rule W(a, 1) (Proposition 3.5): for all 190 pairs 1 ≤ k < s ≤ 20, λ(D) ∈ D and the up-variety is at most
  ⌈s/k⌉ + 1; 153 pairs attain the bound. For example (11, 4) → 4 and (14, 5) → 4, where the gcd rule gives
  5 and 6.
- With odd s and k = ⌊s/2⌋, Rule W with the gcd steps gives 3 for s ≤ 21. This is not proved; the gcd
  bound there is s + 1.
- Exact values from SAT lower bounds or Proposition 3.1: L(6,3) = L(8,4) = L(10,5) = L(14,7) = 3,
  L(9,3) = 4, L(10,3) = 4, L(11,5) = L(13,6) = 3.
- Natural rules (the smallest element, and three bracket-matching rules) give k + 1 at s = 2k ≤ 16.

**The composed colouring.**
- Lemma 4.1 with Rule W, built over the whole cube: properness at every nonzero point; coverage of every
  heavy closed neighbourhood; maximum heavy colourfulness against the bound. Grid: (s, q) ∈ {(4,2), (6,2),
  (8,2), (10,2), (6,3), (9,3), (12,3), (8,4), (12,4), (10,5)}, every m from 2s to 24: 80 instances, 60 of
  them with s ∤ m. All pass. The measured up-variety was q + 1 in every case.
- Independent checks by the reviewers: nine unpadded instances (m = 12 to 30, α = 1/2 and 1/3) and seven
  padded instances, all within the bound. Appendix A reproduces seven more.
- Comparison with lex-first (colour = lowest set bit), whose heavy colourfulness is ⌊m/2⌋ + 2 at α = 1/2
  (verified for m = 4 to 14). The composed colouring is already better at m = 12 (7 against 8); at m = 23,
  s = 8 it gives 9 against 13. An exact formula for the block colouring, validated against brute force,
  gives 40 against 110 at m = 216.
- Maximum heavy sensitivity of the composed colourings: 8 to 22 for m = 12 to 30.

**Small exact values of the colouring problem.** At α = 1/2, the least possible maximum heavy
colourfulness is exactly 4 for every m from 6 to 13 (col ≤ 3 unsatisfiable, col ≤ 4 satisfiable; for
m = 6 to 10 also reproduced by a reviewer's independent encoding). At m = 14 it is 4 or 5. The least
possible maximum heavy sensitivity at α = 1/2 is 3 for m = 6 to 9. These values say nothing about the
asymptotics, but they are consistent with heavy colourfulness much smaller than √m.

**Theorem 6.2.**
- A reviewer's independent code checked the per-α inequality on 148 random instances (n = 6 to 11, arity
  ≤ k ∈ {2, 3, 4}, XOR and CNF, θ = a ∈ {1, 2, 3}, wild sets of density up to 25%): 106,440 points α, no
  violation; the bound is attained on some instances.
- A direct check of step 4 (188 instances, 47,405 colour-changing flips) and of the arithmetic of
  Corollary 6.3 (200,000 random parameter sets) found no failure.
- The author's own check (18 configurations, n = 10 to 18, no wild variables) found no violation.

## 9. Related work

- **GIPS** [GIPS]. Theorem 14 (block sensitivity Ω(√m) at a heavy point) is the only lower bound for the
  colouring problem in the source. GIPS discuss no example colouring.
- **Chattopadhyay, Dahiya and Mahajan** [CDM23; CDM25]. For the GIPS colouring problem they prove that
  either the monotone or the anti-monotone block sensitivity is Ω(n^{1/3}) at a point of weight at least n/2
  (abstract of ECCC TR23-039 rev. 1, read at source; theorem number and section [verify]). The journal
  version in *computational complexity* (2025) was not read in full [verify].
- **Dahiya's thesis** [Dah24]. Its §7.7 contains the CDM colouring result and mentions only
  Conjecture 16 as open. It states the observation of Lemma 7.2 (p. 185). It does not mention
  colourfulness or Conjecture 17. It was read in full during the preparation of this note, but not by
  the writer of this text.
- **Aaronson, Gur and Li** [AGL26]. A study of pseudo-deterministic quantum algorithms. We searched the full
  text (arXiv HTML version). It restates GIPS's Ω(√N) bound for FIND1 and does not mention hypercube
  colourings or Conjectures 16 and 17.
- **Ben-David and Ebtehaj** [BDE26] [verify] describe FIND1's pseudo-deterministic complexity as "only
  known to be between Ω(√n) and O(n)"; a full-text search found no colouring content.
- **The cycle lemma** [DM47; Ran60] [verify]. Rule W at s = 2k is the cycle-lemma point of a ±1 sequence.
  We found no prior use of it to bound the variety of a choice function on the stars of a cube layer.

Neither the CDM papers, nor Dahiya's thesis (as reported to us), nor AGL contains colourfulness or
Conjecture 17. Automated searches (December 2026) also covered every work citing GIPS (23) and every work citing CDM (13),
by title and snippet, and a full-text search of the works citing GIPS for colouring terms. None of them
mentions Conjecture 17 or an upper bound on colourfulness. This is not a complete literature search.

## 10. Open problems as of 12 December 2026

1. **Conjecture 16** (linear sensitivity at a heavy point). Open. Every "first good block" composition has
   linear sensitivity (Remark 5.3), so sublinear sensitivity, if it exists, needs a block selector without
   sharp per-block thresholds. One reviewer suggests choosing the block by a first-argmin walk over the
   block weights, by analogy with Rule W (untested).
2. **BS-lin** (Statement 7.1). Open. Known partial results: √m (Theorem 14), and, incomparably,
   n^{1/3} for one-sided blocks at weight ≥ n/2 (CDM). By Lemma 7.2 it implies
   the linear bound for FIND1. GIPS §7 name sensitivity and approximate degree as incurring a quadratic
   loss; they do not name block sensitivity.
3. **The sensitivity variant on S(C).** Read off GIPS's proof of Theorem 14:

     (SC16) there is a family (C_n) of k-XOR formulas, defined for all large n, with m = Θ(n), γ(C_n) ≥ γ > 0
     and GIPS's disjointness property (∃ε > 0: every S ⊆ [n] has S′ ⊆ S, |S′| ≥ ε|S|, with the sets B(x_i),
     i ∈ S′, pairwise disjoint), and δ > 0, such that for all large n every proper c has α with
     bsens_c(α) ≥ δn.

   - *The existential quantifier is needed* (observation of the reviewers of Section 6; checked by the
     author). Over all such families the statement is false. With "k-XOR" read as arity ≤ k (GIPS's
     Definition 5 says "at most k variables"): let T be x₁⊕x₂⊕x₃ = 0, x₁⊕x₂⊕x₃ = 1, x₁⊕x₂ = 0, x₁ = 0
     (full column rank, unsatisfiable), take ⌊n/3⌋ variable-disjoint copies, and put each leftover variable
     in a single constraint x = 0. Every assignment falsifies one of the first two rows of each copy, so
     γ ≥ 1/5 for n ≥ 6, and the disjointness property holds with ε = 1/3. Colour β by whichever of the
     first two coordinates of copy 1 is 1, extended properly off S(C). Then bsens ≤ 3 everywhere. With
     "k-XOR" read as exact arity k (GIPS's Corollary 8 draws "size-k" constraints), an exact-arity-3 witness
     exists: on t variables take all C(t, 3) triples with a right-hand side that makes the system
     unsatisfiable. For t = 5, …, 9 this has full column rank, and a suitable right-hand side makes every
     assignment falsify at least 2/10, 6/20, 9/35, 16/56 and 30/84 of the constraints (computed by the second
     reviewer; the author re-checked t = 5 exhaustively and t = 6 by search). Partition n ≥ 5 variables
     into copies of sizes 5 to 9, with copy 1 of size 5. Then γ ≥ 1/5, ε ≥ 1/9, and the solver "lowest
     falsified constraint of copy 1" has bsens ≤ 5.
   - *Links (unreviewed).* (SC16) implies BS-lin: GIPS's disjointness step gives linear block sensitivity
     at the dimensions m(n). Other m follow by restricting a colouring to a subcube {0,1}^{m(n)} × 0^{m−m(n)},
     which stays proper. So (SC16) implies the linear FIND1 bound through Lemma 7.2. If β is injective (A of
     full column rank), every solver of S_C is c∘β for some proper c. Then (SC16) is equivalent to linear
     sensitivity of S_C, which gives psP^dt(S_C) = Ω(n) by Nisan's argument. That is the S_C half of GIPS's
     §7 conjecture, and it gives the FIND1 bound by Theorem 3 with v = k and r = O(k/γ).
   - No proof is known that (SC16) implies Conjecture 16, or the converse. The obvious arguments fail: a
     block flip passes through intermediate points where the colour may change, and Conjecture 16's β need
     not lie in S(C).
   - *Reviewers' ideas.* (a) A barrier for fixed orders (unreviewed): if every set of at most εn
     constraints is satisfiable and touches Ω(n) variables, then every solver of the form "first falsified
     constraint in a fixed order" has linear sensitivity. So a sublinear solver cannot be a fixed-order
     selector. (b) The right test-bed parameter is resolution width or expansion, not the size of the
     smallest unsatisfiable subsystem. Tseitin formulas on an N-cycle have no unsatisfiable proper subsystem,
     yet binary search on segment parities solves S_C with O(log N) queries. (c) A falsifiable statement for
     small expanders (Tseitin on K₄, K_{3,3}, the Petersen and Heawood graphs): is the least maximum
     sensitivity of a solver Ω(width)? If true in general, it would give (SC16) for expanding families
     through width lower bounds [BSW01] [verify]. (d) An imported method (speculative): functions of low
     sensitivity have low-degree approximations [GNSTW16] [verify]. A low-sensitivity solver would then
     give an approximate low-degree refutation, against degree lower bounds for random k-XOR
     [Gri01; Sch08] [verify]. The obstacle is that the approximation is controlled under the uniform
     measure, not under the pseudo-expectation; this is the "approximate degree" loss that GIPS name.
4. **Solver-side block sensitivity.** Is the least, over solvers f of S_C, of max_α bs(f, α) linear for
   expanding k-XOR? A yes gives psP^dt(S_C) = Ω(n) through bs = O(BPP^dt) [Nis91], and so the linear FIND1
   bound by Theorem 3, with v = k and r = O(k/γ) (sample O(1/γ) constraints and query their k variables
   each, as in the proof of GIPS's Corollary 8).
5. **The linear bound for FIND1** itself: open. Nothing in this paper settles it in either direction.
6. **The true order of heavy colourfulness.** Is it O(1), Θ(√m) or in between? Data: 4 at α = 1/2 for
   m = 6 to 13. A two-level composition would need an in-block colouring with both bounded up-variety at
   layer θ and o(s) colourfulness above θ. One reviewer notes that a block-composed in-block colouring has
   up-variety about B′L′ at layer θ, so the naive recursion does not close. The object
   "min over c of max(up-variety at θ, colourfulness above θ)" can be tested by SAT for s ≤ 14. We know of no
   lower bound on heavy colourfulness that grows with m.
7. **Closing L(s, k).** Proposition 3.5 leaves L(s, k) ∈ {⌈s/k⌉, ⌈s/k⌉ + 1} when k ∤ s. One reviewer
   suggests counting only the record-low levels that g_Y can reach. Coprime steps (k + 1, k) at s = 2k + 1
   would then explain the observed value 3.

## 11. Review status and limitations

The status at the top applies. In detail:
- **Conjecture 17 as stated (Sections 2–5).** A first independent automated review read GIPS at source,
  matched the formal reading symbol by symbol, and checked Proposition 3.1, Theorem 3.2 and Lemma 4.1 for
  r = 0 line by line, with independent code. At that stage the refutation covered only m divisible by s,
  and the review required the padding step. A second independent automated review, given only the revised
  text, checked the padded construction (Lemma 4.1 with r > 0), Theorem 5.1 and Corollary 5.2 line by line,
  with its own brute force, and found no gap. Its minor corrections are incorporated. It also proposed
  Proposition 3.5 and the exact value L(qa, a) = q + 1; Proposition 3.5 is not separately reviewed.
- **Theorem 6.2 and Corollary 6.3.** Two independent automated reviews: the first line by line and by
  independent code, the second (given only the text) line by line. No gap; minors incorporated.
- **Lemma 7.2.** A known observation [GIPS, §1.2; Dah24]. The written proof was proposed by the first
  reviewer of Section 6, checked by the author, and checked line by line by one further independent
  automated review, which confirmed the promise reading of GIPS's Theorem 3 (step 4).
- **Remarks in Section 10** (the small-core family, the links of (SC16), the fixed-order barrier, the
  Tseitin example): unreviewed.
- This text is a rewrite of the reviewed notes, and has not itself been reviewed.
- Nothing here is machine-checked.

**Limitations.**
- *Reading of Conjecture 17.* The refutation is of Conjecture 17 as stated: β over the whole m-cube,
  neighbours the m single-bit flips, Ω(n) read with √m = o(n). Section 6 treats the variant on constraint
  vectors; Section 10 lists what remains.
- *Prior art.* The search of Section 9 is not complete. Dahiya's thesis was read in full during
  preparation by another reader (Section 9). The CDM journal version was not read in full.
- *Scope.* This removes a proposed route to a linear pseudo-deterministic lower bound for FIND1. It does not
  give or exclude such a bound.

**What to attack first.** (1) The formal reading of Conjecture 17 (Section 2.3), in particular the symbol n.
(2) Case A of Lemma 4.1: the single exit colour and the coverage step. (3) Step 4 of Theorem 3.2 (the tie
between prefix and suffix). (4) Step 4 of Theorem 6.2 (at most one changed coordinate per earlier block).
(5) Step 4 of Lemma 7.2, and whether Dahiya's thesis or CDM already contain the promise step.

## References

- [AGL26] H. Aaronson, T. Gur, J. Li. Pseudo-deterministic quantum algorithms. arXiv:2602.17647, 19 February
  2026. Preprint. Full text (HTML version) searched for colouring content.
- [BDE26] S. Ben-David, S. Ebtehaj. CCC 2026, LIPIcs, article 39; p. 39:6. [verify] (title and details not
  confirmed by us)
- [BSW01] E. Ben-Sasson, A. Wigderson. Short proofs are narrow — resolution made simple. Journal of the ACM
  48(2), pp. 149–169, 2001. [verify]
- [CDM23] A. Chattopadhyay, Y. Dahiya, M. Mahajan. Query complexity of search problems. ECCC TR23-039,
  revision 1 (18 July 2023); MFCS 2023 [verify]. Abstract read at source.
- [CDM25] A. Chattopadhyay, Y. Dahiya, M. Mahajan. Pseudo-deterministic query complexity of search problems.
  computational complexity 34(2), article 20, 2025. DOI 10.1007/s00037-025-00266-7. Bibliographic data
  confirmed; content not read [verify].
- [Dah24] Y. Dahiya. Exploring size complexity and randomness in the query model. PhD thesis, Homi Bhabha
  National Institute (Institute of Mathematical Sciences, Chennai), 2024. Examined thesis; not
  peer-refereed. §7.7 (Theorem 7.7.3 and the observation quoted on p. 185). See Section 9 for the
  scope of the source check.
- [DM47] A. Dvoretzky, Th. Motzkin. A problem of arrangements. Duke Mathematical Journal 14(2),
  pp. 305–313, 1947. DOI 10.1215/S0012-7094-47-01423-3. Bibliographic data confirmed; the cycle lemma as
  stated there [verify].
- [GG11] E. Gat, S. Goldwasser. Probabilistic search algorithms with unique answers and their cryptographic
  applications. ECCC TR11-136, 2011. (As listed in [GIPS].) [verify]
- [GGR13] O. Goldreich, S. Goldwasser, D. Ron. On the possibilities and limitations of pseudodeterministic
  algorithms. ITCS 2013, pp. 127–138. DOI 10.1145/2422436.2422453. Bibliographic data confirmed; content
  not read [verify].
- [GIPS] S. Goldwasser, R. Impagliazzo, T. Pitassi, R. Santhanam. On the pseudo-deterministic query
  complexity of NP search problems. 36th Computational Complexity Conference (CCC 2021), LIPIcs 200,
  pp. 36:1–36:22. DOI 10.4230/LIPIcs.CCC.2021.36. Also at
  https://www.ias.edu/sites/default/files/GoImPiSa21.pdf (the same file). Used: §1.2 (p. 36:4); §2
  (p. 36:6); Definition 2 and Theorem 3 (p. 36:7); Theorems 4 and 7 (p. 36:8); Corollary 8 (p. 36:9); proof
  of Theorem 7 (p. 36:10); §5.1, Definition 13, Theorem 14, Definition 15 (p. 36:11); proof of Theorem 14,
  Conjectures 16 and 17 (p. 36:12); §7 (p. 36:19).
- [GNSTW16] P. Gopalan, N. Nisan, R. A. Servedio, K. Talwar, A. Wigderson. Smooth Boolean functions are easy:
  efficient algorithms for low-sensitivity functions. ITCS 2016. [verify]
- [Gri01] D. Grigoriev. Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity.
  Theoretical Computer Science 259, 2001. [verify]
- [Nis91] N. Nisan. CREW PRAMs and decision trees. SIAM Journal on Computing 20(6), pp. 999–1007, 1991. DOI
  10.1137/0220062. Used through [GIPS, proof of Theorem 7]. [verify]
- [Ran60] G. N. Raney. Functional composition patterns and power series reversion. Transactions of the
  American Mathematical Society 94(3), pp. 441–451, 1960. DOI 10.1090/S0002-9947-1960-0114765-9.
  Bibliographic data confirmed; the lemma as stated there [verify].
- [Sch08] G. Schoenebeck. Linear level Lasserre lower bounds for certain k-CSPs. FOCS 2008. [verify]

## Appendix A. A self-contained check

The following Python program checks Rule W (up-variety exactly 3 at s = 2k for k = 2..8; the bounds
s/gcd(s, k) + 1 and ⌈s/k⌉ + 1 for all 1 ≤ k < s ≤ 14), then builds the colouring of Section 4 over the
whole cube for seven (m, q, a) and checks properness and Lemma 4.1. It runs in a few seconds. Output:
(13,2,3): L = 3, max col 7, bound 10; (14,2,3): 3, 8, 10; (15,2,3): 3, 8, 10; (17,2,4): 3, 8, 12;
(16,3,2): 4, 10, 12; (17,3,2): 4, 11, 13; (17,2,3): 3, 8, 11.

```python
from itertools import combinations
from math import gcd, ceil

def walk_choice(D, s, up, down):
    h = best = arg = 0
    for i in range(s):
        h += up if i in D else -down
        if h < best:
            best, arg = h, i + 1
    assert arg in D
    return arg

def up_variety(s, k, up, down):
    worst = 0
    for Y in combinations(range(s), k - 1):
        Ys = set(Y)
        vals = {walk_choice(Ys | {j}, s, up, down) for j in range(s) if j not in Ys}
        worst = max(worst, len(vals))
    return worst

for k in range(2, 9):
    assert up_variety(2 * k, k, 1, 1) == 3
for s in range(2, 15):
    for k in range(1, s):
        g = gcd(s, k)
        assert up_variety(s, k, (s - k) // g, k // g) <= s // g + 1
        assert up_variety(s, k, ceil((s - k) / k), 1) <= ceil(s / k) + 1

def check_padded(m, q, a):
    s, theta = q * a, a
    lam = {sum(1 << i for i in D): walk_choice(set(D), s, q - 1, 1)
           for D in combinations(range(s), theta)}
    L = up_variety(s, theta, q - 1, 1)
    B, r = m // s, m % s
    def c(x):
        for b in range(B):
            blk = (x >> (b * s)) & ((1 << s) - 1)
            w = bin(blk).count("1")
            if w >= theta:
                return b * s + (lam[blk] if w == theta else (blk & -blk).bit_length() - 1)
        P = x >> (B * s)
        if P:
            return B * s + (P & -P).bit_length() - 1
        return (x & -x).bit_length() - 1
    t = -(-m // q)
    worst = 0
    for x in range(1, 1 << m):
        assert (x >> c(x)) & 1
        if bin(x).count("1") >= t:
            cols = {c(x)} | {c(x ^ (1 << i)) for i in range(m) if x ^ (1 << i)}
            worst = max(worst, len(cols))
    bound = max(s + 1 + (B - 1) * L, r + B * L)
    assert B * (theta - 1) <= t - 2 and worst <= bound
    return L, worst, bound

for mqa in [(13, 2, 3), (14, 2, 3), (15, 2, 3), (17, 2, 4), (16, 3, 2), (17, 3, 2), (17, 2, 3)]:
    print(mqa, check_padded(*mqa))
```
