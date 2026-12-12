# One-way functions and the unprovability of fixed-polynomial circuit upper bounds in PV with the retraction weak pigeonhole principle

[author]

Draft of 12 December 2026.

**Status.** Not peer reviewed. Checked by automated review only (two independent automated reviews of
the argument; one step, the seeded form of Krajíček and Oliveira's Lemma 3.2, was checked against the
source afterwards; Section 7). Not machine-checked. A read by an outside expert is needed before the
result is claimed. The result is conditional: it assumes that infinitely-often one-way functions exist.
It does not settle the unconditional statement, and it does not address APC₁ itself.

**Novelty.** We found no earlier statement of Theorem 1. Its method is not new: every ingredient is in
Carmosino, Kabanets, Kolokolova and Oliveira [CKKO21] (Section 5), and the prior-art risk for the method
is high. We describe Theorem 1 as a new statement proved with known technique.

Citations marked [verify] were not confirmed at source.

## Abstract

Krajíček and Oliveira [KO17] proved that for every k ≥ 1 there is a language L ∈ P such that Cook's
theory PV does not prove L ∈ SIZE(n^k). They name as "perhaps the most accessible problem" the extension
of this result to PV with the dual weak pigeonhole principle for polynomial-time functions, the theory
APC₁. We prove a conditional result for a subtheory of APC₁. If infinitely-often one-way functions exist
(secure against uniform probabilistic polynomial-time inverters), then for every k ≥ 1 there is a unary
PV function symbol h such that for no constant c does PV + rWPHP(PV) + True₀ prove that h has circuits
of size c·n^k. Here rWPHP(PV) is the retraction weak pigeonhole principle for polynomial-time functions,
and True₀ is the set of all true universal sentences of the language of PV. The proof relativizes.

The proof follows Krajíček and Oliveira: a witnessing (KPT) argument, unrolled one stage at a time, and
a formalized Santhanam–Williams argument at each stage. The new axioms are Skolemized, and each Skolem
value that the unrolling needs is supplied by a short block of a pseudorandom generator's output. The
seed blocks are short enough to be carried inside Krajíček and Oliveira's padding, as advice. A single
uniform distinguisher, built once the unrolling is complete, shows that some choice of seeds answers
every Skolem query correctly at infinitely many lengths, and one such length suffices. The device of
fixing a short seed of a pseudorandom generator and absorbing it as advice, the seed placed inside the
direct-connection language, and the randomized witnessing of weak pigeonhole Skolem functions are all in
[CKKO21]. Theorem 1 is their plan run with a pseudorandom generator built from a one-way function.

## 1. Introduction

### 1.1 Unprovability of circuit upper bounds

Write UP_{k,c}(f), for a unary PV function symbol f, for the sentence of [KO17, eq. (2.1), p. 2]

  ∀1^{(n)} ∃circuit C_n (|C_n| ≤ c·n^k) ∀x (|x| = n), f(x) ≠ 0 ↔ C_n(x) = 1,

which says that the polynomial-time language defined by f has circuits of size c·n^k. Krajíček and
Oliveira proved [KO17, Theorem 2.1, p. 2]:

> "For every k ≥ 1 there is a unary PV function symbol h such that for no constant c ≥ 1 PV proves the
> sentence UP_{k,c}(h)."

They note that only the universality of the axioms matters [KO17, §2, p. 2]: "In fact, we could add to
PV any set of true universal sentences as additional axioms, and our unprovability result would still
hold." They also state the open problem this note addresses [KO17, §1, p. 2]:

> "Perhaps the most accessible problem is to extend our result to PV augmented by the dual weak pigeonhole
> principle for polynomial time functions, a theory denoted APC1 by some authors."

The dual weak pigeonhole principle adds axioms that are ∀∃ but have no known polynomial-time witnessing:
a solution is a string outside the range of a map, which is easy to find by guessing and hard to verify.
Carmosino, Kabanets, Kolokolova and Oliveira [CKKO21] showed how such axioms can be witnessed by
randomness in the KPT game (their Theorem 4.7), and proved unprovability results for VAPC₁ for classes
above P (Theorem 1.5). For the class P itself the APC₁ question remains open; [CKKO21, Open Problem 6,
p. 13] asks for a proof that VAPC₁ ⊬ ZPP ⊆ SIZE[n^k].

### 1.2 Result

The retraction weak pigeonhole principle rWPHP(PV) (Section 2.2) says that no polynomial-time pair
(compressor, decompressor) is a retraction from ℓ-bit strings to shorter strings. It follows from the
dual weak pigeonhole principle, so PV + rWPHP(PV) is a subtheory of APC₁ (Section 2.2). Its solutions,
unlike those of the dual principle, are checkable in polynomial time, and at least half of all strings
are solutions.

**Theorem 1.** Suppose an infinitely-often one-way function exists (Definition 2.6). Then for every
k ≥ 1 there is a unary PV function symbol h such that for no constant c ≥ 1 does

  T := PV + rWPHP(PV) + True₀

prove UP_{k,c}(h). The proof relativizes (Section 4).

So, under the hypothesis, the KO17 conclusion holds for the subtheory PV + rWPHP(PV) of APC₁, and remains
true when all true universal sentences are added. As in [KO17], h is not explicit: it depends on the
hypothetical proofs. By compactness, as in [KO17, Corollary 2.3], for every k there are an h and a model of
T in which, for every c, h has no circuits of size c·n^k.

### 1.3 Idea of the proof

Skolemize rWPHP: add a function symbol ρ for each axiom, with the universal axiom "ρ returns a solution".
The theory T′ obtained is universal, and every genuine solver σ gives a model (ℕ, σ) of it. Assume, for a
contradiction, that T proves UP_{k,c_h}(h) for every unary PV symbol h. As in [KO17], apply KPT witnessing
to the bound for a hard function g, and then eliminate the KPT rounds one by one. Each round uses one
further instance of the assumption, applied to a succinct version of the circuits that the round proposes;
a formalized Santhanam–Williams argument [SW14] then shows that some input of length n refutes the
proposal, and Herbrand's theorem turns that into a polynomial-time counterexample function.

The obstacle, compared with [KO17], is ρ. Every function that the unrolling builds, and to which the
assumption is applied, must be a PV symbol, so every value of ρ the argument uses must be computed in
polynomial time. Each such value is a solution of an instance that is itself computed from n. We answer
the j-th such instance with the first ℓ_j bits of G(s_j), where G is a pseudorandom generator built from
the one-way function and s_j is a fresh short seed. The seeds become extra inputs of the PV symbols; they
are shorter than n^{1/(2k)}, so they fit inside Krajíček and Oliveira's padding and are absorbed as advice
by the Santhanam–Williams step. At the end, a single uniform distinguisher, built after the unrolling,
shows that at infinitely many lengths n some seed vector answers every instance correctly. Such a pair
(n, s) gives a model of T′ in which the KPT disjunction fails, a contradiction. One good length suffices,
because Krajíček and Oliveira's counterexamples are correct at every large length. That is why a generator
that is secure only infinitely often is enough.

The one point that needs care is the order of the seeds. A later instance may depend on earlier answers,
hence on earlier seeds; an instance that could read its own seed could defeat its own answer. The seed
blocks are created in the order in which the instances are created, and each instance depends only on
earlier blocks (Lemma 3.2). The distinguisher is then a conditional sequential hybrid.

### 1.4 What this does and does not settle

- It is conditional. The unconditional statement is open (Section 6).
- It is about PV + rWPHP(PV), not APC₁. Dual pigeonhole solutions cannot be checked in polynomial time,
  and the distinguisher of Section 3.6 needs such a check (Section 6).
- If P ⊄ SIZE[n^k] for every k, the conclusion of Theorem 1 holds by soundness, since T is true in ℕ.
  So Theorem 1 has content only in a world where P ⊆ SIZE[n^k] for some k and an io-one-way function
  exists. We do not know whether these two statements are consistent with each other; neither is known
  to imply the negation of the other.
- If rWPHP(PV) has a polynomial-time solver, its correctness is a true universal sentence, so
  PV + True₀ proves rWPHP(PV), and the conclusion follows from [KO17, Theorem 2.1] with its §2 remark,
  with no hypothesis on one-way functions. Theorem 1 is of interest when no such solver is known.

## 2. Preliminaries

### 2.1 PV, True₀ and circuits

PV is Cook's theory [Coo75], in the universal first-order formulation used in [KO17, §2]: it has a
function symbol for every polynomial-time algorithm, built by Cobham's limited recursion on notation, and
its axioms are universal sentences describing these algorithms. We use only that PV is a universal theory
true in ℕ, and the standard bootstrapping that [KO17] also uses (polynomial-time constructions on strings
and circuits are PV-definable, with their defining properties PV-provable). True₀ is the set of all
universal sentences of the language L_PV that are true in ℕ. A theory is universal if all its axioms are
universal sentences.

For a circuit y, CircuitVal(y, x) is the PV symbol that evaluates y on x. "∀1^{(n)}" quantifies over
strings of ones, and |C| denotes the number of gates of a circuit C [KO17, footnote 1].

### 2.2 The retraction weak pigeonhole principle

For PV function symbols E, G (with a parameter p), write E′(x, p) for the string E(x, p) truncated or
padded with zeros to length |x| − 1. The **retraction weak pigeonhole principle** rWPHP(PV) is the set of
axioms, one for each pair (E, G),

  rWPHP(E, G):  ∀u ∀p (|u| ≥ 1 → ∃x (|x| = |u| ∧ G(E′(x, p), p) ≠ x)).

It says that x ↦ E′(x, p) on ℓ-bit strings (ℓ = |u|) has no left inverse x′ ↦ G(x′, p): the pair is not
a retraction of {0,1}^ℓ into {0,1}^{ℓ−1}.

Two facts are used.

- **Checkability.** Whether x is a solution of the instance (E, G, ℓ, p) is decided in polynomial time
  (evaluate E and G).
- **Density.** For every instance with ℓ ≥ 1, at least half of {0,1}^ℓ are solutions. The non-solutions
  x satisfy G(E′(x, p), p) = x, so E′(·, p) is injective on them; it maps into {0,1}^{ℓ−1}, so there are
  at most 2^{ℓ−1} of them.

*Other formulations.* rWPHP is due to Jeřábek [Jeř07], where it is formulated with other stretch
parameters and the parameter forms are shown to be equivalent over PV₁ [Jeř07, Theorem 3.1(iii)]
[verify]. A circuit form ("for circuits C : {0,1}^n → {0,1}^{m(n)}, D : {0,1}^{m(n)} → {0,1}^n, if
m(n) < n, then there exists x with D(C(x)) ≠ x") is stated in [CLOW26, Definition 6.1] (preprint). The
proof below uses only checkability, density, and the fact that each axiom is ∀∃ with an open matrix. It
applies unchanged to any formulation with these properties: for the circuit form, Skolemize with a
validity check, as noted in Section 3.2.

*Relation to APC₁.* APC₁ is PV₁ together with the dual weak pigeonhole principle dWPHP(PV) [Jeř04;
Jeř07]. A retraction pair (E′, G) on ℓ-bit strings would make G(·, p) a surjection from {0,1}^{ℓ−1} onto
{0,1}^ℓ, which dWPHP(G) forbids. So every instance of rWPHP(PV) follows from an instance of dWPHP(PV),
up to the equivalence of stretch parameters over PV₁ [Jeř07] [verify]. Hence PV + rWPHP(PV) ⊆ APC₁.
[CLOW26] (preprint) cites Jeřábek for the stronger fact that APC₁ is ∀Σ^b_1-conservative over
PV₁ + rWPHP(PV) [verify]. UP_{k,c}(h) is not a ∀Σ^b_1 sentence, so this conservativity does not transfer
Theorem 1 to APC₁.

### 2.3 KPT witnessing and Herbrand's theorem

**Theorem 2.1** ([KPT91]; as stated in [KO17, Theorem 4.1, p. 5]). "Let T be a universal theory with
vocabulary L, φ be an open L-formula, and suppose that T ⊢ ∀w ∃u ∀v φ(w, u, v). Then there exist a constant
k ≥ 1 and a finite sequence t₁, …, t_k of L-terms such that T ⊢ φ(w, t₁(w), v₁) ∨ φ(w, t₂(w, v₁), v₂) ∨ …
∨ φ(w, t_k(w, v₁, …, v_{k−1}), v_k)."

**Herbrand's theorem.** If a universal theory T proves ∀w ∃u φ(w, u) with φ open, there are L-terms
t₁, …, t_q with T ⊢ ∀w ⋁_j φ(w, t_j(w)). (This is the form used in [KO17, proof of Lemma 3.3, p. 5].)

Both hold for any universal theory, in any language, in particular for the Skolemized theory of
Section 3.2.

### 2.4 Krajíček and Oliveira's Lemmas 3.1 and 3.2

**Lemma 2.2** ([KO17, Lemma 3.1, p. 4]). "For every d ≥ 1 there is L ∈ DTIME(n^{d+1}), represented by
algorithm g_{d+1} computing its characteristic function, such that for every time O(n^d) algorithm h
working with advice n^{2/3} there is c_h ≥ 1 such that PV proves:
∀n ≥ c_h ∀a(|a| = n^{2/3}) ∃x(|x| = n), h(x, a) ≠ g_{d+1}(x)."

The sentence is universal in the advice a: one fixed algorithm h, every advice string.

**The succinct language** ([KO17, §3, p. 4]). For a polynomial-time f that prints, on 1^{(n)}, the
direct-connection description of a circuit C_n of size c·n^k (the set of 4-tuples (1^{(n)}, u, v, w): a wire
from u to v, and gate or input information w), Krajíček and Oliveira "compress each such 4-tuple into the
5-tuple (Bin(n)01^{(n^{1/3k})}, u, v, w, 1^{(t)}) (3.2) where Bin(n) is the dyadic numeral for n (of length
log n + O(1) bits) and t is chosen to pad the length of the 5-tuple to exactly m(n) := ⌈n^{1/(2k)}⌉ bits,
as soon as n is sufficiently large". The language L_succ of these tuples "is polynomial time and an
algorithm f̃ recognizing it can be easily defined from f and, in particular, in PV".

**Lemma 2.3** ([KO17, Lemma 3.2, p. 4]). With f and f̃ as above, "assume that for some c̃ ≥ 1
PV ⊢ UP_{k,c̃}(f̃) (3.3). Let g := g_{3k} for a fixed integer k ≥ 3 be the function guaranteed to exist by
Lemma 3.1. Then there exists c_f ≥ 1 such that PV proves ∀1^{(n)}(n ≥ c_f) ∃x(|x| = n), g(x) ≠ C_n(x)
(3.4), where C_n(x) abbreviates CircuitVal(f(1^{(n)}), x)."

Its proof "will follow the proof of [SW14, Theorem 1.1] and is done in PV": assuming (3.4) fails, an
algorithm h receives x and an advice string describing a circuit D_m for L_succ on m-bit inputs, tries the
O(n^{2k+1}) triples (u, v, w), queries D_m on each 5-tuple, rebuilds C_n and evaluates it, in total time
O(n^{2k+2}); this contradicts Lemma 2.2 for k ≥ 3 [KO17, pp. 4–5]. The hypothesis (3.3) is used only to
obtain the circuits D_m. Section 3.5 proves the variant we need, with an extra seed input.

### 2.5 One-way functions and pseudorandom generators

All adversaries are uniform probabilistic polynomial-time machines (PPT).

**Definition 2.6 (io-one-way function).** A polynomial-time computable f is a *weak io-one-way function*
if there is a polynomial q such that for every PPT A there are infinitely many m with
Pr_{x ∈ {0,1}^m}[A(1^m, f(x)) ∈ f^{−1}(f(x))] ≤ 1 − 1/q(m). It is a *strong io-one-way function* if for every
PPT A and every polynomial p there are infinitely many m with that probability < 1/p(m). "An io-one-way
function exists" means that a weak one exists.

In both cases the set of lengths may depend on the adversary. The negation says: some adversary succeeds
at all large lengths.

**Definition 2.7 (io-PRG, prefix-consistent).** Let ε > 0 and σ₀(n) := ⌈n^ε⌉. A deterministic
polynomial-time H(1ⁿ, s, 1^L), with |s| = σ₀(n), output in {0,1}^L and time poly(n, L), is a
*prefix-consistent io-PRG with seed n^ε* if:
- (prefix-consistency) H(1ⁿ, s, 1^L) is a prefix of H(1ⁿ, s, 1^{L′}) whenever L ≤ L′;
- (security) for every polynomial L(n), every PPT A and every polynomial q, there are infinitely many n
  with |Pr_s[A(1ⁿ, H(1ⁿ, s, 1^{L(n)})) = 1] − Pr_y[A(1ⁿ, y) = 1]| < 1/q(n), where s is uniform on
  {0,1}^{σ₀(n)} and y on {0,1}^{L(n)}.

**Lemma 2.8.** If an io-one-way function exists, then for every ε > 0 there is a prefix-consistent io-PRG
with seed n^ε.

*Proof.* Each step is a standard uniform black-box reduction that turns an adversary that succeeds at all
large lengths into an adversary that succeeds at all large lengths; read contrapositively, each step
preserves io-security.
1. *Weak to strong* (Yao's direct product; [Gol01, Theorem 2.3.2] [verify]). An inverter for the direct
   product f^{(t)} with success ≥ 1/p at all large lengths gives an inverter for f with success
   ≥ 1 − 1/q at all large lengths.
2. *One-way function to one-bit-stretch generator* ([HILL99] [verify]). HILL give a generator G₁ with seed
   length poly(m) that uses f on inputs of length m, and a uniform reduction that turns a distinguisher for
   G₁ with advantage 1/poly at length m into an inverter for f with success 1/poly at length m.
3. *Stretch, prefix-consistently* (Blum–Micali, Goldreich–Micali iteration; [BM84], [Gol01, §3.3]
   [verify]). Output one bit of G₁(state), keep the remaining bits as the next state, and repeat. The
   output on L bits is a prefix of the output on L′ ≥ L bits. A distinguisher for L(n) output bits with
   advantage δ gives one for G₁ with advantage δ/L(n) at the same seed length (hybrid argument).
4. *Re-parametrization.* Let poly(m) be G₁'s seed length and put m(n) := the largest m with
   poly(m) ≤ ⌈n^ε⌉; use only the first poly(m(n)) seed bits. Every large m equals m(n) for some n, and the
   least such n is computable from m, so a distinguisher that succeeds at all large n gives one that
   succeeds at all large m. ∎

We did not find Lemma 2.8 stated in exactly this form; the io forms of Yao's and HILL's reductions are
used here as read off from their uniform, length-preserving structure [verify].

## 3. Main theorem and proof

### 3.1 Setup

Fix k. It suffices to prove Theorem 1 for k′ := max(k, 3): PV ⊢ UP_{k,c}(h) → UP_{3,c}(h) for k ≤ 3, so
an h that works for 3 works for k. So assume k ≥ 3, and let g := g_{3k} (Lemma 2.2 with d = 3k − 1).
Assume, for a contradiction:

  (H) for every unary PV function symbol h there is c_h ≥ 1 with T ⊢ UP_{k,c_h}(h).

We will use (H) for only finitely many symbols h, all of them PV symbols, and derive a contradiction. Fix
ε := 1/(4k) and σ₀(n) := ⌈n^ε⌉, and fix a prefix-consistent io-PRG H with seed n^ε (Lemma 2.8). H is fixed
before any proof is examined.

### 3.2 The Skolemized theory and its models

Let L′ be L_PV together with a new function symbol ρ_{E,G} for each pair (E, G) of PV symbols, and let

  T′ := PV ∪ True₀ ∪ {Sol_{E,G}},  Sol_{E,G}: ∀u ∀p (|u| ≥ 1 → |ρ_{E,G}(u, p)| = |u| ∧ G(E′(ρ_{E,G}(u, p), p), p) ≠ ρ_{E,G}(u, p)).

- T′ is universal.
- Every axiom rWPHP(E, G) follows from Sol_{E,G} with x := ρ_{E,G}(u, p). So every L_PV sentence that T
  proves, T′ proves. (No conservativity is needed.)
- An **instance** is a tuple I = (E, G, ℓ, p) with ℓ ≥ 1. A **solver** σ assigns to each instance a
  solution (one exists by density), and to each tuple with ℓ = 0 the empty string. For every solver σ,
  the structure (ℕ, σ), in which ρ_{E,G}(u, p) is interpreted as σ(E, G, |u|, p), is a model of T′: PV and
  True₀ are true L_PV sentences, and Sol holds by the choice of σ.
- KPT (Theorem 2.1) and Herbrand's theorem apply to T′.

(For the circuit form of rWPHP, add a polynomial-time validity test to the antecedent of Sol and let
invalid tuples take a fixed value; nothing else changes.)

L′-terms are compositions of PV symbols and the ρ symbols; no recursion on ρ is added.

### 3.3 The unrolling: families, seed blocks and teachers

**KPT.** By (H), T ⊢ UP_{k,c}(g) for some c, hence T′ ⊢ UP_{k,c}(g). This is a ∀∃∀ sentence with an open
matrix (the variable w ranges over strings 1^{(n)}). By Theorem 2.1 there are r and L′-terms t₁, …, t_r with

  T′ ⊢ ∀n ∀x¹ … x^r Δ_r,  Δ_r := ⋁_{i ≤ r} [ t_i(1^{(n)}, x¹, …, x^{i−1}) is a circuit with |t_i(…)| ≤ c·n^k ∧ (|x^i| = n → t_i(…)(x^i) = g(x^i)) ],

with circuit evaluation and the "≠ 0 ↔ = 1" convention written as in [KO17, p. 5].

**Families.** We build, stage by stage, a finite list of *families* F₁, F₂, …, F_R. A family is one
occurrence of a ρ-subterm ρ_{E,G}(a, b) in a term that the construction has produced, with polynomial-time
functions already built substituted for its free variables. Families are listed in the order in which
they are created, subterms before superterms.

**Seed blocks.** Family F_j receives, *when it is created*, a fresh seed block s_j ∈ {0,1}^{σ₀(n)}. We
write s = (s₁, s₂, …) and s_{<j} = (s₁, …, s_{j−1}).

**Computed instances, teachers and replacements.** For each family j we define, at its creation, three
polynomial-time functions of (1ⁿ, s_{<j}) or (1ⁿ, s_{≤j}):
- the *computed instance* F̃_j(n, s) := (E_j, G_j, |a_j*|, b_j*), where a_j*, b_j* are the arguments
  a_j, b_j evaluated with every inner ρ-occurrence (an earlier family i) replaced by its replacement
  r_i(n, s);
- the *teacher* z_j(1ⁿ, s) := H(1ⁿ, s_j, 1^{ℓ_j}), where ℓ_j is the length component of F̃_j(n, s);
- the *replacement* r_j(n, s): if ℓ_j = 0, the empty string; otherwise z_i(1ⁿ, s) for the least i ≤ j with
  F̃_i(n, s) = F̃_j(n, s).

All three are well defined when F_j is created: they refer only to families i ≤ j. No bound on later
families, and no common output length, is needed; ℓ_j may depend on (n, s_{<j}). For every L′-term τ
whose ρ-occurrences are all listed families, τ*(1ⁿ, s) denotes τ with each ρ-occurrence replaced by its
replacement; it is a polynomial-time function.

**Stage i (i = 1, …, r).** Suppose that polynomial-time functions e₁*, …, e_{i−1}* of (1ⁿ, s) have been
built (none for i = 1); each reads only the blocks created by the end of its own stage.
1. Substitute x^j := e_j*(1ⁿ, s) (j < i) into t_i and list the new ρ-occurrences of the resulting term as
   families (each with a fresh block). Let S_i be the number of blocks now created, and let f_i(1ⁿ, s_{≤S_i})
   be the replacement t_i*(1ⁿ, e₁*, …, e_{i−1}*).
2. *Cap.* Let f_i′(1ⁿ, s_{≤S_i}) := f_i(1ⁿ, s_{≤S_i}) if that is a circuit on n inputs with at most c·n^k
   gates, and otherwise a fixed one-gate circuit on n inputs. Then f_i′ is a PV symbol (with the seed
   vector as an extra input), and PV proves that it prints a circuit of size ≤ c·n^k.
3. Let f̃_i′ be the seeded succinct language of f_i′ (Section 3.5), a unary PV symbol. By (H),
   T ⊢ UP_{k,c̃_i}(f̃_i′) for some c̃_i. By Lemma 3.4 below (applied with seed length σ_i(n) := S_i·σ₀(n))
   and the deduction theorem, PV ⊢ UP_{k,c̃_i}(f̃_i′) → (3.4)_i, where

     (3.4)_i: ∀1^{(n)} (n ≥ c_i) ∀s′ (|s′| = σ_i(n)) ∃x (|x| = n ∧ g(x) ≠ CircuitVal(f_i′(1ⁿ, s′), x)).

   Hence T ⊢ (3.4)_i and T′ ⊢ (3.4)_i.
4. *Herbrand.* (3.4)_i is ∀∃ with an open matrix, so there are L′-terms h_{i,1}, …, h_{i,q} in (1ⁿ, s′)
   with T′ ⊢ ∀n ∀s′ (n ≥ c_i ∧ |s′| = σ_i(n) → ⋁_j [|h_{i,j}| = n ∧ g(h_{i,j}) ≠ CircuitVal(f_i′(1ⁿ, s′), h_{i,j})]).
   List their ρ-occurrences as families (each with a fresh block).
5. *Counterexample function.* Let h*_{i,j}(1ⁿ, s) be the replacement of h_{i,j}(1ⁿ, s_{≤S_i}); it reads
   s′ = s_{≤S_i} and, through the replacements of the Herbrand families, the blocks created up to the end of
   stage i. Let e_i*(1ⁿ, s) := the first h*_{i,j}(1ⁿ, s) that has length n and satisfies
   g(x) ≠ CircuitVal(f_i′(1ⁿ, s_{≤S_i}), x); if none does, 0ⁿ.

After stage r the list F₁, …, F_R is complete. R, the c_i, the c̃_i and all the functions above are
constants or fixed algorithms determined by the proofs given by (H). They do not depend on n.

**Lemma 3.1 (seed length).** For all large n, R·σ₀(n) ≤ n^{1/(2k)}/2. In particular every σ_i(n) is at
most n^{1/(2k)}/2 for large n.

*Proof.* R is a constant and σ₀(n) = ⌈n^{1/(4k)}⌉. ∎

### 3.4 Dependency order and the replacement lemma

**Lemma 3.2 (dependency order).** For every j, the computed instance F̃_j(n, s) depends only on n and
s_{<j}. The teacher z_j and the replacement r_j depend only on n and s_{≤j}.

*Proof.* By induction along the list. The arguments of F_j are built from
(a) e*_{<i} for the stage i at which F_j is created, which read only blocks created by the end of stage
    i − 1, and hence before F_j;
(b) the Herbrand variable s′ = s_{≤S_i}, when F_j is a Herbrand family of stage i; these blocks were
    created before F_j;
(c) replacements r_{i′} of inner ρ-occurrences i′ < j, which by induction read only s_{≤i′}.
So F̃_j reads s_{<j} only. z_j reads s_j and ℓ_j, and ℓ_j is read off F̃_j. r_j returns z_i for some
i ≤ j. ∎

The order matters. A family that could read its own block s_j could compute z_j and choose an instance
of which z_j is not a solution (a compressor that maps z_j to a reserved code, and a decompressor that
maps the code back to z_j). The construction never lets a family read its own block, because the block is
created together with the family and F̃_j is computed from earlier data.

**Good seeds.** For each (n, s) and j ≤ R let

  Good_j(n, s) :⟺ ℓ_j = 0 or z_j(1ⁿ, s) is a solution of F̃_j(n, s),

and Good_{≤j} := Good₁ ∧ … ∧ Good_j. Each Good_j is decidable in polynomial time (checkability) and, by
Lemma 3.2, depends only on (n, s_{≤j}).

**The solver σ_{n,s}.** For an instance I: if I = F̃_j(n, s) for some j ≤ R, let j be the least such
index; output z_j(1ⁿ, s) if it is a solution of I, and otherwise the lexicographically first solution. If
no family has computed instance I, output the lexicographically first solution. (Tuples with ℓ = 0 get
the empty string.) σ_{n,s} is a solver, so 𝔐_{n,s} := (ℕ, σ_{n,s}) ⊨ T′.

**Lemma 3.3 (replacement).** If Good_{≤R}(n, s) holds, then for every L′-term τ whose ρ-occurrences are
all listed families, τ^{𝔐_{n,s}}(1ⁿ, s) = τ*(1ⁿ, s).

*Proof.* Induction on τ. For a PV symbol applied to subterms, use the induction hypothesis. For a
ρ-occurrence F_j = ρ_{E,G}(a, b): by induction the model values of a and b equal a* and b*, so the instance
that 𝔐_{n,s} evaluates is F̃_j(n, s). Let i be the least index with F̃_i(n, s) = F̃_j(n, s). Good_i says
z_i solves F̃_i(n, s) = F̃_j(n, s), so σ_{n,s} returns z_i(1ⁿ, s) = r_j(n, s). (For ℓ = 0 both sides are the
empty string.) ∎

### 3.5 The seeded Santhanam–Williams step

This is Krajíček and Oliveira's Lemma 3.2 with an extra seed input. A precedent outside logic for placing
a generator seed inside the direct-connection language, and absorbing the good seed as advice, is
[CKKO21, Theorem 3.18, proof of Case 2, pp. 29–30] (Section 5).

**Seeded succinct language.** Let σ(n) be a polynomial-time computable length function with
σ(n) ≤ n^{1/(2k)}/2 for large n, and let f(1ⁿ, s′), |s′| = σ(n), be a PV symbol that PV-provably prints the
direct-connection description of a circuit C_{n,s′} on n inputs with at most c·n^k gates. Following
[KO17, (3.2)], encode each 4-tuple (1^{(n)}, u, v, w) of C_{n,s′} as

  (Bin(n)01^{(⌈n^{1/3k}⌉)}, s′, u, v, w, 1^{(t)}),

with t chosen to pad to exactly m(n) := ⌈n^{1/(2k)}⌉ bits, in a fixed encoding from which n is read first
and the other fields are then parsed by their lengths (|s′| = σ(n); u, v, w have lengths determined by n
and k). The fields other than s′ and the padding take n^{1/(3k)} + O(k log n) bits, so for large n the
tuple fits in m(n) bits. Let f̃ be the PV symbol recognizing the set of all such m-bit tuples, over all n
and all s′. It is a *unary* PV symbol: s′ is part of its one input.

**Lemma 3.4 (seeded KO17 Lemma 3.2).** Let k ≥ 3, g := g_{3k}, and σ, f, f̃ as above. Then for every c̃ ≥ 1
there is c_f such that

  PV ⊢ UP_{k,c̃}(f̃) → ∀1^{(n)} (n ≥ c_f) ∀s′ (|s′| = σ(n)) ∃x (|x| = n ∧ g(x) ≠ CircuitVal(f(1ⁿ, s′), x)).

*Proof.* Let h′ be the following algorithm, with input x of length n and advice a of length n^{2/3}. Parse
a as a pair ⟨D, s′⟩, with D a circuit on m(n) inputs and |s′| = σ(n). For each triple (u, v, w) of the
lengths allowed at n (O(n^{2k+1}) of them), evaluate D on the corresponding padded tuple; collect the
accepted triples as a direct-connection description; if this describes a circuit C on n inputs with at
most c·n^k gates, output C(x), and otherwise output 0. h′ stops after C₀·n^{3k−1} steps, for a constant C₀
chosen below, so h′ is a fixed algorithm running in time O(n^{3k−1}) with advice n^{2/3}. Let c_{h′} be given
for it by Lemma 2.2 (with d = 3k − 1, so g_{d+1} = g).

Reason in PV. Fix n ≥ c_f and s′ with |s′| = σ(n), and suppose ∀x (|x| = n → g(x) = CircuitVal(f(1ⁿ, s′), x)).
Instantiate UP_{k,c̃}(f̃) at 1^{(m(n))}: there is a circuit D with |D| ≤ c̃·m(n)^k = O(n^{1/2}) that agrees with
f̃ on all m(n)-bit strings. The description of D takes O(n^{1/2} log n) bits and |s′| ≤ n^{1/(2k)}/2, so
for large n the pair a := ⟨D, s′⟩, padded, has length exactly n^{2/3}. With this advice each evaluation of D
takes O(n^{1/2} log n) steps, the triple loop takes O(n^{2k+2}) steps and the final evaluation O(n^{2k})
steps, so for a suitable C₀ (fixed before c_f) h′ finishes within its clock, since k ≥ 3. D agrees with f̃
on every tuple that carries this n and this s′, so the collected description is exactly that of
C_{n,s′}, and h′(x, a) = CircuitVal(f(1ⁿ, s′), x) = g(x) for every x of length n. This contradicts the
sentence of Lemma 2.2 for h′ at n, whose ∀a covers a, provided c_f ≥ c_{h′}. So some x of length n has
g(x) ≠ CircuitVal(f(1ⁿ, s′), x).

The formalization in PV of "h′ rebuilds C_{n,s′} from D" is the same step that [KO17] carry out ("is done
in PV") for unseeded f, with s′ one more input of polynomial-time functions; we do not write it out
further, and neither do they. Take c_f larger than c_{h′} and than the thresholds for "large n" above. ∎

Two points of the proof carry the argument. UP_{k,c̃}(f̃) gives one circuit D on m-bit inputs that is
correct for every seed at once, so the seed costs only |s′| bits of advice. And Lemma 2.2 quantifies over
all advice strings for one fixed algorithm, so the pair ⟨D, s′⟩ is covered.

In stage i, Lemma 3.4 is applied to f := f_i′ and σ := σ_i, which satisfies the length condition by
Lemma 3.1.

### 3.6 One distinguisher

Let L*(n) be a polynomial bounding every ℓ_j(n, s), j ≤ R, over all s. It exists because the list is
finite and each F̃_j is polynomial-time. L* is fixed after the unrolling and is used only in this analysis.
By prefix-consistency, z_j(1ⁿ, s) is the ℓ_j-bit prefix of H(1ⁿ, s_j, 1^{L*(n)}).

For a fixed n, let s be uniform over all R blocks, and put

  p₀ := 1,  p_j := Pr_s[Good_{≤j}(n, s)]  (1 ≤ j ≤ R).

Let q_j be the same probability with the teacher of family j replaced by the ℓ_j-bit prefix of a uniform
y ∈ {0,1}^{L*(n)}, independent of s, and the blocks s_{<j} real.

**Claim 3.5.** q_j ≥ p_{j−1}/2.

*Proof.* Condition on s_{<j} with Good_{<j}. By Lemma 3.2, F̃_j(n, s) is then a fixed instance, and the
prefix of y is uniform and independent of it. By density, it is a solution with probability ≥ 1/2. ∎

**Block distinguishers.** A_j, on input 1ⁿ and a challenge w ∈ {0,1}^{L*(n)}: sample s_{<j} uniformly;
compute z₁, …, z_{j−1} and F̃₁, …, F̃_{j−1} and check Good_{<j}; if it fails, output 0; otherwise compute
F̃_j(n, s_{<j}) and output 1 iff ℓ_j = 0 or the ℓ_j-bit prefix of w solves it. Then Pr[A_j(U_{L*}) = 1] = q_j,
and Pr[A_j(H(1ⁿ, U_{σ₀(n)}, 1^{L*})) = 1] = p_j, because the challenge seed plays the role of s_j, is
independent of s_{<j}, and its output prefix is exactly z_j (prefix-consistency). So A_j has advantage
q_j − p_j against H at output length L*.

**The combined distinguisher A*.** Suppose that at some n, p_R(n) < 4^{−R}. Let j be the least index with
p_j < p_{j−1}/4; it exists, since otherwise p_R ≥ 4^{−R}. Then p_{j−1} ≥ 4^{−(j−1)} and, by Claim 3.5,

  q_j − p_j ≥ p_{j−1}/2 − p_{j−1}/4 = p_{j−1}/4 ≥ 4^{−R}.

A* estimates every q_j − p_j (j ≤ R) to within η := 4^{−R}/8, with total failure probability at most
δ := 4^{−R}/8, by sampling (R, η, δ are constants, so a constant number of samples suffices; A* can sample
both distributions itself, since H is a public polynomial-time algorithm). It picks the index j* with the
largest estimate and runs A_{j*} on its own challenge with fresh randomness. Its advantage at such an n is
at least (1 − δ)(4^{−R} − 2η) − δ ≥ 4^{−R}/2.

(Choosing j at random does not work: the other differences q_j − p_j can be negative.)

A* is one fixed uniform PPT machine, determined by the finitely many objects of Section 3.3. Its running
time is a polynomial whose degree is not bounded in advance; this is why the generator must be secure
against every PPT machine, and why a generator that fools only a fixed polynomial time bound would not
suffice.

**Conclusion of this section.** If p_R(n) < 4^{−R} held for all large n, A* would have advantage
≥ 4^{−R}/2 against H at output length L* at all large n, contradicting Definition 2.7. So p_R(n) ≥ 4^{−R} > 0
for infinitely many n, and for each such n there is a seed vector s with Good_{≤R}(n, s).

### 3.7 The contradiction

Pick n with p_R(n) > 0 and n ≥ max_i c_i, large enough for Lemma 3.1, and pick s with Good_{≤R}(n, s).
Work in 𝔐_{n,s} ⊨ T′.

- *Counterexamples are correct.* For each i, 𝔐_{n,s} satisfies the Herbrand disjunction of stage i at
  (n, s_{≤S_i}), since T′ proves it. By Lemma 3.3 the model values of the Herbrand terms are the replaced
  terms h*_{i,j}(1ⁿ, s), so one of them has length n and is a counterexample to f_i′(1ⁿ, s_{≤S_i}),
  and e_i*(1ⁿ, s) is one: |e_i*| = n and g(e_i*) ≠ CircuitVal(f_i′(1ⁿ, s_{≤S_i}), e_i*).
- *The KPT disjunction fails.* Evaluate Δ_r in 𝔐_{n,s} at x^j := e_j*(1ⁿ, s). By Lemma 3.3,
  t_i^{𝔐_{n,s}}(1ⁿ, x¹, …, x^{i−1}) = f_i(1ⁿ, s_{≤S_i}). If disjunct i held, f_i would be a circuit with at most
  c·n^k gates, so f_i′ = f_i, and f_i(x^i) = g(x^i) with |x^i| = n, contradicting the previous item. So every
  disjunct is false.

But 𝔐_{n,s} ⊨ T′ and T′ ⊢ ∀n ∀x Δ_r. This contradiction refutes (H).

**Bookkeeping.** (H) was used for the r + 1 symbols g, f̃₁′, …, f̃_r′, all unary PV symbols. So for one of
them, h, there is no c with T ⊢ UP_{k,c}(h). This proves Theorem 1. ∎

*Remark (where io suffices).* The object fixed after the unrolling is the distinguisher A*, not a test on
generator outputs. Each (3.4)_i holds at every n ≥ c_i, so any single good (n, s) yields the contradiction.
This is why io-security of H, against one machine, suffices.

*Remark (why the seeds must be short).* The seed vector enters the advice of Lemma 3.4, which must stay
below n^{2/3} with KO17's parameters, alongside the circuit D of size c̃·m^k with m ≈ n^{1/(2k)} + |s|. With
seeds of length n^a, the requirement c̃·(2n^a)^k ≤ n^{2/3} needs a·k < 2/3. A randomized teacher that uses
poly(n) ≥ n random bits does not fit; seeds of length O(log n) fit but can be enumerated, which turns the
teacher into a deterministic polynomial-time construction. Seeds of length n^ε, ε < 1/(2k), are the range
in which a generator is needed and fits.

## 4. Relativization

**Theorem 1 relativizes**: for every oracle O, if an io-one-way function exists relative to O (against
PPT^O inverters), then for every k there is a unary PV(O) symbol h such that for no c does
PV(O) + rWPHP(PV(O)) + True₀(O) prove UP^O_{k,c}(h). Each ingredient relativizes:
- Yao's amplification, HILL's construction and the Blum–Micali iteration are black-box reductions that
  use the function and the adversary as oracles [verify for HILL's uniform reduction relative to an oracle].
- KPT and Herbrand's theorem hold for any universal theory, in any language.
- Lemma 2.2 is a diagonalization with advice. Lemma 3.4 relativizes because evaluation of oracle circuits
  is a PV(O) function. That the Santhanam–Williams argument relativizes is stated in [MW18, Appendix A]
  [verify]; [CKKO21, p. 20] state "As our techniques relativize" before their Theorem 3.2, the relativized
  form of their Theorem 3.1, whose base case (their Theorem 3.3) is the Santhanam–Williams argument.
- The construction of Section 3 and the distinguisher A* use H, the families and the solver check as black
  boxes.

**Consequence.** If, relative to some oracle O, the conclusion of Theorem 1 fails for some k, then no
io-one-way function exists relative to O. So a relativized world in which PV + rWPHP(PV) + True₀ proves a
fixed-polynomial upper bound for every h ∈ PV(O) has no io-one-way function, and any proof of the
unconditional statement must work in such worlds as well.

## 5. Related work

**Every ingredient of the method is in [CKKO21].** We state this plainly: Theorem 1 is the plan of
Carmosino, Kabanets, Kolokolova and Oliveira run with a pseudorandom generator built from a one-way
function, applied to the KPT witnessing of Krajíček and Oliveira.

- **The seed device: [CKKO21, §1.3, p. 11].** "Thus to get a lower bound it would be sufficient to have a
  polynomial-time computable PRG G of seend length ≤ n^ε that fools the set {w | A(1ⁿ, w) ≠ ⊥}: by fixing
  a seed z such that A(1ⁿ, G(z)) ≠ ⊥, we can convert the FZPP-uniform construction into a ZPP-uniform
  construction that uses ≤ n^ε bits of advice to encode z, contradicting an existing lower bound. While
  constructing a PRG with these properties is a major open problem, …" (spelling as in the source). The
  "existing lower bound" is the almost-everywhere advice form of Santhanam–Williams, with the same exponent
  as here [CKKO21, §1.3, p. 9]: "(ii) H ∉ io-P/n^δ-uniform SIZE[n^k] (i.e., we have almost-everywhere
  hardness against uniform circuits constructed with n^δ bits of advice), where δ = 1/2k". [CKKO21] use
  instead the pseudodeterministic PRG of Lu, Oliveira and Santhanam [LOS21] (their Theorem 3.16), and name
  two of its limitations as "more serious issues" (p. 12): two-sided error, and "G′ only works infinitely
  often". The second does not arise here, because the Santhanam–Williams step we use holds at every large
  length (Section 3.7). One-way functions do not appear in the body of [CKKO21] (keyword search; they
  appear in bibliography titles).
- **Seed concatenation inside the direct-connection language: [CKKO21, Theorem 3.18, proof of Case 2,
  pp. 29–30].** "We use this generator to define the following language L^G_A = {(n, a, i) | a ∈ {0,1}^{n^ε},
  i ∈ {0,1}^{O(k log n)}, A(1ⁿ, G_n(a)) ≠ ⊥, and ⟨C_n^{G_n(a)}⟩_i = 1}, which can be viewed as the
  concatenation of the languages n^ε-DCL(C_n^{G_n(a)}) over all seeds a ∈ {0,1}^{n^ε} of the PRG G_n." A
  single small circuit for this language, together with a good seed as advice, gives a contradiction with
  their advice hierarchy (Lemma 2.5), with ε = 1/(3k). This is the complexity-theoretic form of our
  Lemma 3.4, with seed length n^{1/(3k)} where we use total seed length at most n^{1/(2k)}/2.
- **Randomized witnessing of weak pigeonhole Skolem functions: [CKKO21, Theorem 4.7, p. 41].** Their KPT
  witnessing theorem for VAPC₁ Skolemizes each dWPHP axiom with a new symbol F′ ("Intuitively, F′ is
  intended to be a multi-valued function that, on inputs n and P, should output some (arbitrary) string
  not in the range of F(P, ·)") and answers it with random strings, giving success probability ≥ 1/n^c
  per round. We answer the rWPHP Skolem symbols with generator outputs from short seeds instead. That this
  works rests on rWPHP solutions being checkable in polynomial time, which gives the distinguisher of
  Section 3.6.
- **The unrolling** is Krajíček and Oliveira's [KO17, §4]: KPT once, then one application of the
  formalized Santhanam–Williams lemma and of Herbrand's theorem per round. Their induction is on PV-provable
  disjunctions; with ρ present the counterexample functions are correct only in the models 𝔐_{n,s}, so we
  run the rounds forward and argue by truth in one model at the end. This is a reorganization of their
  proof, not a new method.
- **Sequential hybrid.** That a pseudorandom generator fools adaptively chosen tests, as long as a test does
  not see the seed it is applied to, is standard in cryptography.

**Results on the same theories and classes.**
- [CKKO21, Theorem 1.5, p. 7] (informal statements): "VAPC1 does not prove that ZPP^{NP[O(1)]} ⊆
  io-SIZE[n^k]" and "VAPC1 does not prove that MA//O(1) ⊆ io-SIZE[n^k]". These are for a stronger theory and
  larger classes, unconditionally. Open Problem 6 (p. 13): "In connection with Theorem 1.5 (Item 1), prove
  that VAPC1 ⊬ ZPP ⊆ SIZE[n^k]. A first step might be to obtain solutions to Problems 3 and 4." Theorem 1
  does not address it: our theory is weaker than VAPC₁, our class is P, and our result is conditional.
- Bydzovsky, Krajíček and Oliveira [BKO20] show unprovability for theories with the surjective weak
  pigeonhole principle for a language in ZPP^{NP[O(log n)]} [verify: exact statement and theorem number].
- Ježil and Tsintsilidas [JT26] (preprint) extend [KO17] to PV₁ + BB(Σ^b_1) [JT26, Theorem 1.13 = Theorem
  6.7: "For every k ∈ N, PV1 + BB(Σb1) ⊬ P ⊆ SIZE[n^k]"] and, for the common subtheory with
  Pich–Santhanam's result, to PV₁ + BB(sΣ^b_1, log) [JT26, Corollary 6.10]. Their footnote 1 (p. 3), "This
  unprovability statement can also be extended to a fragment of the theory APC1", is attached to the
  Pich–Santhanam statement, not to [KO17]. See Open problem 3.

**Cryptography and weak pigeonhole theories, other directions.**
- Pich and Santhanam [PS23] (arXiv 2312.08163; JACM 2026 per its listing [verify]) construct, from a
  one-way function and a function in E hard for subexponential-size circuits, a polynomial-time function
  witnessing errors of polynomial-size circuits for SAT, and formalize this in S¹₂ + dWPHP(PV). This is the
  nearest statement we know that uses one-way functions to build polynomial-time witnesses inside a weak
  pigeonhole theory. It needs a hardness assumption on E to make the witness deterministic, and it
  concerns provability for SAT. Theorem 1 avoids the hardness assumption by fitting the seed inside KO17's
  padding.
- Jeřábek [Jeř04] relates dWPHP(PV) to the existence of hard Boolean functions and formalizes the
  Nisan–Wigderson generator with a hard function as a parameter; seeds are of logarithmic length and are
  enumerated, not fixed as advice. It is a non-uniform analogue at most.
- Krajíček [Kra04] links dWPHP to pseudo-surjective functions and to the provability of circuit lower
  bounds [verify: read at abstract level only]. Krajíček [Kra21] showed that dWPHP is not provable in PV₁
  if P ⊆ SIZE[n^k] for some k, as summarized in [Oli25] [verify]; this uses a true upper bound as a
  hypothesis, in the converse direction. Ilango, Li and Williams [ILW23] separate APC₁ from PV₁ under
  cryptographic and complexity assumptions [verify: exact hypotheses].
- Oliveira's survey [Oli25] lists [KO17], [BKO20] and [CKKO21] as the line of results on the
  unprovability of upper bounds and states related open problems; it contains no one-way-function
  conditional result for P ⊆ SIZE[n^k] in a weak pigeonhole theory [verify: §5.1 and §6 read by keyword].

**Prior-art search.** Automated searches (December 2026) covered the works citing [KO17] (50), [CKKO21]
(17), [BKO20] (15), [PS23] (4) and [JT26] (3), by title and abstract, and keyword searches for one-way
functions together with unprovability of circuit upper bounds in weak pigeonhole theories. We found no
statement of Theorem 1, nor any statement that a cryptographic assumption implies unprovability of
P ⊆ SIZE[n^k] in a theory with a weak pigeonhole principle. This is not a complete literature search, and
because every ingredient is in [CKKO21], the risk that the statement, or the method applied to it, is
known to experts is high.

## 6. Open problems

1. **The unconditional statement.** Does PV + rWPHP(PV) + True₀ (or PV + rWPHP(PV)) fail to prove
   UP_{k,c}(h) for some h ∈ PV, for every k, with no hypothesis? Open. By Section 1.4 it holds if
   P ⊄ SIZE[n^k] for all k, and if rWPHP(PV) has a polynomial-time solver; by Theorem 1 it holds if an
   io-one-way function exists. By Section 4, any oracle relative to which it fails has no io-one-way
   function. The proof of Theorem 1 needs, for every finite adaptive list of rWPHP instance families, a
   polynomial-time teacher with seeds of length n^{o(1)} (below n^{1/(2k)}) that solves all of them at one
   common length for some seed. A deterministic polynomial-time construction of elements of dense
   polynomial-time sets, correct at all large lengths, would also serve (the proof of Section 3 with empty
   seeds, where Good holds at every large n); no such construction is known unconditionally.
2. **APC₁ and dWPHP.** The method stops at rWPHP because the distinguisher A* must check, in polynomial
   time, that a teacher's answer solves its instance. A dWPHP solution (a string outside the range of a
   map) can be checked only in coNP, so A* would not be a PPT machine. Extending Theorem 1 to APC₁ this
   way needs a generator secure against tests with an NP component, or a different test of the answers.
   Krajíček and Oliveira's problem for APC₁ [KO17, §1] and [CKKO21, Open Problem 6] remain open.
3. **Does PV₁ + BB(Σ^b_1) prove rWPHP(PV)?** If it does, then PV + rWPHP(PV) is contained in
   PV₁ + BB(Σ^b_1), and Ježil and Tsintsilidas's Theorem 6.7 [JT26] (a preprint) would give the conclusion
   of Theorem 1 for PV + rWPHP(PV) unconditionally. (The version with True₀ would need, in addition, that
   their argument tolerates added true universal axioms, as [KO17]'s does; we have not checked this
   [verify].) The same question for the subtheory PV₁ + BB(sΣ^b_1, log) of their Corollary 6.10 is weaker
   in its conclusion. We have not checked either question, and found no statement of it.
4. **Weaker hypotheses.** The proof uses two-sided pseudorandomness only through the single distinguisher
   A*. Is a one-sided object (a hitting-set generator with short seeds, against uniform tests that also
   receive the earlier seeds as input) enough? The answer would show whether the conclusion of Theorem 1
   needs more than derandomization of one-sided tests.

## 7. Review status and limitations

The status at the top applies. In detail:
- **The argument of Theorem 1.** A first independent automated review (adversarial) found a gap in an
  earlier version, in which the generator test was formed on outputs alone although later instance
  families read earlier seeds. It proposed the repair used here: seed blocks in creation order and the
  conditional sequential distinguisher of Section 3.6. A second independent automated review, given only
  the written argument, re-derived the proof line by line and found one further gap: the generator's
  output length was defined from a bound on all instance lengths, which exist only after the unrolling.
  The repair is prefix-consistency (Definition 2.7) with L* used only in the analysis (Section 3.6).
- **Lemma 3.4** (the seeded form of [KO17, Lemma 3.2]). Both reviews rated it low-risk but left it
  unchecked. It was checked afterwards against [KO17, §3] at source: the seed rides inside the succinct
  tuple, the advice is the pair ⟨D, s′⟩, and Lemma 2.2's quantifier over all advice strings covers the
  pair. It holds at the level of detail of [KO17]'s own proof, which also leaves the PV formalization of
  the reconstruction unwritten.
- **Changes in this text.** The rWPHP formulation of Section 2.2 (truncated compressor, one Skolem symbol
  per pair, no validity test) differs from the reviewed notes, which used the circuit form with a validity
  patch; the change removes a case and has not been separately reviewed. This text is a rewrite of the
  reviewed notes and has not itself been reviewed.
- **Lemma 2.8** (io-one-way function ⇒ prefix-consistent io-PRG) is assembled from standard reductions; the
  io forms are argued here, not cited from a source [verify].
- Nothing here is machine-checked.

**Limitations.**
- *Conditional.* The hypothesis is an io-one-way function against uniform adversaries. The conclusion is
  open without it.
- *Theory.* PV + rWPHP(PV) + True₀, a subtheory of APC₁ + True₀; APC₁ is not addressed.
- *Prior art.* High risk for the method (Section 5); the search was not complete.
- *Content beyond soundness.* Theorem 1 says something beyond the soundness of T only if P ⊆ SIZE[n^k]
  for some k (Section 1.4).

**What to attack first.** (1) Lemma 3.2 and Claim 3.5: whether any family can depend on its own seed
block, for example through a collision between instances of different families, or through the
Herbrand variable s′. (2) Lemma 3.4: the PV formalization with the seed as a free parameter, and the
advice and time budget at k = 3. (3) Section 3.2: that every rWPHP axiom used by the hypothetical proof is
replaced by a Skolem axiom that (ℕ, σ_{n,s}) satisfies, in particular for the formulation of rWPHP the
reader prefers. (4) Lemma 2.8: the io forms of Yao's and HILL's reductions.

## References

- [BKO20] J. Bydzovsky, J. Krajíček, I. C. Oliveira. Consistency of circuit lower bounds with bounded
  theories. Logical Methods in Computer Science 16(2), 2020. [verify] (statement used through other
  sources)
- [BM84] M. Blum, S. Micali. How to generate cryptographically strong sequences of pseudo-random bits. SIAM
  Journal on Computing 13(4), pp. 850–864, 1984. [verify]
- [CKKO21] M. Carmosino, V. Kabanets, A. Kolokolova, I. C. Oliveira. LEARN-uniform circuit lower bounds and
  provability in bounded arithmetic. FOCS 2021; ECCC TR21-095 (version of 7 July 2021), read at source.
  Used (printed page numbers of the ECCC version): Theorem 1.2 (p. 4); Theorem 1.5 (p. 7); §1.3 (pp. 9,
  11–12); §1.4, Open Problems 3 and 6 (p. 13); Theorems 3.2 and 3.3 (p. 20); Theorem 3.18 and its proof
  (pp. 29–30); Theorem 4.7 and its proof (p. 41).
- [CLOW26] L. Chen, J. Li, I. C. Oliveira, R. Williams [verify: author list]. A theory for probabilistic
  polynomial-time reasoning. arXiv:2602.09302, 2026 (STOC 2026 [verify]). Preprint; Definition 6.1 and
  the conservativity remark [verify].
- [Coo75] S. A. Cook. Feasibly constructive proofs and the propositional calculus. STOC 1975, pp. 83–97.
- [Gol01] O. Goldreich. Foundations of Cryptography, Volume 1: Basic Tools. Cambridge University Press,
  2001. [verify] (theorem and section numbers)
- [HILL99] J. Håstad, R. Impagliazzo, L. A. Levin, M. Luby. A pseudorandom generator from any one-way
  function. SIAM Journal on Computing 28(4), pp. 1364–1396, 1999. [verify]
- [ILW23] R. Ilango, J. Li, R. Williams. Indistinguishability obfuscation, range avoidance, and bounded
  arithmetic. STOC 2023; ECCC TR23-038. [verify]
- [Jeř04] E. Jeřábek. Dual weak pigeonhole principle, Boolean complexity, and derandomization. Annals of
  Pure and Applied Logic 129, pp. 1–37, 2004. [verify] (abstract and §4)
- [Jeř07] E. Jeřábek. On independence of variants of the weak pigeonhole principle. Journal of Logic and
  Computation 17(3), 2007. [verify] (definition of rWPHP, Theorem 3.1(iii))
- [JT26] O. Ježil, D. Tsintsilidas. Parallelism and adaptivity in Student-Teacher witnessing.
  arXiv:2602.19934v1, February 2026. Preprint; read at source: abstract item (c), footnote 1 (p. 3),
  Theorems 1.13 and 1.15 (p. 12), Theorem 6.7, Corollary 6.10.
- [KO17] J. Krajíček, I. C. Oliveira. Unprovability of circuit upper bounds in Cook's theory PV. Logical
  Methods in Computer Science 13(1:4), 2017; arXiv:1605.00263v3 (the LMCS version), read at source. Used:
  §1 (p. 2); §2, eq. (2.1), Theorem 2.1 and footnote 1 (p. 2); Corollary 2.3 (p. 3); §3, Lemma 3.1, (3.2),
  Lemma 3.2 (p. 4) and its proof (pp. 4–5); Lemma 3.3 and Theorem 4.1 (p. 5); §4 (pp. 5–6).
- [Kra04] J. Krajíček. Dual weak pigeonhole principle, pseudo-surjective functions, and provability of
  circuit lower bounds. Journal of Symbolic Logic 69(1), 2004. [verify]
- [Kra21] J. Krajíček. Small circuits and dual weak PHP in the universal theory of p-time algorithms. ACM
  Transactions on Computational Logic, 2021. [verify] (title, venue and statement)
- [KPT91] J. Krajíček, P. Pudlák, G. Takeuti. Bounded arithmetic and the polynomial hierarchy. Annals of
  Pure and Applied Logic 52, pp. 143–153, 1991. (Used as stated in [KO17].)
- [LOS21] Z. Lu, I. C. Oliveira, R. Santhanam. Pseudodeterministic algorithms and the structure of
  probabilistic time. STOC 2021. [verify] (used through [CKKO21])
- [MW18] C. Murray, R. Williams. Circuit lower bounds for nondeterministic quasi-polytime: an easy witness
  lemma for NP and NQP. STOC 2018. [verify] (Appendix A, relativization of the Santhanam–Williams
  argument)
- [Oli25] I. C. Oliveira. Meta-mathematics of computational complexity theory. SIGACT News Complexity
  Theory Column 124, 2025. [verify] (§5.1 and §6, by keyword search)
- [PS23] J. Pich, R. Santhanam. Towards P ≠ NP from Extended Frege lower bounds. arXiv:2312.08163, 2023;
  Journal of the ACM, 2026 [verify] (venue from a listing only).
- [SW14] R. Santhanam, R. Williams. On uniformity and circuit lower bounds. Computational Complexity 23,
  pp. 177–205, 2014. (Used through [KO17] and [CKKO21].)
