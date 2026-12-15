# Randomized AND decision trees for PromiseFind1

Draft of 14 December 2026.

**Status.** Two independent automated reviews checked the underlying proof before this
write-up. The note has had no peer review or machine verification. Its priority is
unconfirmed. We welcome scrutiny of the argument and pointers to earlier work.

## Abstract

Given an n-bit string with at least half its bits set to 1, a solution of PromiseFind1
chooses the index of a 1. We give an elementary proof that every fixed solution requires
Ω(√n) randomized AND queries at error 1/3. This answers a question of Chattopadhyay,
Dahiya and Mahajan (MFCS 2023, p. 34:4). The key is that **at a single promised input,
changing any one of Ω(√n) individual zeros to a one changes the chosen index**. Each AND
query can distinguish that input from at most one of these neighbours.

## 1. The question

Write [n] = {1, …, n} and identify each input with its set X of one positions. A fixed
solution chooses f(X) ∈ X for every X with |X| ≥ ⌈n/2⌉. A positive AND query chooses a
set Q ⊆ [n] and returns 1 exactly when Q ⊆ X. The tree may choose Q adaptively.
We count each conjunction as one query, regardless of its size.

The distinction between finding *any* valid index and computing *one fixed function*
matters. Two independent uniform samples, tested by singleton queries, find a 1 with
probability at least 3/4. But the answer may depend on the samples. A pseudo-deterministic
tree must return the same designated valid index f(X) with high probability on each X.

Chattopadhyay, Dahiya and Mahajan (CDM) showed that every fixed solution is hard for
randomized AND trees or for randomized OR trees. Their colouring theorem finds Ω(∛n)
disjoint sensitive blocks, all zeros or all ones [CDM25, Theorem 7.4]. Their bound
leaves the direction unspecified. They ask whether “such solutions are always hard for
randomized ADTs” [CDM23, p. 34:4, and CDM25, pp. 13–14]. The following bound gives
the zero-to-one direction with singleton blocks.

## 2. Sensitive additions

For an integer t with 1 ≤ t ≤ n, suppose f chooses an element of each X ⊆ [n] of size at least t.
An addition j ∉ X is *sensitive* if f(X ∪ {j}) ≠ f(X). Put z = n − t.

**Theorem 1.** Some X of size at least t has at least ⌊√z⌋ sensitive additions.

**Proof.** Let a be the maximum number of sensitive additions at any such X.
We prove z < (a + 1)². Write Z = [n] ∖ X for the zero set and label it by
c(Z) = f([n] ∖ Z). On the layers |Z| ≤ z we have two properties.

1. The label c(Z) belongs to [n] ∖ Z.
2. At most a deletions of a single element from Z change its label.

Suppose z ≥ (a + 1)². We will extend the labelling one layer at a time, preserving
both properties. This is impossible at the last layer, where [n] has no available label.

**Counting disagreements.** Fix k > z and assume all smaller sets are labelled.
For a k-set Z, write Fᵢ = Z ∖ {i} for its k immediate subsets, indexed by i ∈ Z.
Let D count unordered pairs of these subsets with different labels. In each such pair
Fᵢ, Fⱼ, at least one of the two labels differs from the label of Fᵢ ∩ Fⱼ. Charge
the pair to one such change. A deletion of j from Fᵢ can be charged only by the pair
Fᵢ, Fⱼ. Property 2 therefore gives D ≤ ka.

Group the k subsets by label, with group sizes m₁, m₂, … . Let M be the largest
group size and h = k − M. Since each mᵢ ≤ M,

    ka ≥ D = (k² − ∑ᵢ mᵢ²)/2 ≥ (k² − Mk)/2 = kh/2.

Thus h ≤ 2a < k/2, since k > (a + 1)² ≥ 4a. The largest group is a strict
majority. Its label occurs at least twice because k ≥ 2. This label lies outside Z.
Indeed, each i ∈ Z could label only Fᵢ, since every other immediate subset contains i.

**Preserving the bound.** We need the majority to miss at most a subsets. Each
of the h exceptions disagrees with all k − h majority members, so D ≥ h(k − h).
If h ≥ a + 1, monotonicity of u(k − u) on [0, k/2] gives

    ka ≥ h(k − h) ≥ (a + 1)(k − a − 1),

which rearranges to k ≤ (a + 1)², a contradiction. Hence h ≤ a.

Give Z the majority label. Exactly h deletions change it. All previous bounds
remain valid because deleting an element always leads to a smaller set. We can
therefore label the entire k-th layer independently and continue up to k = n.
The resulting contradiction proves the theorem. ∎

The majority rule is familiar from reconstruction of low-sensitivity Boolean functions
[GNSTW16, §5.1]. There one recovers the values of an existing function. Here we have
only the initial layers. Counting disagreements proves that the extension itself
preserves the one-sided bound, which lets us keep going until no label is possible.

## 3. The AND-query lower bound

**Theorem 2.** Let n ≥ 1 and fix any solution f of PromiseFind1. Suppose a randomized
positive AND decision tree outputs f(X) with probability at least 1 − ε on each promised
input X, where 0 ≤ ε < 1/2. On some promised input its expected number of queries is at least

    (1 − 2ε) ⌊√⌊n/2⌋⌋.

The same bound holds for worst-case depth and for pseudo-deterministic trees with
canonical output f.

**Proof.** Apply Theorem 1 with t = ⌈n/2⌉. Fix the resulting X and let J be its set
of sensitive additions. For each j ∈ J, run the tree on X and X ∪ {j} using the same
random tape. Both inputs lie in the promise. With probability at least 1 − 2ε both
runs are correct, so their outputs differ. On that event there must be a first query
whose answers differ, because the runs follow the same path until then.

An AND query Q has different answers on these two inputs exactly when Q ∖ X = {j}.
Consequently, along the run on X each query can distinguish at most one j ∈ J.
Let Iⱼ indicate that some query on this path distinguishes j. For each random tape
the path length is at least the sum of Iⱼ over j ∈ J. Taking expectations
gives at least (1 − 2ε)|J| queries, as required. ∎

At error 1/3 the query argument is the singleton case of [CDM25, Theorem 6.1].
The shared random tape makes the expected cost at X explicit. For OR queries the
same counting step fails, since a single disjunction over [n] ∖ X distinguishes X
from all the neighbours at once.

**Relation to sensitivity.** Goldwasser, Impagliazzo, Pitassi and Santhanam ask for
*linear* single-bit sensitivity at an input with a constant fraction of ones for
every proper colouring, meaning a choice function on all nonempty subsets of [n]
[GIPS21, Conjecture 16]. Theorem 1 gives a square-root bound in one direction.
A [companion draft](gips_conj16_refutation.md) proposes a counterexample to
the linear bound for single-bit sensitivity.

## References

- **[CDM23]** Arkadev Chattopadhyay, Yogesh Dahiya and Meena Mahajan.
  [Query Complexity of Search Problems](https://drops.dagstuhl.de/storage/00lipics/lipics-vol272-mfcs2023/LIPIcs.MFCS.2023.34/LIPIcs.MFCS.2023.34.pdf#page=4).
  MFCS 2023, LIPIcs 272, article 34. Question on p. 34:4.
- **[CDM25]** Arkadev Chattopadhyay, Yogesh Dahiya and Meena Mahajan.
  [Pseudo-Deterministic Query Complexity of Search Problems](https://doi.org/10.1007/s00037-025-00266-7).
  *computational complexity* 34, article 20 (2025). Introduction, pp. 13–14,
  §6.1, Theorem 6.1, and §7, Theorem 7.4.
- **[GIPS21]** Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi and Rahul Santhanam.
  [On the Pseudo-Deterministic Query Complexity of NP Search Problems](https://www.ias.edu/sites/default/files/GoldwasserImPiSa_PseudoDeterministic.pdf#page=12).
  CCC 2021, §5.1, Definition 13 and Conjecture 16.
- **[GNSTW16]** Parikshit Gopalan, Noam Nisan, Rocco A. Servedio, Kunal Talwar
  and Avi Wigderson. [Smooth Boolean Functions are Easy: Efficient Algorithms for Low-Sensitivity Functions](https://www.math.ias.edu/~avi/PUBLICATIONS/GopalanNSTW.pdf#page=9).
  ITCS 2016, §5.1, “Low sensitivity functions: the Majority Rule”.
