# Symmetric modular circuits for AND under arbitrary permutation groups: alternating sections, orbit closures and tight polynomial bounds


Draft of 16 December 2026, version 2.

**Status.** Draft. It has had in-house automated checking only and no external peer review. It is not
machine-checked. Each of Theorems 1–8 passed two independent in-house automated checks before this write-up: a
*fresh check*, by a reader given only a written account of the result, and an *adversarial check* that searched for
errors. The repairs they required were applied. These checks are not journal peer review.

Not every statement here has that status. Supplementary observations, remarks and computations that arose during the
checks are marked *unreviewed*: each was seen by at most one check and has not been independently re-checked. This
weaker status applies in particular to the positive-density statement in Theorem 8(c) (and its mention in the
Abstract and Section 1.2), to the linear-exponent step of Section 2.1 and the bounds that use it (Theorem 5's
$w=O((a+1)L)$, Theorem 7(a)'s exponent $O(a+1)$, and the last remark of Section 5.4), to Remark 5.2, and to every item
listed as unreviewed in Section 12.

Small cases were checked by computation: exhaustive correctness and symmetry certificates for the constructions at
small sizes (for example all $2^{17}$ inputs of the quadratic AGL(1,17) circuit), brute-force computation of the
collapse parameters of Section 7 for 39 groups of degree at most 8, and orbit computations for the sharpness examples.
Version 2 applies the corrections from two further automated readings of version 1 of this write-up; no expert has
read it. An outside expert should read it before any result here is claimed. Priority is unconfirmed, and the
literature searches were limited.

Citations marked [verify] were not confirmed at source. Theorem numbers for [Pag26] and [KS26] are those of the LIPIcs
proceedings versions; the arXiv versions number differently (a concordance is in the References).

## Abstract

Pago (ICALP 2026) proved that $\mathrm{Sym}_n$-symmetric $\mathrm{MOD}_m$ circuits for $\mathrm{AND}_n$ need size
$2^{\Omega(n^{1/r}\log n)}$ at every depth, where $r\ge2$ is the number of distinct prime divisors of $m$, and asked
for the smallest symmetry group for which his method works. Krishan and Sarma (MFCS 2026) proved lower bounds for
constant-depth circuits symmetric under the automorphism groups of nested block trees, through torus polynomials, and
asked in their Open Problem 27 which groups $\Gamma\le S_n$ "collapse" to $S_{n'}$ with $n'=\log^{\omega(1)}n$ after
setting variables equal and setting variables to 1. We study $\Gamma$-symmetric circuits for every $\Gamma\le S_n$.
Let $a(\Gamma)$ be the largest $t\ge5$ such that the alternating group $A_t$ is a quotient of a subgroup of
$\Gamma$ (zero if none); when it is at least 5 this is Babai's *thickness*. Write $L=\log_2 n$.

1. **Inherited collapse (Theorem 1).** The largest number $c(\Gamma)$ of classes on which the stabilizer of a
   restriction induces the full symmetric group is superpolylogarithmic iff $a(\Gamma)$ is, and then
   $c/a\to1$. Quantitatively $c\ge t-\lfloor L\rfloor-1$ for every alternating section $A_t$ with
   $t!/2>\max\{|M_{24}|,n^{1+\lfloor L\rfloor}\}$. This answers the inherited-action reading of Open Problem 27.
2. **A depth-independent lower bound (Theorem 2).** Every $\Gamma$-symmetric $\mathrm{MOD}_m$ circuit for
   $\mathrm{AND}_n$ has size $2^{\Omega_m(b^{1/r}\log b)}$, with $b=c(\Gamma)$, whenever $b>8$ and $b\ge m$. Examples: $A_n$-symmetric circuits;
   Pago's tree lower bound without his hypotheses $k_i>8$ and constant height.
3. **A quasipolynomial criterion (Theorem 3).** The minimum size $C_m(\Gamma)$ of a $\Gamma$-symmetric circuit for
   $\mathrm{AND}_n$ is $2^{(\log n)^{O(1)}}$ iff $a(\Gamma)\le(\log n)^{O(1)}$. In fact
   $\log C_m(\Gamma)\le O_m(\log^2n+a^{1/r}\log(a+2))$, matching Theorem 2 when $a^{1/r}\log(a+2)\gg\log^2n$.
4. **Orbit closures (Theorem 4).** Groups with the same orbits on the power set have the same alternating sections
   $A_t$, $t\ge10$; the threshold is sharp ($\mathrm{PGL}_2(8)$ on 9 points).
5. **Universal readings (Theorems 5 and 6).** If one restriction makes *every* $\Gamma$-invariant multilinear
   polynomial symmetric in $b$ live variables, then $b\le\max\{100L^2,a+12L\}$. For invariants of degree at most
   $d$ with coefficients in a group of unbounded exponent (for example $\mathbb Z$ or the torus), $b=O(a+L^2)$ once
   $d\ge\lceil L^2\rceil$. The bounded-degree statement fails in prime characteristic and at degree at most 3.
6. **Polynomial scale (Theorems 7 and 8).** $C_m(\Gamma)\le n^{f(a)}$, so bounded thickness gives polynomial size.
   For $\mathrm{AGL}(1,p)$ with $p>m$ prime, $p(p-1)\le C_m\le O(p^2\log p)$, and $C_m=\Theta(p^2)$ on an infinite
   family of primes; that this holds on a set of primes of positive density is shown in Section 9.4 but is
   *unreviewed* (not independently re-checked). The worst solvable symmetry, over all solvable subgroups including
   intransitive ones, satisfies $\Omega(n^2)\le\max_{\Gamma\text{ solvable}}C_m(\Gamma)\le O_m(n^2\log n)$.

**Scope.** These results concern circuits with *prescribed symmetry*: symmetric constant-depth or unbounded-depth
modular circuits. They are not a route to one-way functions, to lower bounds for unrestricted ACC⁰ or CC⁰ circuits,
or to P ≠ NP. The Constant Degree Hypothesis and the question whether $\mathrm{AND}_n$ has small CC⁰ circuits remain
open. Section 10.3 states what would be needed to move from symmetric to general circuits.

**Novelty.** Each theorem is a new statement built with known techniques, as far as our limited searches found.
The methods come from permutation-group theory and graph-isomorphism algorithms (Maróti's classification of large
primitive groups, the Babai–Cameron–Pálfy order bound, Luks's orbit-and-block recursion, Seress's list of
orbit-equivalent primitive groups, Pálfy–Wolf, the structure of solvable linear groups) and from Pago's and
Krishan–Sarma's own papers. Section 1.3 credits each ingredient.

## 1. Introduction

### 1.1 Background

A $\mathrm{MOD}_m$ gate with residue set $R\subseteq\mathbb Z_m$ outputs 1 iff the sum of its inputs modulo $m$
lies in $R$. Constant-depth circuits of such gates form CC⁰[$m$]. Whether $\mathrm{AND}_n$ has polynomial-size CC⁰
circuits is open when $m$ has at least two distinct prime divisors [BST90, verify]. Symmetry offers a restricted
setting where lower bounds are provable. A circuit is *$\Gamma$-symmetric* if every permutation of the inputs in
$\Gamma$ extends to an automorphism of the circuit. For $\Gamma=\mathrm{Sym}_n$, Pago [Pag26, Theorem 1] proved
the optimal bound $2^{\Theta(n^{1/r}\log n)}$ at every depth. For automorphism groups of nested block trees both
Pago [Pag26, Theorems 2 and 24] and Krishan and Sarma [KS26, Theorem 20] gave lower bounds; the latter through
symmetric torus polynomials. Both papers ask how far the symmetry can be weakened:

- [KS26, Open Problem 27, p. 62:13; Open Problem 1 in arXiv:2607.10236], verbatim: "Describe subgroups Γ ≤ Sn such that under the following
  restrictions: setting variables equal to each other, setting variables as 1, the group collapses to Sn′ for some
  n′ = log^ω(1)(n)."
- [Pag26, §1, open question 2, p. 187:4], verbatim: "What is the smallest possible symmetry group for which our
  method works? Do lower bounds for symmetric circuits inform the search for general (non-symmetric) lower bounds?
  For example, can every non-symmetric CC0-circuit for AND_n be symmetrized at only a small cost?"

This draft answers several precise readings of these questions for arbitrary $\Gamma\le S_n$, and gives tight
polynomial bounds for some groups of small thickness.

### 1.2 Summary of the answers

- *Which groups force superquasipolynomial size at unbounded depth?* Exactly those of superpolylogarithmic thickness
  (Theorems 2 and 3). Where $a^{1/r}\log a\gg\log^2n$ the restriction argument attains the optimal exponent.
- *Which groups collapse in the sense of Open Problem 27?* For the inherited reading, its closure variant and the
  universal reading over invariant polynomials of unbounded degree, or of degree at least about $L^2$ with
  coefficients of unbounded exponent (for example integer or torus coefficients): again exactly superpolylogarithmic thickness (Theorems 1, 4, 5, 6). The reading in which one
  particular circuit or polynomial happens to be symmetric remains open.
- *What happens at small thickness?* Polynomial size (Theorem 7). The exponent is not constant across groups of
  thickness zero: 1 for the trivial group, 2 for $\mathrm{AGL}(1,p)$ on an infinite family of primes (on a
  positive-density set of primes by an argument that is unreviewed, Section 9.4), and the
  worst solvable group lies between $n^2$ and $n^2\log n$ (Theorem 8).

### 1.3 What is new and what is not

Every theorem is labelled **new statement, known technique**: we found no published statement of it, and its
methods are known. The searches were limited (Pago, Krishan–Sarma, Anderson–Dawar, Dawar–Wilsenach,
Kawałek–Weiß at abstract level, and generic queries), so priority is open. The ingredients:

- **Maróti's theorem** [Mar02, Theorem 1.1] on large primitive groups (Theorems 1, 3, 5, 6). Its use for the
  restriction lower bound and for symmetric-circuit upper bounds appears to be a first use in this setting; general
  symmetric-circuit work has not been fully checked for earlier use.
- **Order bounds for primitive groups without large alternating sections**: Babai–Cameron–Pálfy [BCP82, verify]
  with an unspecified exponent; the linear-exponent form from Burness–Shalev [BS22, Theorem 2.5], which replaces the
  exponent that Babai attributes to unpublished work of Pyber [Bab18, Theorem 4.2]; Pálfy–Wolf for solvable groups
  [PW82, verify]; Dixon's bound for solvable permutation groups [Dix67, verify].
- **Luks's orbit-by-orbit, maximal-block recursion** [Luk82, verify; described in Bab18, §5]. In the circuit
  version costs *add* over the recursion, whereas Luks's descent to a subgroup costs a multiplicative index.
- **Orbit-equivalence of permutation groups**: Siemons–Wagner [SW85] and Siemons [Sie82, verify] on common blocks,
  and Seress's list of orbit-equivalent primitive pairs [Ser97, verify; as stated in HMPW15, Theorem 2.4]. The proof
  strategy of Theorem 4 is that of Ponomarenko–Skresanov–Vasil'ev [PSV25] for tuple closures.
- **Structure of solvable primitive linear groups** in the form of You–Yang [YY25, Theorem 2.2(4),(7), Lemma 2.3],
  restating Manz–Wolf [MW93, verify]; the standard imprimitive embedding $L\le J\wr Q$, proved inline in
  Section 9.3.
- **Finite-field Fourier analysis with the Frobenius map** (cyclic-code duality, [LDL17, Theorem 4]) for the
  quadratic $\mathrm{AGL}(1,p)$ construction of Section 9.3. We found no prior use in symmetric circuits.
- **Pago's own tools**: the restriction in his proof of Lemma 6(2) [Pag26, p. 187:20], rigidification
  [Pag26, Lemma 25], the per-arity bound [Pag26, Corollary 11], the symmetric AND gadget [Pag26, Theorem 20,
  crediting IKK, verify], and the periodicity strategy of his Lemmas 9 and 12 at support size one.
- **Krishan–Sarma's conversion** of symmetric circuits into symmetric torus polynomials
  [KS26, Lemmas 13 and 16], and the degree bound for symmetric torus polynomials that they use
  [KS26, Theorem 9], which they credit to Krishan and Vishwanathan [KV26, Theorem 7].
- **Babai's group theorem** [Bab16, Theorem 8.5.1] from the graph-isomorphism paper treats the key group
  mechanism of Theorem 1 at a smaller threshold. We use it only in a conditional remark (Section 10.2), because the
  refereed status of that theorem in the form we need is unresolved.

## 2. Model and notation

Logarithms are base two and $L=\log_2 n$. For a sequence $x_n$, "$x_n=(\log n)^{\omega(1)}$" means that for every
$K$, $x_n\ge(\log n)^K$ for all large $n$, along whatever infinite set of lengths is under consideration;
"$x_n\le(\log n)^{O(1)}$" means some fixed exponent works for all large $n$.

### 2.1 Groups

A **section** of a group is a quotient of a subgroup; a section of a section is a section. For $\Gamma\le S_n$ let
$a(\Gamma)$ be the largest $t\ge5$ such that $A_t$ is a section of $\Gamma$, or $0$ if there is none. Babai's
**thickness** $\theta(\Gamma)$ is the largest $t$ with $A_t$ involved in $\Gamma$ as a quotient of a subgroup
[Bab18, Definition 4.1]; so $a=\theta$ when $\theta\ge5$, and $\theta\le\max\{4,a\}$ always.

**Lemma 2.1 (sections).** Let $S$ be a simple group and $G$ a finite group.
(a) If $N\trianglelefteq G$ and $S$ is a section of $G$, then $S$ is a section of $N$ or of $G/N$.
(b) If $G$ is a subgroup of a finite direct product and $S$ is a section of $G$, then $S$ is a section of some
projection of $G$.
(c) Let $G$ be a permutation group. If $G$ is intransitive, $S$ is a section of $G$ iff it is a section of the
action of $G$ on some orbit. If $G$ is transitive with an invariant partition into blocks, $S$ is a section of $G$
iff it is a section of the action on the blocks or of the action of the setwise stabilizer of some block on that
block.

*Proof.* (a) Take $U\le G$ and a surjection $U\to S$ with kernel $K$. The image of $U\cap N$ is normal in $S$. If
it is $S$, then $S$ is a quotient of $U\cap N\le N$. Otherwise $U\cap N\le K$, so $U\to S$ factors through
$U/(U\cap N)\cong UN/N\le G/N$. (b) Apply (a) with $N$ the kernel of one projection and induct on the number of
factors. (c) The constituents named are sections of $G$, which gives "if". For "only if", in the intransitive
case $G$ embeds in the product of its orbit actions, so (b) applies. In the block case let $K_0$ be the kernel of
the action on blocks; by (a) the section comes from $G/K_0$ (the block action) or from $K_0$. In the latter case
$K_0$ embeds in the product over blocks $\Delta$ of its actions $K_0^\Delta$, each contained in the action of the
setwise stabilizer of $\Delta$ on $\Delta$, and (b) applies. $\square$

Iterating (c) along orbits and maximal block systems, every alternating section $A_t$, $t\ge5$, of $\Gamma$ is a
section of some **primitive constituent**: a primitive group of degree $N\le n$ that is a section of $\Gamma$.

**Theorem 2.2 (Maróti [Mar02, Theorem 1.1, author version p. 2]).** Let $P$ be a primitive permutation group of
degree $N$. Then one of the following holds.
(i) There are integers $u\ge2$, $1\le k<u$ and $\tau\ge1$ with $A_u^\tau\le P\le S_u\wr S_\tau$, where $P$ acts
in product action on $\tau$-tuples of $k$-subsets of a $u$-set, and $N=\binom uk^\tau$.
(ii) $P$ is a Mathieu group $M_{11},M_{12},M_{23}$ or $M_{24}$ in its 4-transitive action.
(iii) $|P|<N^{1+\lfloor\log_2N\rfloor}$.

Maróti's case (iii) is the sharper bound $|P|<N\prod_{i=0}^{\lfloor\log_2N\rfloor-1}(N-2^i)$; we use only the
displayed consequence. Replacing $k$-sets by complements we may take $k\le u/2$. Then $\binom uk\ge2^k$, so $k\le\log_2N$ and
$\tau\le\log_2N$. Since $|M_{24}|<2.5\cdot10^8<24!$, if $|P|>\max\{|M_{24}|,N^{1+\lfloor\log_2N\rfloor}\}$ then
case (i) holds. Maróti notes that the bound in (iii) is attained by $\mathrm{AGL}(t,2)$ on $2^t$ points.

**Order bounds (published status as stated).**
- (BCP) Babai, Cameron and Pálfy [BCP82, verify] proved that a primitive group of degree $N$ all of whose
  composition factors embed in $S_s$ has order at most $N^{f(s)}$ for some function $f$. That class excludes, for
  example, $\mathrm{PSL}_2(q)$ for large $q$, whose alternating sections are bounded. The form we use, *a primitive
  group of degree $N$ with no section $A_t$ for $t>s$ has order at most $N^{f(s)}$*, is a later extension that relies
  on the classification of finite simple groups; it is stated in BabH (Theorem 6.3 and its "more generally" clause,
  p. 66, checked), and it also follows from the Liebeck–Shalev base bound [LS99, verify] in the form quoted by
  Burness–Shalev [BS22] (next item), whose class is defined by excluding $A_d$ as a section.
- (Linear exponent) [BS22, Theorem 2.5] (checked at source in the accepted manuscript; the linear function is quoted
  there from Liebeck–Shalev [LS99, verify]) gives a linear function $g$ such that every finite primitive group with
  no section $A_d$ has a base of size at most $g(d)$. A group with a base of size $\beta_0$ has order at most
  $N^{\beta_0}$. A primitive section $P$ of $\Gamma$ has no section $A_t$ for $t>\max\{4,a(\Gamma)\}$, so it lies in
  this class with $d=\max\{6,a+1\}$, and $|P|\le N^{O(a+1)}$. *The last step (from thickness to the class used by
  Burness–Shalev) is ours and is unreviewed.* Babai states the same bound $N^{O(t)}$ with "an
  improved exponent due to Pyber [1990]", listed as unpublished [Bab18, Theorem 4.2, p. 3308].
- (Pálfy–Wolf) A solvable primitive group of degree $N$ has order at most $N^{3.24399\ldots}$ [PW82, verify; as
  stated in BabN, Theorem 11.21, and BabH, p. 66, both checked].

### 2.2 Pago's symmetric $\mathrm{MOD}_m^R$ circuits

We use the model of [Pag26, §2.2, pp. 187:6–7], checked at source. Fix $m\ge2$ and let $r$ be the number of its
distinct prime divisors. A **circuit** is a directed acyclic multigraph with a single designated root (the output).
Vertices without incoming edges are input gates, with exactly one input gate per variable; there are no constant
gates. Every other vertex is a gate $\mathrm{MOD}_m^R$ with its own $R\subseteq\mathbb Z_m$, which outputs 1 iff the
sum of its inputs, counted with wire multiplicity, lies in $R$ modulo $m$. Fan-in is arbitrary. **Size** is
$|V|+|E|$, the number of gates plus the number of wires counted with multiplicity. For $\Gamma\le S_n$ a circuit on
$n$ inputs is **$\Gamma$-symmetric** if every $\pi\in\Gamma$ extends to an automorphism of the multigraph that maps
input $x_i$ to $x_{\pi(i)}$ and preserves residue sets and wire multiplicities. Pago's definition does not require
that the automorphism fix the root, and it requires no coherent choice of extensions (no homomorphism
$\Gamma\to\mathrm{Aut}$). Depth is unrestricted unless stated. Circuits are nonuniform.

We write $C_m(\Gamma)$ for the minimum size of a $\Gamma$-symmetric circuit computing $\mathrm{AND}_n$. Every upper
bound construction below fixes the root anyway: unused gates are omitted, so the root is the unique sink.

Elementary gadgets, for $m\ge3$: a gate with $R=\{2\}$ on two inputs computes their AND; a gate with $R=\{0\}$ on one
input negates it; a gate with $R=\{j\}$ on $j$ inputs, $1\le j<m$, computes their AND. A gate with $R=\{s\bmod m\}$ reading
$s$ wires that all carry the same bit returns that bit iff $m\nmid s$.

**Results of Pago used here** (all checked at source):
- [Pag26, Theorem 1, p. 187:2; Theorem 1.1 in the arXiv version], verbatim: "Fix an integer m≥6 with at least r≥2 distinct prime divisors. For every
  family of Sym_n-symmetric MOD_m-circuits (C_n)_{n∈N} computing the Boolean function AND_n, the circuit size is at
  least |C_n| ≥ 2^{Ω(n^{1/r}·log n)}. There exists a family of CC2[m]-circuits that achieves this bound."
- [Pag26, Corollary 11, p. 187:9; Corollary 3.2 in the arXiv version]: for rigid $\mathrm{Sym}_n$-symmetric
  circuits and $m>3$, if $C_n$ computes $\mathrm{AND}_n$ for an $n>8$ then
  $|V(C_n)|\ge\binom{n}{\lfloor(n/m)^{1/r}\rfloor}$. We write the lower index rounded down; this can only weaken the
  bound. Theorem 10 there is stated "for all
  $n$", but the proof of Lemma 12 fixes $n$, so the bound holds arity by arity.
- [Pag26, Lemma 25 (Rigidification), p. 187:17; Lemma A.1 in the arXiv version]: every $\Gamma$-symmetric circuit $C$ can be replaced by a rigid
  $\Gamma$-symmetric circuit $C'$ computing the same function with $|C'|\le|C|$, by merging gates.
- [Pag26, Theorem 20, p. 187:13, crediting IKK, Proposition 3.1, verify]: for every $j$ there is a
  $\mathrm{Sym}_j$-symmetric depth-2 circuit with $2^{O(j^{1/r}\log j)}$ gates computing $\mathrm{AND}_j$. Reducing
  each wire multiplicity to its representative in $\{1,\dots,m\}$ keeps every automorphism and the function, and
  bounds the wires by $m$ times the square of the gate count. So the size, wires included, is $2^{O_m(F(j))}$ where
  $$F(x)=x^{1/r}\log_2(x+2).$$
- [Pag26, Theorem 2, p. 187:3; Theorem 1.2 in the arXiv version] (lower bound $2^{\Omega(k_{\max}^{1/r}\log k_{\max})}$ for automorphism groups of
  nested block trees of constant height with every branching $k_i(n)>8$) and [Pag26, Theorem 24, p. 187:14] (the
  matching recursive construction).

### 2.3 The Krishan–Sarma setting

Krishan and Sarma [KS26] (checked at source) work with $\Gamma$-symmetric layered modular circuits of constant depth
$h$ [KS26, Definition 6]. Their Lemmas 13 and 16 [KS26, pp. 62:8–62:9] convert such a circuit of size $s$ computing a
Boolean function into a $\Gamma$-symmetric real polynomial that approximates it in the torus $\mathbb R/\mathbb Z$
with error at most $1/(20n)$ and degree at most $(\log n\cdot\log s)^{O(h)}$ (take $e=\lceil\log(10n)\rceil$ in
Lemma 13). Symmetry of polynomials is syntactic [KS26, Definition 8]. Their Theorem 9, which they credit to Krishan and
Vishwanathan [KV26, Theorem 7], states that a symmetric torus
polynomial approximating $\mathrm{AND}_b$ with error at most $1/(20b)$ has degree $\tilde\Omega(\sqrt b)$. Their
Theorem 20 (Theorem 3.1 in the arXiv version) applies this to the automorphism group of a regular nested block tree [KS26, Definition 19]; its proof
(p. 62:10) reads "set all variables that occur outside this node to 1. After applying this partial restriction, we
notice that the group Γ^k_n collapses to the symmetric group S_k". The paragraph before Open Problem 27 says the
technique "works for any subgroup Γ ≤ Sn which simplifies to a large enough copy of the symmetric group under two
restrictions". Their Lemma 18 uses layered circuits with one modulus per layer; we use only gate symmetries that
preserve the circuit operations, as their conversion requires.

### 2.4 Restrictions and the readings of Open Problem 27

A **restriction** is a family $\mathcal B=(B_1,\dots,B_b)$ of disjoint nonempty subsets of $[n]$. Identify the inputs
in $B_i$ to a live variable $y_i$ and set all other inputs to 1. Write $U_I=\bigcup_{i\in I}B_i$ for
$I\subseteq[b]$; at the Boolean input $y$ the set of coordinates equal to zero is $U_{\{i:y_i=0\}}$. Open Problem 27
gives no formal definition of "collapse". We consider the following readings. The interpretations are ours.

- **(R1) Inherited.** $c(\Gamma)$ is the largest $b$ for which some restriction has the property that the setwise
  stabilizer of the family $\{B_1,\dots,B_b\}$ in $\Gamma$ (permutations of the sets allowed) induces all of $S_b$
  on it. These permutations may move the coordinates set to one among themselves. We use the setwise rather than
  the pointwise stabilizer of the coordinates set to one because permuting them among themselves leaves the
  restricted circuit or polynomial unchanged (Lemma 4.1, Corollary 3.1); with pointwise stabilizers $A_n$ would induce
  only $A_{n'}$ on singleton classes (compare the parity fix in Theorem 1(b)). A sequence of such restrictions
  composes to one of this form. This is the action used in the proof of [KS26, Theorem 20]. Given a family with $b'$
  classes, discarding classes (setting them to one) gives $b\le b'$ classes with the same property, since the
  setwise stabilizer in $S_{b'}$ of a $b$-subset induces $S_b$ on it.
- **(R2) Closure.** Let $\bar\Gamma$ be the group of all $\pi\in S_n$ that preserve every $\Gamma$-orbit on the power
  set $2^{[n]}$. A $\Gamma$-invariant multilinear polynomial is a combination of orbit sums of monomials, hence
  $\bar\Gamma$-invariant. The closure reading uses $c(\bar\Gamma)\ge c(\Gamma)$. The closure can be strictly
  larger: $\bar A_n=S_n$; a computation (unreviewed) gives $\bar C_n=D_n$ for $n=3,4,5$ and $\bar C_n=C_n$ for $n=6,7$.
- **(R3) Universal, unbounded degree.** $u(\Gamma)$ is the largest $b$ for which one restriction makes the restriction
  of *every* $\Gamma$-invariant multilinear polynomial (over a fixed nonzero commutative ring) a symmetric Boolean
  function of $y$. Lemma 7.1 shows this does not depend on the ring. The formal variant $f_R(\Gamma)$ asks for
  symmetry as a formal polynomial in $y$ over the ring $R$ before Boolean multilinearization.
- **(R4) Universal, bounded degree.** $u_d(\Gamma;A)$ asks this only for invariant polynomials of degree at most $d$
  with coefficients in an abelian group $A$ (Section 7.3). The torus route of [KS26] produces polynomials of
  polylogarithmic degree, so this is the universal reading closest to that route.
- **(A) Accidental.** One particular circuit or polynomial happens to be symmetric after restriction. This depends on
  the circuit, not on $\Gamma$ alone. It is **open**. No statement about $\Gamma$ alone can bound it: for trivial
  $\Gamma$, a single AND gate is fully symmetric.

We show in Section 7 that $c(\Gamma)\le c(\bar\Gamma)\le f_R(\Gamma)\le u(\Gamma)\le u_d(\Gamma;A)$ for every ring
$R$ and every coefficient group $A$.

## 3. Inherited collapse

**Theorem 1.** Let $\Gamma\le S_n$.
(a) If $c(\Gamma)\ge5$ then $a(\Gamma)\ge c(\Gamma)$.
(b) If $A_t$, $t\ge5$, is a section of $\Gamma$ and
$$t!/2>\max\{|M_{24}|,\,n^{1+\lfloor\log_2n\rfloor}\},\qquad\text{then}\qquad c(\Gamma)\ge t-\lfloor\log_2n\rfloor-1.
\tag{3.1}$$
(c) For every sequence $\Gamma_n\le S_n$, and along any infinite set of lengths, $c(\Gamma_n)=(\log n)^{\omega(1)}$ iff
$a(\Gamma_n)=(\log n)^{\omega(1)}$; in that regime $c/a\to1$.

*Label:* new statement, known technique. *Method provenance:* import of Maróti's classification of large
primitive groups into circuit symmetry; Lemma 2.1 is standard.

*Proof of (a).* Take the stabilizer $H$ of a family inducing $S_c$; the preimage in $H$ of $A_c$ maps onto $A_c$.

*Proof of (b).* **Reduction to a primitive action.** Each step below decreases the degree, keeps $A_t$ as a section
(Lemma 2.1, using simplicity of $A_t$), and cannot increase $c$.
- If $\Gamma$ is intransitive, pass to an orbit action with the section. A collapse there lifts to $\Gamma$ by setting
  the inputs outside the orbit to one: elements of $\Gamma$ stabilize the orbit, so the stabilizer images agree.
- If $\Gamma$ is transitive and imprimitive, take a nontrivial invariant block system. If the section comes from the
  action on blocks, a collapse there lifts by replacing each class of blocks by its union; every required
  permutation has a preimage, so no splitting of the quotient is needed. If it comes from the kernel $K_0$, pass to
  some $K_0^\Delta$ as in Lemma 2.1(c); a collapse for $K_0^\Delta$ lifts to $K_0\le\Gamma$ by setting all inputs
  outside $\Delta$ to one, since $K_0$ fixes $\Delta$ setwise. (The parameter $c$ is monotone under passing to
  subgroups, since a smaller stabilizer inducing $S_b$ is still a subgroup of the larger one.)

We reach a primitive group $P$ of degree $N\le n$ with $A_t$ a section, $c(P)\le c(\Gamma)$ and $|P|\ge t!/2$.

**The product action.** By (3.1) and $N\le n$, Theorem 2.2 gives case (i): $A_u^\tau\le P\le S_u\wr S_\tau$ on
$\tau$-tuples of $k$-subsets, $1\le k\le u/2$, $N=\binom uk^\tau$, and $k,\tau\le\lfloor\log_2n\rfloor$. Apply
Lemma 2.1(a) to $S_u\wr S_\tau$ with normal subgroup $S_u^\tau$. A section of $S_\tau$ has order at most
$\tau!\le n^{\lfloor\log_2 n\rfloor}<t!/2$, so $A_t$ is a section of $S_u^\tau$, hence of $S_u$ by Lemma 2.1(b), and
$u\ge t$ because $(t-1)!<t!/2$.

**The collapse.** Fix the last $\tau-1$ coordinates of the tuples, fix a $(k-1)$-set $F$ of letters, and reserve two
further letters outside $F$. Keep the tuples whose first coordinate is $F\cup\{i\}$ with $i$ outside $F$ and the
reserved pair; these are $u-k-1$ singleton classes, and all other inputs are set to one. Any permutation of the
eligible letters extends to an even permutation of $[u]$ fixing $F$ pointwise, by composing with the transposition of
the reserved pair if needed. Acting in the first factor of $A_u^\tau\le P$, it permutes the kept tuples as required
and stabilizes the family. So $c(P)\ge u-k-1\ge t-\lfloor\log_2n\rfloor-1$. $\square$

Both reserved letters are needed when $|F|\le1$: a computation (unreviewed) shows that $A_7$ on 2-subsets with one
reserved letter induces only $A_5$ on the 5 kept tuples. *Supplementary observation, unreviewed (checked by brute
force on $A_7$):* when
$k\ge3$, use the setwise stabilizer of $F$ and fix parity by an odd permutation inside $F$; no reserved pair is then
needed and $c\ge u-k+1$.

*Proof of (c).* If $a$ is superpolylogarithmic then $\log_2(a!/2)\ge a-2$ eventually exceeds both
$(1+\lfloor L\rfloor)L$ and $\log_2|M_{24}|$, so (b) with $t=a$ gives $c\ge a-L-1$, and $c\le a$ by (a). Conversely
(a) gives $a\ge c$. $\square$

*Range.* Hypothesis (3.1) amounts to $t\log t\gtrsim L^2$, so (b) covers only $t\gtrsim L^2/\log L$. This affects the
quantitative statements, not (c). Section 10.2 records a conditional extension to $t\ge\max\{9,2\log_2n\}$.

**Corollary 3.1 (circuit consequence in the Krishan–Sarma model).** Fix a depth $h$. Every $\Gamma$-symmetric circuit
of depth $h$ and size $s$ in the setting of Section 2.3 computing $\mathrm{AND}_n$ satisfies
$(\log n\cdot\log s)^{O(h)}\ge\tilde\Omega(\sqrt{c(\Gamma)})$. With size counting the $n$ input gates (our choice of
measure), $s\ge n$ and
$$s\ge2^{\tilde\Omega(c(\Gamma)^{1/O(h)})}.$$
This contains [KS26, Theorem 20], where $c$ is at least the maximum branching.

*Proof.* Let $P$ be the $\Gamma$-symmetric torus polynomial of Section 2.3. Substitute a restriction with $b=c(\Gamma)$
classes. For $\sigma\in S_b$ choose $g$ in the stabilizer inducing $\sigma$; the substitution satisfies
$x(\sigma y)=g\cdot x(y)$, because $g$ maps $B_i$ onto $B_{\sigma(i)}$ and the coordinates set to one among
themselves. So $P(x(\sigma y))=P(x(y))$ as polynomials. Boolean multilinearization is equivariant and does not raise
degree, so it yields a syntactically symmetric polynomial approximating $\mathrm{AND}_b$ with error
$1/(20n)\le1/(20b)$. The degree bound [KS26, Theorem 9; due to KV26, Theorem 7] gives
$(\log n\cdot\log s)^{O(h)}\ge\tilde\Omega(\sqrt b)$. Since $s\ge n$, $\log n\cdot\log s\le(\log s)^2$, so
$(\log s)^{O(h)}\ge\tilde\Omega(\sqrt b)$, which is the displayed bound; the conclusion that $s$ is superpolynomial when $c$ is superpolylogarithmic does not
depend on the size measure. For the tree groups of [KS26, Theorem 20], a node of maximum branching $b$ lets every
permutation of its children act; keeping the leaves below it and identifying each child's leaves gives $S_b$
directly. $\square$

In Pago's model, Theorem 2 below gives a stronger, depth-independent bound.

## 4. The restriction lemma and a depth-independent lower bound

**Lemma 4.1 (restriction).** Let $C$ be a $\Gamma$-symmetric circuit in Pago's model computing $\mathrm{AND}_n$. Let
$\mathcal B=(B_1,\dots,B_b)$ be a restriction, $H\le\Gamma$ the setwise stabilizer of the family, and $\bar H\le S_b$
the group it induces on the classes. Setting the inputs outside $\bigcup B_i$ to one and identifying the inputs in
each class gives an $\bar H$-symmetric circuit $C'$ on $b$ inputs computing $\mathrm{AND}_b$ with $|C'|\le|C|$.

*Proof.* Mark every vertex reachable from a live input, including the live inputs. Unmarked vertices compute constants
independent of the live inputs; evaluate them in topological order. For a marked gate $g$ let $w_g$ be the number of
incoming wires, with multiplicity, from unmarked vertices whose value is one. Delete the unmarked vertices and their
wires, and replace $R_g$ by $R'_g=\{v\in\mathbb Z_m:v+w_g\in R_g\}$. Every marked gate keeps a marked predecessor, so
no gate becomes a source and no constant gates arise. The root is marked because $\mathrm{AND}_n$ depends on the live
inputs. Identify the input gates within each class, keeping all wires and adding multiplicities of coincident wires;
identifying sources creates no cycle. The result has one input per class, size at most $|C|$, and computes
$\mathrm{AND}_b$ because each class is nonempty and the other inputs are one.

For a class permutation induced by $h\in H$, take an automorphism $\sigma$ of $C$ extending $h$. It maps live inputs
to live inputs, so it preserves the marked set. By induction in topological order it preserves the constants on
unmarked vertices, so $w_{\sigma g}=w_g$ and $R'_{\sigma g}=R'_g$. It maps the inputs of class $i$ onto those of
class $\bar h(i)$, so summed multiplicities from each class to each gate are preserved. Hence $\sigma$ descends to an
automorphism of $C'$ inducing $\bar h$. Pago's definition needs one extension per permutation, so this suffices.
$\square$

This restriction is in Pago's proof of his Lemma 6(2) [Pag26, p. 187:20] for trees, where it transfers supports
rather than the function, and a polynomial version is in the proof of [KS26, Theorem 20].

**Theorem 2.** Let $m$ have $r\ge2$ distinct prime divisors.
(a) If $\Gamma\le S_n$ has an inherited collapse to $b$ classes with $b>8$ and $b\ge m$, every $\Gamma$-symmetric
circuit computing $\mathrm{AND}_n$ has at least $\binom{b}{\lfloor(b/m)^{1/r}\rfloor}$ gates, so size $2^{\Omega_m(b^{1/r}\log b)}$.
(b) In particular, if $A_t$ is a section of $\Gamma$ with $t!/2>\max\{24!,n^{1+\lfloor\log_2n\rfloor}\}$ (which
implies (3.1), since $24!>|M_{24}|$), then (a) holds with $b=t-\lfloor\log_2n\rfloor-1$ once $b$ is large enough.
(c) The bound is superpolynomial iff $b^{1/r}\log b=\omega(\log n)$, which holds whenever
$b=\omega((\log n/\log\log n)^r)$. For $r=2$ (for example $m=6$) the hypothesis of (b) alone forces
$t\gtrsim L^2/(2\log L)$, $b/t\to1$ and $b^{1/2}\log b=\Omega(L\sqrt{\log L})$, so the bound is
$n^{\Omega(\sqrt{\log\log n})}$ over the whole range of (b).

*Label:* new statement, known technique. *Method provenance:* standard (Pago's own restriction and lower bound);
part (b) inherits the import of Theorem 1.

*Proof.* (a) By Lemma 4.1 a $\Gamma$-symmetric circuit gives a $\mathrm{Sym}_b$-symmetric circuit for $\mathrm{AND}_b$
of no greater size. Rigidify it with [Pag26, Lemma 25] and apply [Pag26, Corollary 11] at arity $b$. This handles
arities that skip or repeat. (b) Theorem 1(b). (c) Direct computation. $\square$

**Corollary 4.2.**
1. *Alternating groups.* $A_n$ induces all permutations of the live inputs $1,\dots,n-2$, by correcting parity with the
   transposition $(n-1\ n)$ of two inputs set to one. So $A_n$-symmetric circuits for $\mathrm{AND}_n$ need size
   $2^{\Omega(n^{1/r}\log n)}$. $A_n$ is neither $S_n$ nor a tree automorphism group, so this is outside Pago's stated
   theorems.
2. *Trees.* For the automorphism group of a regular nested block tree with maximum branching $k_{\max}$, translations
   among the sibling subtrees at a node of branching $k_{\max}$ realise every permutation of its children. So the lower
   bound $2^{\Omega(k_{\max}^{1/r}\log k_{\max})}$ of [Pag26, Theorem 2] holds **without** its hypotheses that every
   $k_i(n)>8$ and that the height is constant; only $k_{\max}$ large is needed. This does not give Pago's matching
   upper bound.
3. *A separating example.* $\Gamma=S_k$ acting on 2-subsets, $n=\binom k2$: the star at one vertex gives $b=k-1$,
   since $S_k$ contains odd permutations and no parity correction is needed (for $A_k$ on 2-subsets, two reserved
   vertices give $b=k-3$), so the bound is $2^{\Omega(n^{1/(2r)}\log n)}$. This is tight (Theorem 3). A
   $\Gamma$-symmetric AND circuit that is not $S_n$-symmetric exists: add one gate per triangle feeding the root with
   wire multiplicity $m$, which contributes $0$ modulo $m$.
4. *Polynomial order.* If $|\Gamma|=n^{O(1)}$ then $b!\le|\Gamma|$ for every collapse, so $b=O(\log n/\log\log n)$ and
   the bound is $2^{o(\log n)}$. The restriction route gives nothing for groups of polynomial order.

## 5. A quasipolynomial criterion

**Theorem 3.** Let $m$ have $r\ge2$ distinct prime divisors. For every sequence $\Gamma_n\le S_n$,
$$C_m(\Gamma_n)\le2^{(\log n)^{O(1)}}\iff a(\Gamma_n)\le(\log n)^{O(1)}.\tag{5.1}$$
Quantitatively, uniformly in $\Gamma$,
$$\log_2C_m(\Gamma)\le O_m\big(\log^2n+F(a)\big),\tag{5.2}$$
and if $a!/2>\max\{24!,n^{1+\lfloor\log_2n\rfloor}\}$ then $\log_2C_m(\Gamma)\ge\Omega_m(F(a))$ for all large $n$. The
bounds match up to constants in the exponent when $F(a)\gg\log^2n$. All thresholds depend only on $m$, so (5.1) also
holds along any infinite set of lengths.

*Label:* new statement, known technique. *Method provenance:* import of Luks's recursion and of the Maróti and
Babai–Cameron–Pálfy order bounds from graph-isomorphism algorithms, first used here for symmetric-circuit upper
bounds as far as we checked; standard for the gadgets and the dynamic programming. Precedents that import
permutation-group structure into circuit complexity concern a different object, ordinary circuits for invariant
functions [BBT92, CK91, verify].

### 5.1 Symmetrization with two primes

**Lemma 5.1.** Let $m$ have two distinct prime divisors $p,q$. Let a finite permutation group $G$ preserve a Boolean
function $f$, and let $f$ have a circuit of size $s$ in Pago's model. Then $f$ has a $G$-symmetric circuit of size
$O(|G|s)$ and depth at most two more.

*Proof.* Take one copy of the circuit per $g\in G$, with copy $g$ reading $x_{g(j)}$ at base input $j$, sharing input
vertices; it computes $f(g^{-1}x)=f(x)$. Fix a Sylow $p$-subgroup $P$ of $G$. For each left coset $gP$ add one gate on
the outputs of its copies testing the residue $|P|\bmod m$; since $q\nmid|P|$ this residue is nonzero, so the gate
returns the common bit. Add one root gate on the coset gates testing $[G:P]\bmod m$, nonzero since $p\nmid[G:P]$. Left
multiplication by $h$ sends copy $g$ to copy $hg$ and coset $gP$ to $hgP$, which implements $h$ on the inputs. The new
gates and wires cost $O(|G|)$. $\square$

Only nonzero residues are needed, not units. A balanced binary AND tree gives a $G$-symmetric AND circuit of size
$O(N|G|)$ on $N$ inputs.

**Remark 5.2 (unreviewed as a separate statement).** Hence for $|\Gamma|=n^{O(1)}$, bounded-depth $\Gamma$-symmetric
complexity of $\mathrm{AND}_n$ and its unrestricted CC⁰[$m$] complexity are polynomially equivalent: size changes by
a factor $|\Gamma|$ and depth by two. So any bounded-depth analogue of (5.1) contains, already at $\Gamma=1$, the open
question whether $\mathrm{AND}_n$ has quasipolynomial-size CC⁰[$m$] circuits.

### 5.2 Reduction to primitive actions

**Lemma 5.3.** Suppose every primitive action on $2\le N\le n$ points that is a section of $\Gamma$ has an invariant
AND circuit of size at most $U$. Then $C_m(\Gamma)\le n+(n-1)\max\{U,10\}$.

*Proof.* A single input is a leaf. On several orbits, build circuits for the orbit actions and combine their outputs by
a binary AND tree; each orbit is preserved setwise. For a transitive action of degree greater than one, take a coarsest
invariant partition into at least two parts (singletons allowed), so the action on parts is primitive; use the
primitive circuit on the part outputs. Choose a reference part $B$ and build recursively an AND circuit for the
action of its setwise stabilizer on $B$. For each part $D$ transport a copy along some $g_D$ with $g_DB=D$, using the
same reference circuit including all its recursive choices. For $u\in\Gamma$ the map $g_{uD}^{-1}ug_D$ stabilizes
$B$, so an extending automorphism of the reference circuit maps the copy at $D$ to the copy at $uD$. These maps and
any extension on the primitive top circuit agree at the interfaces, where each part output replaces one input. No
splitting of a wreath product is needed. Every local group is a section of $\Gamma$.

In the resulting tree there are $n$ leaves; if node $v$ has $k_v\ge2$ children then $\sum_v(k_v-1)=n-1$. Charge node
$v$ its local circuit with its incoming wires: at most $\max\{U,10\}(k_v-1)$ for a primitive node, and at most
$3(k_v-1)$ for an orbit node combined by a binary tree. Sizes add, because each child circuit is used once and copies
partition the leaves. $\square$

### 5.3 A shared circuit for the product action

**Lemma 5.4.** Let $u\ge2$, $1\le k\le u/2$, $\tau\ge1$, $\beta=\binom uk$ and $N=\beta^\tau$. There is an
$(S_u\wr S_\tau)$-symmetric circuit in product action computing $\mathrm{AND}_N$ of size
$N^{O(1)}2^{O_m(F(\max\{u,\tau\}))}$.

*Proof.* A **state** specifies a subset of the $\tau$ positions and a $k$-subset value at each specified position; its
answer is the AND of the inputs (tuples) extending it. Fully specified states are inputs; the empty state is the
output. For each nonfull state $\mathsf P$, each unspecified position $i$, and each $J\subseteq[u]$ with $|J|\le k$,
add a node $(\mathsf P,i,J)$. At $|J|=k$ it is the state extending $\mathsf P$ by $J$ at $i$. At $|J|<k$ it is the AND
of the nodes $(\mathsf P,i,J\cup\{x\})$, $x\notin J$; by induction on decreasing $|J|$ it is the AND over $k$-sets
containing $J$ (repetitions do not change an AND, and $|J|<k<u$). The answer at $\mathsf P$ is the AND over all
unspecified $i$ of $(\mathsf P,i,\varnothing)$; each term already equals the answer, and using all of them keeps
position symmetry. Edges first add letters, then specify a new position, so the graph is acyclic.

Permuting positions and independently permuting letters in each position maps states, nodes and incidences to their
images. Implement every AND node of arity $j$ by a private copy of the symmetric gadget of [Pag26, Theorem 20],
identifying its input slots with the predecessor outputs. A relabelling induces a bijection of slots at corresponding
nodes; full symmetry of the gadget supplies an isomorphism realizing it, and these local maps agree on shared outputs.
Unary nodes are contracted. Arities are at most $\max\{u,\tau\}$. There are $(1+\beta)^\tau\le N^2$ states and at most
$\tau\sum_{j\le k}\binom uj\le\tau(k+1)\beta$ auxiliary nodes per state. Sharing nodes by index is essential to this
count. $\square$

### 5.4 Proof of Theorem 3

*Upper bound (5.2).* Let $P$ be a primitive section of degree $N\le n$. In Maróti's cases (ii) and (iii),
$|P|\le\max\{24!,N^{1+\lfloor\log_2N\rfloor}\}$, and Lemma 5.1 gives log size $O(\log^2n)$. In case (i),
$A_u\le P$ is a section of $\Gamma$, so $u\le\max\{4,a\}$, and $\tau\le\log_2n$; Lemma 5.4 gives
$n^{O(1)}2^{O_m(F(\max\{u,\tau\}))}\le2^{O_m(\log^2n+F(a))}$. Lemma 5.3 completes (5.2). Sufficiency in (5.1)
follows.

*Lower bound and necessity.* If the order hypothesis holds then $\log_2(a!)>L^2$, so for every $K$, $a>K\log n$ once
$n\ge n_K$, uniformly in $\Gamma$. Then $b=a-\lfloor L\rfloor-1\sim a$ and Theorem 2(b) gives
$\log C_m\ge\Omega_m(F(a))$. If the hypothesis fails, $a=O(\log^2n)$ because $a!/2\ge2^{a-2}$, and then
$F(a)=o(\log^2n)$. A quasipolynomial bound $2^{(\log n)^{c_0}}$ therefore forces $a\le(\log n)^{rc_0+o(1)}$ in the
first case and $a=O(\log^2n)$ in the second, which proves necessity even when $a$ oscillates. $\square$

**Examples and remarks.**
- The regular cyclic action has an invariant circuit of size $O(n^2)$ by Lemma 5.1. Independent swaps of disjoint
  pairs form an abelian group of order $2^{\lfloor n/2\rfloor}$ with $a=0$: AND within pairs followed by a binary
  tree is invariant. So the criterion separates groups of very large order.
- $S_k$ on 2-subsets: Lemma 5.4 with $(u,k,\tau)=(k,2,1)$ and Corollary 4.2(3) give
  $\log C_m=\Theta_m(k^{1/r}\log k)=\Theta(n^{1/(2r)}\log n)$. This tight example is not covered by Pago's theorems.
- Pago's Theorem 24 is the case $\Gamma=\mathrm{Aut}(T)$ of Lemmas 5.3 and 5.4 (with $\tau=k=1$ the shared circuit
  is the Theorem 20 gadget), at any height and without $k_i>8$.
- *Depth (supplementary observation, found in one automated check and confirmed in the other; not checked as a
  separate statement).* The construction can be given depth $O(\log n)$:
  balance the tree over orbits; in a transitive action a block stabilizer is transitive on its block, so primitive
  arities multiply to the orbit size along each path; Lemma 5.4 costs depth at most $2\tau(k+1)\le4\log_2N$.
- The $\log^2n$ term of (5.2) is incurred by this method exactly at primitive sections in Maróti's case (iii), which
  is attained by $\mathrm{AGL}(t,2)$. Theorem 7 replaces it by $O(\min\{a+1,\log n\}\log n)$; this uses the
  linear-exponent step of Section 2.1, which is *unreviewed* (the published fallback gives exponent $f(a)$).

## 6. Orbit closures

Call $G,H\le S_\Omega$ **orbit-equivalent** if their partitions of the power set of $\Omega$ into orbits coincide.

**Theorem 4.** If $G$ and $H$ are orbit-equivalent then for each $t\ge10$, $A_t$ is a section of $G$ iff it is a
section of $H$. The threshold is sharp. In particular the power-set orbit closure $\bar G$ satisfies
$$a(G)\le a(\bar G)\le\max\{9,a(G)\},$$
at every $n$.

*Label:* new statement, known technique; provisional, since Seress [Ser97] and Seress–Yang [SY08] were not checked
at source for a section or composition-factor statement. *Method provenance:* standard. The closest published result
is [PSV25, Theorem 1.1 and Corollary 1.2] (read at source in one automated check): the $k$-closure (orbits on $\Omega^k$) of an
$\mathrm{Alt}(d)$-free group is $\mathrm{Alt}(d)$-free for $d\ge25$, $k\ge4$, with $M_{24}$ sharp. Theorem 4 is the
power-set analogue, with threshold 10 and $\mathrm{PGL}_2(8)$ sharp. Neither implies the other: $\bar A_n=S_n$ while
$A_n^{(k)}=A_n$ for $k\ge n-1$. The proof strategy is that of [PSV25, §1].

**Lemma 6.1 (descent).** Orbit-equivalent groups have the same point orbits and the same invariant partitions.
Orbit equivalence descends to the induced actions on each point orbit, on the set of blocks of an invariant partition,
and inside each block under its setwise stabilizer.

*Proof.* Singletons give the point orbits. A partition is invariant iff the set of pairs of distinct points in a
common part is invariant, iff that set is a union of orbits on 2-sets; this test depends only on the subset orbits,
so even $\bar G$ has no extra block systems (this is the 2-set fact of [Sie82, verify], as cited in [SW85, §1]). On a
point orbit the test for two subsets is unchanged. Two sets of blocks are in the same orbit iff their unions are,
since each element permutes whole blocks. Inside a block $B$, an element taking a nonempty subset of $B$ into $B$ maps
$B$ to a block meeting $B$, hence to $B$. $\square$

*Proof of Theorem 4.* Induct on the degree, using Lemma 2.1(c) with $S=A_t$. By Lemma 6.1 the recursions for $G$ and
$H$ use the same orbits and block systems, and paired constituents are orbit-equivalent. A constituent of degree at
most 9 has order at most $9!<10!/2$, so has no section $A_t$ with $t\ge10$. At a primitive pair $P,Q$ of degree
$N\ge10$, let $K=\langle P,Q\rangle$; it has the same subset orbits [SW85, §1] and is primitive. Seress's
classification [Ser97, verify; HMPW15, Theorem 2.4, which is Theorem 2.3 in arXiv:1210.1015v2, checked] gives, for a
proper inclusion of orbit-equivalent primitive groups of degree $N\ge10$, either $\{A_N,S_N\}$ or, only at $N=10$,
$\mathrm{PGL}_2(9)<\mathrm{P\Gamma L}_2(9)$. In each case the index is two, so by Lemma 2.1(a) with a solvable
quotient both groups have the same nonabelian simple sections. (The degree-ten pair needs no identification:
$|\mathrm{P\Gamma L}_2(9)|=1440<10!/2$.) Hence $P$ and $K$, and likewise $Q$ and $K$, have the same sections
$A_t$, $t\ge10$. Since $G\le\bar G$ are orbit-equivalent, the displayed inequality follows. $\square$

**Remark (dependence on Seress's list).** The proof uses Seress's classification [Ser97, verify], which we have read
only as restated in [HMPW15, Theorem 2.4], and uses it only to conclude that a proper inclusion of orbit-equivalent
primitive groups of degree $N\ge10$ has index two. Part of this needs less. If $K\in\{A_N,S_N\}$ and $P<K$ is
orbit-equivalent to $K$, then $P$ is transitive on $k$-subsets for every $k$, that is, set-transitive. By the
classification of set-transitive groups (Beaumont–Peterson [BP55, verify]; see also [LW65, Kan72, verify]) every
set-transitive group other than $A_N$ and $S_N$ has degree at most 9, so at $N\ge10$ the pair is $A_N<S_N$. The case
in which $K$ does not contain $A_N$ uses the list in full. A fallback for that case would need the remaining
exceptional pairs to have bounded degree, together with a direct check of their alternating sections; we have not
carried this out. Theorem 4 is therefore conditional on the list as restated in [HMPW15].

**Sharpness.** $G=\mathrm{PGL}_2(8)$ on the projective line over $\mathbb F_8$ is sharply 3-transitive. The
stabilizer of $\{0,1,\infty\}$ is $S_3$, with nontrivial class representatives $x\mapsto1-x$ (no fixed point in
characteristic two) and $x\mapsto1/(1-x)$ (a fixed point would have multiplicative order three in a group of order
seven). So $S_3$ is regular on the other six points, all 4-sets are equivalent, complements give all levels, and
$\bar G=S_9$. But $|G|=504$ is prime to 5, so $a(G)=0$ and $a(\bar G)=9$. A computation (unreviewed) found one orbit on
$k$-sets for every $k$; this pair is [SW85, Theorem A(vi)].

**Consequences.** By Theorems 1 and 4, inherited collapse to superpolylogarithmically many classes occurs for
$\bar\Gamma$ iff it occurs for $\Gamma$. Because invariant multilinear polynomials of $\Gamma$ are
$\bar\Gamma$-invariant (Section 2.4), Corollary 3.1 holds with $c(\bar\Gamma)$ in place of $c(\Gamma)$; this
observation was checked only as part of the checks of Theorem 5, not as a separate statement. A weaker bound
$a(H)=O((a(G)+4)L^2)$ for orbit-equivalent $G,H$ can be proved from Maróti's theorem without Seress's list; we omit
it.

## 7. Universal readings

### 7.1 The zero-set test

**Lemma 7.1.** Let $\mathcal B$ be a restriction. Every $G$-invariant multilinear polynomial over a fixed nonzero
commutative ring with identity restricts to a symmetric Boolean function of $y$ iff
$$|I|=|J|\implies U_I\text{ and }U_J\text{ lie in the same }G\text{-orbit}.\tag{7.1}$$

*Proof.* $U_I$ is the zero set at the corresponding input. If (7.1) holds, invariance gives equal values at inputs
whose zero sets are in one orbit. Conversely, the orbit indicator of an orbit $O$ of zero sets,
$\sum_{X\in O}\prod_{i\in X}(1-x_i)\prod_{i\notin X}x_i$, is invariant and evaluates to exactly one or zero, in any
characteristic. $\square$

Condition (7.1) does not mention the ring. The separator has degree $n$; degree $\max|U_I|$ suffices via
$\sum_{X\in O}\prod_{i\in X}(1-x_i)$, which counts the members of $O$ inside the zero set: take $O$ to be the orbit of
the larger of $U_I,U_J$ (either one if they have equal size); it evaluates to one there and to zero at the other, in
every characteristic. For torus-valued polynomials use $\tfrac12$ times the indicator. The parameter
$u(\Gamma)$ of (R3) is the largest $b$ for which some restriction satisfies (7.1); the witness $g$ with $gU_I=U_J$ may
depend on $I,J$ and need not preserve the family.

For a fixed ring $R$, formal symmetry of an orbit sum compares the multiplicities of the profile vectors
$(|E\cap B_i|)_i$ modulo the characteristic of $R$, so $f_R$ may depend on $R$; for singleton classes $f_R=u$. Since a
lift of a class permutation preserves the coordinates set to one as a set, and invariant multilinear polynomials are
$\bar G$-invariant formal polynomials,
$$c(G)\le c(\bar G)\le f_R(G)\le u(G)\quad\text{for every ring }R.$$
*Supplementary computation, unreviewed:* in all 39 groups of a brute-force search ($n\le8$) the optimum is attained by
singletons and $f_{\mathbb Z}=u$. The finite parameters can differ: regular $C_7$ has $u\ge2$ but $c=1$ (an odd-order
group contains no element inducing a transposition); the same search found $A_n$ with $c=n-2<u=n$ ($n=5,6,7$),
$\mathrm{AGL}(1,5)$ with $c=2<u=5$, and $\mathrm{PGL}(2,5)$ on 6 points with $c=3<u=6$ and $a=5$.

### 7.2 Unbounded degree

For a rooted full binary tree with the $n$ points as leaves, identify each node $D$ with its set of leaves, and let
$$w(G)=\min_{\text{trees}}\ \max_D\ \log_2|G\cdot D|,$$
counting distinct translates. The tree need not be preserved by $G$.

**Theorem 5.** Uniformly over $G\le S_n$, $n\ge2$:
$$u(G)\le\max\{1,3w(G)\},\qquad w(G)\le\max\{L^2+2L+80,\ 1.585\max\{4,a\}+4L\},\tag{7.2}$$
and $w(G)=O((a+1)L)$ using the linear-exponent order bound of Section 2.1 (whose application step is unreviewed).
Moreover
$$u(G)\le\max\{100L^2,\ a(G)+12L\}.\tag{7.3}$$
Consequently $c,c(\bar G),f_R,u,w,a$ are simultaneously $(\log n)^{\omega(1)}$ or all fail this, along any infinite
set of lengths; if $a/L^2\to\infty$ they agree up to constant factors; and for every $n$ with $u(G)>100L^2$,
$c(G)\ge u(G)-13L-1$.

*Label:* new statement, known technique, provisional on prior art (see Section 11). *Method provenance:* the
inversion step is standard (inclusion–exclusion on orbit counts); the order bounds are the import of Theorem 1.

Since $u\le n$, (7.3) says something only for $n\ge20520$, beyond any brute-force check; it rests on the proof.

**Lemma 7.2 (labels met by a translate).** Fix a restriction satisfying (7.1). For $D\subseteq[n]$ let
$S(D)=\{i:B_i\cap D\ne\varnothing\}$ and $s=|S(D)|$. Then $\binom bs\le|G\cdot D|$.

*Proof.* For $T\subseteq[b]$ count the translates $E$ of $D$ with $S(E)\subseteq T$, that is, with
$E\cap U_{[b]\setminus T}=\varnothing$. An element carrying one complementary union to another permutes the translates
bijectively, so by (7.1) this count depends only on $|T|$. By inclusion–exclusion over subsets of $T$, so does the
number of translates with $S(E)=T$. It is positive at $T=S(D)$, and distinct $T$ give distinct translates. $\square$

*Proof of $u\le\max\{1,3w\}$.* Take a minimizing tree. As $\binom bs\ge2^{\min\{s,b-s\}}$, every node meets at most
$w$ labels or at least $b-w$. If $b>\max\{1,3w\}$, take a deepest node of the second kind (the root is one). It is not
a leaf, since a leaf meets at most one label and $b-w>1$. Both children meet at most $w$ labels, so the node meets at
most $2w<b-w$, a contradiction.

*Proof of the bound on $w$.* Join the point orbits by an arbitrary binary tree; unions of orbits are invariant.
Within an orbit, decompose a block $D$ with $|D|\ge2$ (translates of $D$ are equal or disjoint, and the setwise
stabilizer $G_D$ is transitive on $D$) by a coarsest $G_D$-invariant partition into $N\ge2$ parts. Each part is again a
$G$-block, the action $P$ on parts is primitive, and $P$ is a section of $G$. For a union $E$ of parts with index set
$X$,
$$|G\cdot E|\le n\,|P\cdot X|,\tag{7.4}$$
since there are at most $n$ images of $D$ and the maps to one image differ on the right by elements of $G_D$. It
suffices to build a binary tree on the $N$ indices at each step. Any such tree gives $|G\cdot E|\le n|P|$, which gives
$w=O((a+1)L)$ by the linear-exponent bound. By Theorem 2.2, either $|P|\le\max\{24!,N^{1+\lfloor\log_2N\rfloor}\}$
and any tree gives $\log|G\cdot E|\le L+\max\{80,L^2+L\}$, or case (i) holds with $u\le\max\{4,a\}$ letters,
subset size $k$ and $\tau\le L$ coordinates. In case (i), order the coordinates and determine one $k$-set at a time by
binary membership tests on the letters, suppressing empty branches and unary steps. Every node has some coordinates
fixed, a current coordinate with required and excluded letters, and the rest free, so it has at most
$2^\tau N\tau3^u$ images under $S_u\wr S_\tau$. With (7.4), $\log|G\cdot E|\le3L+\log_2L+1.585\max\{4,a\}$. $\square$

*Proof of (7.3).* Let $b=u(G)>100L^2$. By (7.1) with $|I|=1$ the point orbit meeting $B_1$ meets every class. A
$G$-block has at most $n$ translates, so by Lemma 7.2 it meets at most $L$ or at least $b-L$ labels. Choose a smallest
block $D$ in that orbit meeting at least $b-L$ labels; it is not a singleton. Take its primitive partition as above;
each part meets at most $L$ labels by minimality. Whenever $|s-b/2|\le3L$, with $j=\min\{s,b-s\}$,
$$\log_2\binom bs\ge\log_2\binom{2j}j\ge2j-\log_2(2j+1)\ge b-8L,\tag{7.5}$$
using $2j+1\le n+1$ and $\log_2(n+1)\le2L$.

If $|P|\le\max\{24!,N^{1+\lfloor\log_2N\rfloor}\}$, add parts one at a time until the union meets at least half the
labels; the overshoot is at most $L$. Lemma 7.2, (7.4) and (7.5) give $b-8L\le L+\max\{80,(1+L)L\}$, so
$b\le9L+\max\{80,L^2+L\}\le100L^2$, a contradiction.

Otherwise case (i) holds. Call a set of tuples a **cylinder** if the $k$-set at each coordinate $i$ must contain a
prescribed set $R_i$ of at most $k$ letters; identify it with the union of parts. The family of cylinder descriptions
is invariant under $S_u\wr S_\tau$ and has size at most $(\sum_{j\le k}\binom uj)^\tau\le(k+1)^\tau N\le N^2$, using
$k\le u/2$ and $k+1\le\binom uk$. By Lemma 7.2 and (7.4) each cylinder meets at most $3L$ or at least $b-3L$ labels.
Choose a cylinder meeting at least $b-3L$ with $\sum_i|R_i|$ maximal; the empty requirements qualify. A single tuple is
one part and meets at most $L$ labels, so some $|R_i|<k$. The refinements adding one new required letter at $i$ cover
the cylinder, may overlap, and each meets at most $3L$ labels by maximality. Accumulate refinements until the union $E$
meets at least half the labels; it meets at most $b/2+3L$. $E$ is specified by the cylinder, the coordinate $i$ and the
set of letters at least one of which the $i$-th $k$-set must contain, so $|G\cdot E|\le nN^2\tau2^u$. By (7.5),
$b-8L\le3L+\log_2L+u$, so $b\le u+12L$. As $b>100L^2$ this forces $u>4$, hence $u\le a$. $\square$

*Proof of the consequences.* The implications close in a cycle: if $a$ is superpolylogarithmic, Theorem 1 gives
$c/a\to1$; then $c\le c(\bar G)\le f_R\le u$ (Section 7.1); $u\le\max\{1,3w\}$; and a superpolylogarithmic $w$ forces
a superpolylogarithmic $a$ by (7.2). If $u>100L^2$, then $a\ge u-12L>88L^2$, so $a!/2\ge2^{a-2}$ exceeds
$2^{L^2+L}\ge n^{1+\lfloor L\rfloor}$ and $|M_{24}|<2^{28}$, which is (3.1) at $t=a$; Theorem 1(b) gives
$c\ge a-L-1\ge u-13L-1$. $\square$

### 7.3 Bounded degree

Fix a degree cap $1\le d\le n$ and an additive abelian group $A$. A multilinear polynomial has one coefficient in $A$
per subset of size at most $d$ and is evaluated on Boolean inputs by adding the coefficients of monomials equal to
one; invariance means coefficients constant on $G$-orbits. Let $u_d(G;A)$ be the largest $b$ such that one restriction
makes the restriction of every $G$-invariant polynomial of degree at most $d$ a symmetric Boolean function. Then
$u_d\ge u_{d'}$ for $d\le d'$ and $u_n=u$, so bounding $u_d$ does not follow from Theorem 5. Assume
$$\forall k\ge1\ \exists\alpha\in A:\ k\alpha\ne0,\tag{7.6}$$
which holds for $\mathbb Z$, every unital ring of characteristic zero, the torus $\mathbb R/\mathbb Z$, and its dyadic
subgroup.

**Theorem 6.** Under (7.6), with $b=u_d(G;A)$, for every integer $2\le r\le d$,
$$b\le C\max\Big\{r\,2^{(L+\max\{80,(1+L)L\})/r},\ (a+4+r)\,2^{4L/r}\Big\}\tag{7.7}$$
with an absolute constant $C$ ($C=4e$ works). In particular $d\ge\lceil L^2\rceil$ implies $u_d(G;A)=O(a+L^2)$, and for
fixed $\delta>0$, $d\ge\delta L^2/\log_2(2+L)$ implies $u_d\le(a+1)(2+L)^{O_\delta(1)}$. Along any sequence of lengths
with the latter degree condition, $u_d=(\log n)^{\omega(1)}$ iff $a=(\log n)^{\omega(1)}$. The same holds for formal
symmetry before Boolean reduction, which is sandwiched between $c$ and $u_d$.

*Label:* new statement, known technique, provisional on prior art. *Method provenance:* orbit counting and covering by
$r$-subsets, standard; Maróti's theorem, the import of Theorem 1.

**Lemma 7.3.** Fix a restriction witnessing $u_d$, and $2\le r\le d$. For $D\subseteq[n]$ let
$M(D)=\max_{g\in G}|S(gD)|$. If $M(D)\ge r$ then $\binom br\le|G\cdot D|\binom{M(D)}r$.

*Proof.* Choose a translate $g_0D$ with $|S(g_0D)|=M(D)$ and $r$ points $X\subseteq g_0D$ in $r$ distinct classes. Let
$O$ be the orbit of $X$ as a set and, for $\alpha\in A$, take the invariant polynomial
$Q_\alpha=\sum_{Y\in O}\alpha\prod_{j\in Y}(1-x_j)$ of degree $r\le d$ (an integer combination of copies of $\alpha$
after expansion). In the live zero variables $z_i=1-y_i$, a term meeting a fixed coordinate vanishes, and after Boolean
reduction the restriction is $\alpha\sum_{Y\in O,\,Y\subseteq\text{live}}\prod_{i\in S(Y)}z_i$, with all signs
positive. Its coefficient on an $r$-set $I$ of classes is $k_I\alpha$, where $k_I$ counts the members of $O$ meeting
those $r$ classes once each; lower-order terms land on smaller sets. Some $k_I\ge1$, at $I=S(X)$; choose $\alpha$ by
(7.6) with $k_{S(X)}\alpha\ne0$. Multilinear coefficients of $A$-valued Boolean functions are unique (Möbius inversion
needs only subtraction), and symmetry in $y$ is symmetry in $z$, so every $r$-set $I$ has coefficient
$k_I\alpha=k_{S(X)}\alpha\ne0$. Hence every $r$-set of labels equals $S(gX)\subseteq S(gg_0D)$ for some $g$. Each
translate of $D$ covers at most $\binom{M(D)}r$ of them. $\square$

*Proof of Theorem 6.* We may assume $b\ge r$. The degree-one invariant $\sum_{j\in O_1}\alpha(1-x_j)$, for the point
orbit $O_1$ meeting $B_1$ and $\alpha$ chosen by (7.6) for $|O_1\cap B_1|$, shows that $O_1$ meets every class. Within
$O_1$ choose a smallest $G$-block $D$ with $M(D)\ge r$ ($O_1$ itself has $M=b$). It is not a singleton. Take a coarsest
proper $G_D$-invariant partition into $N\ge2$ parts; as in Section 7.2 the parts are $G$-blocks, so each has $M<r$;
the action $P$ on parts is primitive, a section of $G$, and (7.4) holds. $M$ is subadditive.

If $|P|\le\max\{24!,N^{1+\lfloor\log_2N\rfloor}\}$, add parts until $M$ first reaches $r$; the union $E$ has
$r\le M(E)<2r$. Lemma 7.3, (7.4), $(b/r)^r\le\binom br$ and $\binom{2r}r\le4^r$ give the first term of (7.7) with
factor 4.

Otherwise case (i) of Theorem 2.2 holds with $u\le\max\{4,a\}$ letters and $\tau\le L$ coordinates. Define cylinders
as in Section 7.2; there are at most $N^2$ descriptions and the family is invariant under the wreath product. Choose a
cylinder with $M\ge r$ maximizing $\sum_i|R_i|$; it is not a single part. Choose $i$ with $|R_i|<k$. The refinements by
one more required letter at $i$ cover the cylinder and each has $M<r$. *At most $r$ of them suffice to reach $M\ge r$:*
take $g$ attaining $M$ on the cylinder, $r$ points of its image with distinct labels, and for each the refinement whose
$g$-image covers it. Accumulate these until $M$ first reaches $r$; the union $E$ has $r\le M(E)<2r$ and is described by
the cylinder, $i$, and a set of at most $r$ letters to be hit at $i$. So
$$|G\cdot E|\le nN^2\tau\sum_{j\le\min\{r,u\}}\binom uj\le n^4\big[e(1+u/r)\big]^r,$$
using $\sum_{j\le r}\binom uj\le x^{-r}(1+x)^u\le x^{-r}e^r$ at $x=r/(r+u)$. Lemma 7.3 now gives
$b\le4e(r+u)2^{4L/r}$, the second term. For $d\ge\lceil L^2\rceil$ take $r=\lceil L^2\rceil$ ($n\ge3$); for the $\delta$ version take $r=\min\{d,\lceil L^2\rceil\}$. These choices need $r\ge2$. In the $\delta$ version
this can fail only for $n<n_0(\delta)$, where $\delta L^2/\log_2(2+L)<2$ and possibly $d=1$; there the trivial bound
$u_d\le n$ is absorbed into the $O_\delta(1)$ exponent. Likewise $n=2$ is absorbed into the constant of $O(a+L^2)$.
The growth equivalence follows from $c\le u_d$ and Theorem 1.
$\square$

**Remarks on Theorem 6.**
- *Arbitrary fixings (supplementary observation, unreviewed).* The proof never uses that non-live inputs are fixed to one:
  an $r$-set meeting $r$ classes once each lies in the live set. So (7.7) holds for arbitrary 0/1 fixings.
- *Degree one* is outside the theorem: every transitive group has $u_1=n$.
- *Relation to Theorem 5.* At $d=n$ Theorem 6 is weaker in form than (7.3).
- *Tightness of the $L^2$ term* is open; we know no example with $u_d\gg a+L$ at $d\ge L^2$.
- *Bounded-thickness branch (supplementary observation, unreviewed).* With the order bound $N^{O(a+1)}$, the first term of
  (7.7) becomes $r\,2^{(L+\min\{L^2+L,C_0(a+1)L\})/r}$, so bounded $a$ gives $u_d=O(d)$ for $d\ge\log n$.

### 7.4 Where the universal readings fail

- **Degree at most 3** (proved). For a prime power $q$, $\mathrm{AGL}(1,q)$ on $q$ points is sharply 2-transitive, so
  $a=0$ and every orbit of sets of size at most 2 is a whole level; with singleton classes $u_2=q=n$.
  $\mathrm{PGL}_2(q)$ on $q+1$ points is sharply 3-transitive, so $u_3=n$, while its order $q(q^2-1)$ forces
  $a=O(\log q)$. So (7.3) does not extend to degree 3.
- **Low degree (supplementary observation, unreviewed).** $\mathrm{AGL}(\mu,2)$ on $n=2^\mu$ points is transitive on
  affinely independent $j$-sets for $j\le\mu+1$, and extended primitive binary BCH codes give $2^s$ points of
  $\mathbb F_2^{st}$ with every $2t+1$ of them affinely independent. With singleton classes this would give, for odd
  $d=2t+1\le\mu+1$ and every coefficient group, $u_d(\mathrm{AGL}(\mu,2))\ge2^{\lfloor\mu/t\rfloor}\approx n^{2/(d-1)}$,
  while $a=O(L^2)$ from the order. If confirmed, the growth equivalence fails at every constant $d$ and for
  $d=o(L/\log L)$, and $u_d=O(a+L^2)$ fails for $d\le(1-\varepsilon)L/\log_2L$. This is consistent with (7.7). We do
  not state this refutation as established.
- **Prime characteristic** (proved). Let $A$ be the additive group of a nonzero ring of prime characteristic $p$. Take
  $b$ disjoint cycles of length $q=p^j>d$ and let $G$ be the product of the cyclic groups on them, with the cycles as
  classes. Every orbit of nonempty monomials of degree at most $d$ has size divisible by $p$, since $G$ is a $p$-group
  and no nonempty set of fewer than $q$ points is a union of cycles; each orbit maps to one monomial with multiplicity
  $\equiv0$. So all invariant polynomials in the cap restrict to constants. With $b=q$, $n=q^2$,
  $d=\lceil\log_2^2n\rceil$ this gives $a=0$ and $u_d\ge\sqrt n$. The example is degenerate (every restriction is
  constant) and cannot feed a lower bound.
- **Hypothesis (7.6) is sharp (supplementary observation, unreviewed).** If $A$ has bounded exponent $m'$, cycles of length
  $(m')^j$ with $p_{\min}(m')^j>d$ make all orbit multiplicities vanish in $A$. So $u_d=O(a+L^2)$ holds for all $G$ iff
  $A$ has unbounded exponent.

**The window.** Theorem 6 covers $d\ge\delta L^2/\log L$; the unreviewed BCH example above would refute $d\lesssim L/\log L$; the
range $L/\log L\lesssim d\lesssim L^2/\log L$, including $d=\lceil L\rceil$, is **open (needs proof)**. For singleton
classes in $\mathrm{AGL}(\mu,2)$, a further unreviewed observation is that $\binom b{\lfloor d/2\rfloor}\le n$, so
$b=O(\log n)$ at $d=\lceil\log n\rceil$; a counterexample in the window would need classes of size greater than one.

**Torus application.** The Krishan–Sarma degree cap $(\log n\cdot\log s)^{O(h)}$ [KS26, Lemmas 13 and 16, checked] is
at least $L^2$ for every $s\ge n$ once the hidden exponent is at least one, so it lies in the range of Theorem 6; torus
coefficients satisfy (7.6). After identifying variables the polynomial is no longer multilinear; Boolean
multilinearization keeps the degree bound and turns Boolean symmetry into the syntactic symmetry that
[KS26, Theorem 9] consumes, so $u_d$ is the right parameter for that route. Theorem 6 therefore characterizes the groups
that admit *one* restriction forcing symmetry of *all* invariant torus polynomials through such a cap, at
superpolylogarithmic scale. This is stronger than symmetry of one approximant. It adds no group to the lower-bound class
of Theorem 1.

## 8. Polynomial size at bounded thickness, and $\mathrm{AGL}(1,p)$

**Theorem 7.** Let $m$ have $r\ge2$ distinct prime divisors and $a=a(G)$, $G\le S_n$.
(a) $C_m(G)\le n^{f(a)}$ for some function $f$; with the linear-exponent bound of Section 2.1 (application step
unreviewed), $C_m(G)\le n^{O(a+1)}$, and combined with (5.2), $\log_2C_m(G)\le O_m(\min\{a+1,\log n\}\log n+F(a))$.
(b) If $G$ is solvable then $C_m(G)=O(n^{3.25})$.
(c) For a prime $p>m$ and $G=\mathrm{AGL}(1,p)$ acting by $x\mapsto\alpha x+\beta$ on $\mathbb F_p$,
$$p(p-1)\le C_m(G)\le O(p^2\log p).$$
(d) There are infinitely many primes with $C_m(\mathrm{AGL}(1,p))=\Theta(p^2)$, for example every prime divisor
$p>m$ of a Fermat number $2^{2^j}+1$.

The upper bounds have depth $O(\log n)$; the lower bound holds at every depth and without requiring automorphisms to
fix the root. $\mathrm{AGL}(1,p)$ is solvable with $a=0$, so at thickness zero both linear (trivial group) and quadratic
examples occur.

*Label:* new statement, known technique, provisional on prior art. By the limited searches, (d) is the first
superlinear tight polynomial bound in Pago's model; linear tight bounds (trivial group, pair swaps) are immediate. These
results are about the symmetry group of the inputs and should not be confused with Barrington–Straubing–Thérien programs
over groups, where $\mathrm{AGL}(1,p)$ is the program's group. *Method provenance:* the lower bound is standard (Pago's
periodicity strategy at support size one [Pag26, Lemmas 9 and 12], with a new center lemma for $\mathrm{AGL}(1,p)$ in
place of Pago's Lemma 6); rigidification is standard [Pag26, Lemma 25]; the constructions are standard (interval
doubling, coset chains, the transport of Lemma 5.3); the order bounds are the import of Theorem 3.

### 8.1 Upper bounds

**Lemma 8.1 (local charging).** If every primitive section of $G$ on $N\ge2$ points has an invariant AND circuit of size
at most $c_0N^e$ with $e\ge1$, then $C_m(G)=O(n^e)$, with depth $O(\log n)$ if each local circuit has depth $O(\log N)$.

*Proof.* Use Lemma 5.3. With $\sum_v(N_v-1)=n-1$ and $N_v^e\le2(N_v-1)n^{e-1}$ the total is $O(n^e)$. For depth,
balance the tree over orbits; arities multiply to the orbit size along each path. $\square$

*Proof of (a).* A primitive section $P$ has $|P|\le N^{f(a)}$ (BCP) or $N^{O(a+1)}$ (linear exponent). Symmetrize a
balanced binary AND tree by Lemma 5.1 at cost $O(N|P|)$ and apply Lemma 8.1. The refined bound combines this with
(5.2): use $\min$ of the two exponents at each primitive node. $\square$

**Lemma 8.2.** A solvable primitive group $P$ of degree $N$ has a regular normal elementary abelian subgroup $V$; so
$P=V\rtimes P_0$ with the points identified with $V\cong\mathbb F_p^\delta$ by translation.

*Proof.* Take a minimal normal subgroup. Its derived subgroup is characteristic and proper by solvability, hence
trivial; for a prime $p$ dividing its order the elements of order dividing $p$ form a nontrivial characteristic
subgroup, hence all of it. Its orbits form an invariant partition, so by primitivity and faithfulness it is transitive;
an abelian transitive group is regular. $\square$

**Cyclic construction.** For $q\ge2$ inputs on a cycle, compute for every start the AND of the next $2^j$ entries by
combining two adjacent intervals of length $2^{j-1}$ with a residue-2 gate, up to $j=\lceil\log_2q\rceil$; intervals
wrap and repetitions do not change an AND. The $q$ final bits all equal the AND and rotations permute them. If
$q\not\equiv0\pmod m$ one gate testing residue $q$ gives an invariant output. Otherwise use the two-prime test: for a
prime $\ell\mid m$ partition the cyclic group into cosets of a Sylow $\ell$-subgroup, test each coset for its size
modulo $m$ (nonzero by another prime of $m$), then test the number of cosets (nonzero since it is prime to $\ell$).
Size $O(q\log(q+1))$, depth $O(\log q)$.

**Translation-symmetric AND on $V=\mathbb F_p^\delta$.** Apply the cyclic construction on all lines in the first basis
direction, then on the resulting quotient lines in the next direction, and so on. Translations preserve the chain of
directions and move lines by rotations between copies. Size $O(|V|\log p)$, depth $O(\delta\log p)$.

*Proof of (b).* For a solvable primitive $P=V\rtimes P_0$, take one relabelled copy of the translation-symmetric circuit
per coset of $V$ in $P$, sharing inputs. An element $g$ sends the copy at $\rho$ to the copy at $\rho'$ with
$g\rho V=\rho'V$, using an extension of $\rho'^{-1}g\rho\in V$. Combine the identical answers by the two-prime test on
left cosets of a Sylow subgroup of $P/V$. The local size is $O(|P|\log p)$, which is $O(N^{3.25})$ by Pálfy–Wolf and
$\log p\le\log N$. Apply Lemma 8.1. (Seress's base bound 4 for solvable primitive groups [MarS, p. 5; original verify]
gives an independent $N^4$.) $\square$

The upper bound in (c) is the case $N=p$, $|P|=p(p-1)$.

### 8.2 The lower bound for $\mathrm{AGL}(1,p)$

Let $G=\mathrm{AGL}(1,p)$, $T$ its translation subgroup, $p>m$, and suppose a $G$-symmetric circuit computing
$\mathrm{AND}_p$ has size below $p(p-1)$.

**Rigidification by signatures.** Name the inputs. In topological order give each gate the signature (operation,
multiset of predecessor signatures with multiplicities). Keep one gate per signature, with the incoming multiset of one
representative. Equal signatures compute equal functions, heights are determined by signatures (so the result is
acyclic), and neither vertices nor wires increase. Each input permutation in $G$ renames signatures and preserves the
set of signatures, because some lift exists; renaming is functorial, so the merged circuit carries a coherent action of
$G$. We merge over the whole circuit and delete nothing, so no root preservation is used. The in-model precedent is
[Pag26, Lemma 25] together with the remark that a rigid circuit carries a well-defined action (p. 187:7).

**Centers.** Every vertex has a nontrivial stabilizer, since otherwise its orbit has $p(p-1)$ vertices. Call a vertex
*global* if fixed by $T$. For any other vertex $v$, $G_v\cap T=1$ since $|T|=p$, so the multiplier map
$(x\mapsto\alpha x+\beta)\mapsto\alpha$ embeds $G_v$ in the abelian group $\mathbb F_p^*$. A nonidentity element of
$G_v$ has $\alpha\ne1$ and fixes exactly one point; commuting elements fix each other's fixed points, so all of $G_v$
fixes one point, the **center** of $v$. Centers are equivariant, and the center of input $x_i$ is $i$. A wire between
vertices with distinct centers has trivial stabilizer, because two-point stabilizers in $G$ are trivial; its orbit
would contain $p(p-1)$ distinct (tail, head) pairs. Hence every nonglobal predecessor of a centered vertex has the same
center, and a $T$-orbit of centered vertices has exactly one vertex at each center.

**Evaluation.** Let $z=\sum_ix_i\bmod m$. By induction in topological order: every global vertex computes a function
of $z$, and for each $T$-orbit of centered vertices there is a function $F$ such that its vertex at center $i$ computes
$F(x_i,z)$. Inputs satisfy this. A centered gate reads only global vertices and vertices with its own center, so it
computes a function of $(x_c,z)$; translations carry it to the other members of its $T$-orbit with the same rule
(equivariance along an orbit is [Pag26, Lemma 4]). A global gate reads each centered $T$-orbit with one constant
multiplicity $e$, contributing $e\big((p-z)F(0,z)+zF(1,z)\big)\bmod m$ (an input value impossible at a given residue
has count zero), and global predecessors already depend on $z$ only.

**The root.** It is global, computing a function of $z$, or centered at some $i$, computing $F(x_i,z)$. The all-ones
string and a string of weight $p-m$ with $x_i=1$ (it exists since $p>m$) have the same $x_i$ and $z$ but different AND
values. So the circuit cannot compute AND, and $C_m(G)\ge p(p-1)$. $\square$

The proof gives $C_m\ge p^2+1$ (either $p(p-1)$ cross-center wires plus $p$ inputs plus the root, or a regular vertex
orbit with in-degree at least one). A computation (unreviewed) measured the construction of (d) at about $3.65\,p(p-1)$.

**Remarks on other moduli.** The lower bound argument works for any $m\ge2$ and prime $p>m$. For $m=2$ it is vacuous,
since $\mathrm{MOD}_2$ circuits compute affine functions. For $p<m$ it fails necessarily: one gate testing residue $p$
computes $\mathrm{AND}_p$. At $p=m$ prime it holds if automorphisms must fix the root, and *only* then (supplementary
counterexample, machine-checked for $p=m=5,7,11$, otherwise unreviewed): with $g_0=[\sum x\equiv0\bmod p]$
and $v_i=[x_i+g_0\equiv2]$, each $v_i$ computes $\mathrm{AND}_p$, and every element of $\mathrm{AGL}(1,p)$ extends by
permuting the $v_i$; size $5p+1<p(p-1)$ for $p\ge7$.

**Frobenius groups (supplementary observation, unreviewed).** Double transitivity was used only to make a cross-center wire
orbit regular, and trivial two-point stabilizers suffice. So for $G=\mathbb Z_p\rtimes\mu_d$, $2\le d\mid p-1$, $p>m$,
one gets $C_m(G)\ge|G|=pd$, against $O(pd\log p)$ from Section 8.1.

### 8.3 Quadratic size on an infinite family

*Proof of (d).* For $j\ge0$ let $p$ be a prime divisor of $2^{2^j}+1$ with $p>m$. Since $2^{2^j}\equiv-1$, the order of
2 modulo $p$ is $h=2^{j+1}$; so the primes for distinct $j$ are distinct, $h\mid p-1$, and $h\ge\log_2p$. No primality
of Fermat numbers is assumed.

First build a circuit invariant under the stabilizer $K=\mathbb F_p^*$ of 0. Separate the input at 0. In $K$ let
$H=\langle2\rangle$, of order $h$, with its chain of subgroups $H_i$ of order $2^i$, $0\le i\le j+1$. Form the AND on
every coset of $H_i$ by one binary gate on its two child cosets of $H_{i-1}$; multiplication permutes cosets at every
stage, and the layers cost $O(p)$ in total. The resulting $q=(p-1)/h$ bits carry the regular action of the cyclic group
$K/H$; apply the cyclic construction at cost $O(q\log(q+1))=O(p)$, since $q\le p/\log_2p$. Combine with the input at 0
by a binary AND. Size $O(p)$, depth $O(\log p)$.

Take $p$ relabelled copies on the left cosets of $K$ in $G$, sharing inputs, transported by $\rho'^{-1}g\rho\in K$ (no
normality needed). One gate testing residue $p$ combines the identical outputs, since $m$ has two prime divisors and
cannot divide $p$. Size $O(p^2)$, with all wires counted. $\square$

A computation during the automated checks confirmed the circuit exactly at $p=17$ ($m=6,10,15$, all inputs; size 953) and at $p=257$
symbolically. *Supplementary observation, unreviewed:* the Fermat condition is used only to obtain a chain of prime indices
below $m$ with $h\ge\log_2p$; with $h$ the largest $(m-1)$-smooth divisor of $p-1$ and $q=(p-1)/h$ one gets
$C_m(\mathrm{AGL}(1,p))=O(p^2+pq\log(q+1))$, which is $\Theta(p^2)$ whenever $h\ge\log_2p$.

**Symmetrization cost.** At unbounded depth $\mathrm{AND}_p$ has an $O(p)$ non-symmetric circuit, so on this family
the cost of $\mathrm{AGL}(1,p)$-symmetry is a factor $\Theta(p)=\Theta(|G|^{1/2})$, smaller than the factor $|G|$ of
Lemma 5.1. At bounded depth, by Remark 5.2, a bounded-depth version of the lower bound in (c) would be a CC⁰ lower
bound for $\mathrm{AND}_p$. In the other direction, Lemma 5.1 turns a $\Gamma$-symmetric lower bound $s_0$ into a
general lower bound of only $s_0/O(|\Gamma|)$. For $\mathrm{AGL}(1,p)$, $p(p-1)/|G|=1$, so Theorem 7(c) gives nothing
toward lower bounds for unrestricted circuits.

## 9. The worst solvable symmetry

**Theorem 8.** Let $m$ have at least two distinct prime divisors.
(a) For all large $n$,
$$\Omega(n^2)\le\max_{G\le S_n,\ G\text{ solvable}}C_m(G)\le O_m(n^2\log n).$$
The upper bound holds for every solvable $G$ and every $n\ge2$, at depth $O(\log n)$.
(b) Let $J$ be a solvable irreducible linear group on a space $B$ of dimension $\delta\ge1$ over $\mathbb F_p$,
$|B|=p^\delta$, which is linearly primitive (permutes no nontrivial direct-sum decomposition). Then
$|J|=O(\delta|B|)$.
(c) Let $p>m$ be prime, $\ell\mid m$ prime, $H=\langle\ell\rangle\le\mathbb F_p^*$. If some nonempty list of $s$
elements of $H$ (repetitions allowed) sums to zero in $\mathbb F_p$, then $C_m(\mathrm{AGL}(1,p))=O_m(sp^2)$, at depth
$O_m(s+\log p)$. Hence $C_m(\mathrm{AGL}(1,p))=O_m(p^2\min\{s,\log p\})$, and $C_m(\mathrm{AGL}(1,p))=\Theta(p^2)$ on a
set of primes of positive density (this last statement is *unreviewed*; see Section 9.4).

*Label:* (a) and (c), new statement, known technique, provisional on prior art. (b) is a corollary of
[YY25, Lemma 2.3 and Theorem 2.2(4),(7)]; we located no published statement of it (Pálfy 1982, Wolf 1982 and Manz–Wolf
[MW93] still to be checked). *Method provenance:* import of the structure theory of quasi-primitive solvable linear
groups [YY25, MW93], of the imprimitive embedding $L\le J\wr Q$, and of the Pálfy–Wolf and Dixon bounds; import of
finite-field Fourier analysis with the Frobenius map for (c); standard for the coset symmetrization, the block
recursion and fiber elimination.

*Scope.* The maximum in (a) ranges over all solvable subgroups, including intransitive ones; for composite $n$ the
witness below is intransitive. A transitive solvable witness with $\Omega(n^2)$ at composite degree is not given.
$\mathrm{AGL}(1,p)\times C_k$ on $pk$ points gives $\Omega(n^2/k^2)$ by restricting to one fiber. Whether a transitive
$\Omega(n^2)$ witness exists for $n=2^e$ is open.

### 9.1 Lower bound

By Bertrand's postulate take a prime $n/2<p\le n$. Let $\mathrm{AGL}(1,p)$ act naturally on $p$ points and fix the
other $n-p$ points. Apply Lemma 4.1 with the $p$ singleton classes, setting the fixed points to one: the induced group
is $\mathrm{AGL}(1,p)$, the size does not increase, and the root may now be moved by automorphisms. Theorem 7(c), which
does not need root preservation, gives size at least $p(p-1)\ge(n^2-1)/4$ once $p>n/2\ge m$. $\square$

### 9.2 Proof of (b), and a bound for solvable permutation groups

Linear primitivity implies quasi-primitivity [YY25, remark before Definition 2.1], and $J$ acts faithfully. In the
notation of [YY25, Theorem 2.2] there are subgroups $Z\le E$ and $F\le A$ of $J$ and a module $W$ with $w=|W|\ge2$ such
that
$$|J|\le\delta\,|A/F|\,e^2(w-1),\qquad|B|\ge w^e,\qquad A/F\hookrightarrow\mathrm{Aut}(E/Z),\qquad|E/Z|=e^2$$
[YY25, Lemma 2.3 and Theorem 2.2(4),(7), checked]. A group of order $\rho$ is generated by at most $\log_2\rho$
elements, and an automorphism is determined by the images of generators, so
$e^2|A/F|\le e^2(e^2)^{\log_2(e^2)}\le C2^{e-1}\le Cw^{e-1}$ for an absolute $C$ (the logarithm of the first bound is
$O((1+\log e)^2)=o(e)$; a computation, unreviewed, gives $\log_2C\approx94$). Hence $|J|\le C\delta w^e\le C\delta|B|$. A trivial
linear group satisfies (b) directly. $\square$

**Lemma 9.1.** A solvable permutation group $Q$ of degree $t$ has $|Q|\le3^{t-1}$.

*Proof.* A solvable primitive group of degree $k$ has order at most $k^{3.25}$ (Pálfy–Wolf), which is at most $3^{k-1}$
for $k\ge7$ (check $k=7$ and compare successive ratios). For $k\le4$ use $k!$; for $k=5$ the affine group of order 20;
degree 6 is impossible for a solvable primitive group by Lemma 8.2. Induct on $t$: intransitive groups embed in the
product over orbits; for a transitive imprimitive group on $\rho$ blocks of size $\sigma$, the kernel embeds in a product
of $\rho$ groups of degree $\sigma$ and the quotient has degree $\rho$, and $\rho(\sigma-1)+(\rho-1)=t-1$. $\square$

Dixon's bound $24^{(t-1)/3}$ [Dix67, verify] is stronger; either suffices.

### 9.3 Proof of the upper bound in (a)

Reduce to a primitive solvable section $P$ of degree $N$ (Lemma 5.3). By Lemma 8.2, $P=V\rtimes L$ with $L$ the
stabilizer of zero acting linearly and faithfully on $V$. $L$ is irreducible, since an invariant proper nonzero
subspace would give a block system of cosets. Choose a decomposition $V=B_1\oplus\dots\oplus B_\lambda$ permuted by $L$
with $\lambda$ maximal. The summands are permuted transitively (an orbit sum is invariant). Let $J$ be the image on $B_1$
of the stabilizer of $B_1$. $J$ is irreducible, since an invariant subspace would transport to a proper invariant direct
sum, and linearly primitive by maximality of $\lambda$. Choose transporters $g_i\in L$ with $g_iB_1=B_i$ and identify
$B_i$ with $B=B_1$ through $g_i$. An element $h\in L$ with $hB_i=B_{\sigma(i)}$ then acts on the $i$-th coordinate by
$g_{\sigma(i)}^{-1}hg_i$, which stabilizes $B_1$ and so acts on $B$ through $J$. With $Q$ the solvable group induced
on the $\lambda$ coordinates,
$$P\le(B\rtimes J)^\lambda\rtimes Q\quad\text{in product action},\qquad N=|B|^\lambda.$$

*The affine factor.* By Section 8.1 a translation-symmetric AND on $B$ costs $O(|B|\log p)$. One copy per element of
$J$, combined by the two-prime coset test, gives a $(B\rtimes J)$-symmetric circuit of size
$O(|J|\,|B|\log p)=O(|B|^2\log|B|)$ by (b), and depth $O(\log|B|)$.

*Fiber elimination.* Eliminate the coordinates in a fixed order: at step $i$, apply the affine circuit on every fiber
in coordinate $i$ of the outputs of step $i-1$. A base element $(h_1,\dots,h_\lambda)$ acts at step $i$ by $h_i$ within
every fiber through one fixed extension, by $h_j$ ($j>i$) permuting fibers, and as the identity for $j<i$; the extensions fix
fiber outputs, so they agree at the interfaces. Cost $O(|B|^2\log|B|)\sum_{i<\lambda}|B|^i=O(|B|^{\lambda+1}\log|B|)$.

*The top group.* Take one relabelled copy per element of $Q$ and combine the identical outputs by Lemma 5.1's two-prime
test. The base group is normal, so base symmetries extend within each copy and fix the combining gates. If $\lambda>1$
then $|B|\ge3$, since for $|B|=2$ the sum of the unique nonzero vectors of the summands spans an invariant line. So
$|Q|\le3^{\lambda-1}\le|B|^{\lambda-1}$ by Lemma 9.1, and the local cost is $O(|B|^{2\lambda}\log|B|)=O(N^2\log N)$ at
depth $O(\log N)$. Lemma 8.1 with $N^2\log N\le2(N-1)n\log n$ gives $O(n^2\log n)$. $\square$

In this construction the logarithm comes from the translation AND, $O(|B|\log p)$, multiplied by the Galois factor in
$|J|\le C\delta|B|$; it is incurred at components with $J$ close to $\Gamma L(1,|B|)$, including $\mathrm{AGL}(1,p)$.

### 9.4 Proof of (c)

Truncate the list $h_1,\dots,h_s$ at its first zero partial sum and keep calling its length $s$; write
$a_j=\sum_{i\le j}h_i$, so $a_j\ne0$ for $j<s$ and $a_s=0$. Let $y_v=1-x_v\in\mathbb F_\ell$ and
$Y(X)=\sum_vy_vX^v$ in $\mathbb F_\ell[X]/(X^p-1)$.

*Layers.* For $j<s$, stage $j$ stores at index $v$ the coefficient of $X^{a_jv}$ in $\prod_{i\le j}Y(X^{h_i})$; stage 1
is $y_v$. Passing to stage $j+1<s$, each pair $(v,u)$ contributes (stage-$j$ value at $v$)$\cdot y_u$ to index
$(a_jv+h_{j+1}u)/a_{j+1}$. Under $v\mapsto\alpha v+\beta$ this index transforms in the same way, because the weights
$a_j/a_{j+1}$ and $h_{j+1}/a_{j+1}$ sum to one. At the final step place the contribution at $a_{s-1}v+h_su=a_{s-1}(v-u)$
with no division: translations cancel, and multiplication by $\alpha$ multiplies the index.

*Implementation.* Represent a field value by its $\ell$ residue indicators. For each pair $(v,u)$ and nonzero value $c$
put a binary AND of [value at $v$ is $c$] and $y_u$, and feed it with multiplicity $c$ into each of the
residue-indicator $\mathrm{MOD}_m$ gates of its target index (there are no integer-valued sum gates: each indicator
gate tests one residue modulo $\ell$ of the weighted sum); residues modulo $\ell$ are tested by the set of residues modulo $m$ that reduce to them, since $\ell\mid m$.
$y_u=[x_u\equiv0]$ is one gate. Each layer has size $O_m(p^2)$ and constant depth, and all wiring depends only on the
index rule and field values, so the affine permutations extend. Unused gates are omitted.

*Zero test.* Finally test every final coefficient for zero. Index 0 is fixed by the group and the nonzero indices carry
the regular action of $\mathbb F_p^*$, so the cyclic construction of Section 8.1 combines the zero indicators at cost
$O(p\log p)$. The output is one iff $\prod_{i\le s}Y(X^{h_i})=0$. If $y=0$ this holds. Conversely, at each $p$-th root
of unity $\zeta$ in a splitting field, write $h_i\equiv\ell^{e_i}\pmod p$; Frobenius gives
$Y(\zeta^{h_i})=Y(\zeta)^{\ell^{e_i}}$, so the product vanishes only if $Y(\zeta)=0$. There are $p$ distinct such roots
since $p\ne\ell$, and $\deg Y<p$, so $Y=0$, that is $x$ is all ones. $\square$

*When $s$ is small.* $s=2$ iff $-1\in H$ iff the order of $\ell$ modulo $p$ is even. In that case every cyclic code of
length $p$ over $\mathbb F_\ell$ is reversible, hence has complementary dual [LDL17, Theorem 4 and the remark after its
proof, checked; crediting YM94 and MacWilliams–Sloane p. 206, verify]; this is the classical form of the $s=2$
construction. For a safe prime $p=2\rho+1>m$ with $\rho$ prime and $p\ge7$, the subgroups of $\mathbb F_p^*$ have orders
$1,2,\rho,2\rho$; order 1 is excluded since $\ell\not\equiv1$, and order 2 since $1<\ell\le m/2<p-1$. If $H$ is the
group of squares then $-1\notin H$ ($p\equiv3\bmod4$), but the sets $\{\alpha^2\}$ and $\{-1-\beta^2\}$ each have
$(p+1)/2$ elements and meet, with $\alpha,\beta\ne0$ at the meeting point, so $1+\alpha^2+\beta^2=0$ and $s\le3$.

*Positive density (unreviewed: added as a repair during one automated check and not independently re-checked).* For $\ell=2$, primes $p\equiv3\pmod8$
make 2 a quadratic non-residue, so its order is even (an element of odd order is a square) and $s=2$. For odd $\ell$,
quadratic reciprocity gives residue classes modulo $4\ell$ on which $\ell$ is a non-residue. By Dirichlet's theorem these
sets have positive density among primes (at least $1/4$ for $\ell=2$ and $1/2$ for odd $\ell$). Hasse's densities of
even order, $17/24$ and $2/3$ [Has66, verify], are not needed. With Theorem 7(c) this gives
$C_m(\mathrm{AGL}(1,p))=\Theta(p^2)$ on a positive-density set of primes, complementing the infinite family of
Theorem 7(d). $\square$

*Computation (unreviewed).* The construction was implemented literally for $p\in\{5,\dots,23\}$ and
$\ell\in\{2,3,5,7\}$: the zero test, the identification of the final layer with the product, and equivariance under all
of $\mathrm{AGL}(1,p)$ held in every case (exhaustive for $p\le13$; random and low-weight inputs above). A second,
independent computation checked 21,496 inputs for $7\le p\le97$, $\ell\in\{2,3\}$. Taking the better of the two primes
of $m=6$, the shortest list has length $s=2$ for 87% of the primes $7\le p\le10^5$, $3$ for the rest except $p=431$,
where it is 4. A single $\ell$ can need $s\approx\log p$: $s(8191,2)=13$.

## 10. Status of the open questions, and what remains open

### 10.1 Open Problem 27 of Krishan and Sarma

*Settled at superpolylogarithmic scale (passed both automated checks):* the inherited reading $c(\Gamma)$ (Theorem 1); the closure
reading $c(\bar\Gamma)$ (Theorems 1 and 4, and also from $c(\bar\Gamma)\le u(\Gamma)$); the universal reading over
invariant polynomials of all degrees, formal or Boolean (Theorem 5); the bounded-degree universal reading with
coefficients of unbounded exponent for caps $d\ge\delta L^2/\log L$, which include the Krishan–Sarma cap (Theorem 6). All are
equivalent to $a(\Gamma)=(\log n)^{\omega(1)}$, and none adds a group to the lower-bound class of Theorem 1.

*Open:*
1. **Reading (A)**, symmetry of one circuit or one polynomial. A precise form: is there a family with
   $a(\Gamma)\le(\log n)^{O(1)}$ whose $\Gamma$-symmetric bounded-depth circuits for $\mathrm{AND}_n$ need superpolynomial
   size? At unbounded depth Theorem 3 rules this out above quasipolynomial size. For $|\Gamma|=n^{O(1)}$ at bounded depth
   the question is equivalent to the unrestricted CC⁰ question (Remark 5.2, unreviewed). The trivial-group example bars
   any collapse argument based on $\Gamma$ alone.
2. **The bounded-degree window** $L/\log L\lesssim d\lesssim L^2/\log L$ (Section 7.4). Test case: $\mathrm{AGL}(\mu,2)$
   with classes of size greater than one. Target: $u_d\le d\,n^{O(1)/d}\mathrm{poly}(a)$.
3. **Is the $L^2$ term real?** Does $u\le a+O(L)$ always hold? For singleton classes in $\mathrm{AGL}(d,2)$ an
   unreviewed computation gives $u\le d+2$.
4. **Is $u-c$ bounded?** The largest gap found for $n\le8$ is 3.
5. **Prime characteristic.** The degenerate example of Section 7.4 shows integer counting alone cannot work; whether a
   nondegenerate characteristic-$p$ analogue holds is open.

### 10.2 Pago's open question 2

- *Conclusion reading, unbounded depth, superquasipolynomial scale:* Theorems 2 and 3 give a threshold answer for
  this reading. They do not answer the question as literally posed, which concerns Pago's method; under inclusion
  there is no single smallest group. The groups forcing
  size $2^{(\log n)^{\omega(1)}}$ are exactly those of superpolylogarithmic thickness, and where $F(a)\gg\log^2n$ the
  restriction transfer of Pago's method attains the optimal exponent.
- *Polynomial scale:* open in the window $\omega(1)\le a\lesssim\max\{L^2/\log L,(L/\log L)^r\}$. Bounded thickness gives
  polynomial size (Theorem 7); above the window Theorem 2 gives superpolynomial bounds. The remaining gap in the exponent
  is: below the order hypothesis, $\log n$ against $O(\min\{a+1,\log n\}\log n)$; inside it with $F(a)\lesssim\log^2n$,
  $\Omega(F(a))$ against $O(\log^2n)$.
- *Conditional extension (needs a refereed source).* Babai's Theorem 8.5.1 [Bab16, p. 64], whose refereed status in the
  needed form we have not resolved, gives for $t\ge\max\{9,2\log_2n\}$ an orbit on which a subgroup mapping onto $A_t$
  induces the action of $A_t$ on $j$-subsets, $1\le j<t/4$; the argument of Theorem 1 would then give more than
  $3t/4-1$ classes and extend the lower bound $\Omega(F(a))$ to $a\ge\max\{9,2\log_2n\}$. We also used an equivariance
  property of the block labelling that we have not located at source. Possible refereed routes: Helfgott's
  Bourbaki exposition of Babai's algorithm [Hel19, verify], which proves its group-theoretic core (whether it
  contains Theorem 8.5.1 in the needed form, including the equivariance of the block labelling, is unchecked);
  Dixon–Mortimer [DM96, Theorem 5.2A,B, verify]; or Liebeck–Praeger–Saxl [verify].
- *Native support method without restriction:* open. By Theorem 3 it can matter at unbounded depth only below
  quasipolynomial scale.
- *Symmetrization cost:* Lemma 5.1 symmetrizes any circuit at factor $|\Gamma|$ and depth $+2$; Theorem 7 shows factor
  $\Theta(|G|^{1/2})$ for $\mathrm{AGL}(1,p)$ on a family at unbounded depth. Beyond that, open.

### 10.3 Polynomial-scale questions, and what would move toward general circuits

1. **Remove the logarithm** in Theorem 7(c) for every prime, and in Theorem 8(a). *Unreviewed ideas:*
   (i) the construction of Section 9.4 extends to $\mathbb F_p^\delta$ via characters, giving
   $C_m(G)\le O_m(s|V|^2)+C_m(G_0\curvearrowright V)$ for $G\le\mathrm{AGL}(V)$ with linear part $G_0$, hence
   $C_m(\mathrm{A\Gamma L}(1,2^k))=O(n^2)$ and a solvable bound $O(n^2\max\min\{s_m(p),\log|B|\})$ over affine sections;
   (ii) bounded $s$ on a density-one set of primes, by a sum-product theorem (item 5 below); (iii) the logarithm is
   not governed by the $(m-1)$-smooth part of $p-1$: a safe prime $p=2\rho+1>m$ with $\rho>m-1$ has smooth part 2,
   yet $s\le3$ by Section 9.4, so $C_m=O_m(p^2)$. The question is rather whether
   $C_m(\mathrm{AGL}(1,p))=\Theta_m(p^2\min\{s_m(p),\log p\})$, where $s_m(p)$ is the least length of a nonempty
   zero-sum list from $\langle\ell\rangle$ over primes $\ell\mid m$; (iv) a
   sketch that regular cyclic symmetry of prime degree $q$ costs $\Theta(q\log q)$, by placing $m$ zeros outside all
   bounded input windows.
2. **Nonsolvable groups of polynomial order.** Is the exponent of $\mathrm{PGL}(2,p)$ on $p+1$ points 2 or 3? Freezing
   $\infty$ and Theorem 7(c) give $\Omega(n^2)$; induction from the point stabilizer and idea (i) give $O(sn^3)$
   (unreviewed). An $\Omega(n^3)$ bound would separate bounded-thickness nonsolvable symmetry from solvable symmetry. Does
   the worst exponent at thickness at most $a$ grow with $a$?
3. **$\mathrm{AGL}(d,2)$** on $n=2^d$ points (thickness $\Theta(\log n)$, extremal for Maróti's case (iii)): is
   $C_m(\mathrm{AGL}(d,2))=n^{O(1)}$? *Supplementary observation, unreviewed, exhaustive for $d\le4$:* over $\mathbb F_3$ the
   point–affine-hyperplane incidence of $\mathrm{AG}(d,2)$ is injective, so $2N-2$ invariant gates testing
   $[\#\text{zeros in }H\equiv0\bmod3]$ detect every nonempty zero set; the residual problem is a
   $\mathrm{GL}(d,2)$-symmetric AND on the dual space, so the trick regresses. It also suggests why Pago-style
   periodicity fails natively there. The lower bound of Theorem 7 uses prime degree and fails where translation
   stabilizers are proper nonzero subspaces; $\mathrm{AGL}(1,2^d)$ is the next target.
4. **Toward general circuits.** By Theorems 7 and 8, symmetry by groups of polynomial order never forces superpolynomial
   size at unbounded depth. At bounded depth, symmetric and general complexity agree up to polynomial factors for such
   groups (Remark 5.2). So progress toward CC⁰ would need either lower bounds of the form $|\Gamma|\cdot\omega(\mathrm{poly})$
   for bounded-depth symmetric circuits, or new methods in the thickness window. No known barrier for unrestricted
   circuit lower bounds (natural proofs, algebrization) is addressed here.
5. **Further ideas (unverified).**
   - *Density one in Theorem 8(c).* Every prime $p\le X$ with $\mathrm{ord}_p(\ell)\le X^{1/3}$ divides
     $\prod_{d\le X^{1/3}}(\ell^d-1)$, which has $O(X^{2/3})$ prime divisors; so $\mathrm{ord}_p(\ell)>p^{1/3}$ for all
     but $o(\pi(X))$ primes $p\le X$. If the theorem of Bourgain, Glibichuk and Konyagin [BGK06, verify] gives, as we
     expect, an absolute $k$ with $kH=\mathbb F_p$ for every subgroup $H\le\mathbb F_p^*$ of order at least
     $p^{1/3}$, then $0\in kH$, $s\le k$, and Theorem 8(c) would give $C_m(\mathrm{AGL}(1,p))=\Theta_m(p^2)$ on a set
     of primes of density one. We have not checked [BGK06] at source.
   - *The window of Section 7.4.* Test $\mathrm{AGL}(\mu,2)$ with classes equal to the cosets of a fixed subspace
     $W$. Then (7.1) becomes a homogeneity question for the affine group of $V/W$, and BCH-type examples in dimension
     $\mu-\dim W$ may lift. Brute force for $\mu\le6$ is cheap.
   - *$\mathrm{PGL}(2,p)$.* Extend the center argument of Section 8.2 with Dickson's list of subgroups: at size
     $o(p^3)$ classify vertices by stabilizer type (one fixed point, a fixed pair, no fixed point) and try to show
     that vertex functions depend only on $(x_c,z)$, $(x_c,x_{c'},z)$ or $z$. If the dihedral case leaks information,
     that would point to an $O(n^{2+\varepsilon})$ construction instead.
   - *Is $u-c$ bounded?* An exhaustive computation over transitive groups of degree up to 12–16.
   - *Toward reading (A).* Groups of quasipolynomial order with $a\le(\log n)^{O(1)}$ at bounded depth, where
     Lemma 5.1 costs a quasipolynomial factor: is there a bounded-depth $\Gamma$-symmetric lower bound of
     $2^{(\log n)^K}$ with $K$ larger than the order exponent? We know of no depth-2 lower bound for
     $\mathrm{AGL}(d,2)$-symmetric circuits.

### 10.4 Group-theoretic questions

- *Complete classes (needs proof).* For every class $X$ closed under subgroups, quotients and extensions and containing
  all $\mathrm{Alt}(10)$-free groups, is $\bar G\in X$ whenever $G\in X$? This is the power-set analogue of
  [PSV25, §5.3].
- *Tightness of Theorem 1(b).* Is $c\ge t-O(\log n)$ tight? $A_u$ on $k$-subsets with $k\approx\log n$ is the natural
  candidate.

## 11. Related work

- **Symmetric circuits.** Anderson and Dawar [AD17] introduced support theorems for symmetric circuits under
  $\mathrm{Sym}_n$-type actions; Dawar and Wilsenach [DW20, verify] work under products such as
  $\mathrm{Alt}_n\times\mathrm{Alt}_n$, a precedent for alternating versus symmetric groups. Pago [Pag26] gives the
  optimal $\mathrm{Sym}_n$ bound for $\mathrm{MOD}_m$ circuits and the tree results; Kawałek and Weiß [KW25, verify;
  seen through Pago] treat $\mathrm{Sym}_n$ at depth 3. Krishan and Sarma [KS26] introduce the torus-polynomial route for
  symmetric CC⁰ and Open Problem 27. As far as we found, none treats general $\Gamma$. Pago's earlier symmetric
  lower bounds for groups arising from CFI constructions have not been checked for use of Maróti's or Cameron's theorems.
  A preprint claiming arithmetic lower bounds for smaller groups (Engels, arXiv:2007.07496) is withdrawn.
- **Invariant functions.** Babai–Beals–Takácsi-Nagy and Clote–Kranakis [BBT92, CK91, verify] use the structure of
  invariance groups to bound the ordinary circuit complexity of invariant functions, a different object.
- **Graph isomorphism.** Luks's recursion [Luk82, verify], the Babai–Cameron–Pálfy bound and Babai's thickness
  [Bab18] give the group-theoretic skeleton of Theorem 3: Luks's method is quasipolynomial when the primitive sections
  have quasipolynomial order. In the circuit version costs add. Babai's Theorem 8.5.1 [Bab16] is close to Theorem 1
  (Section 10.2).
- **Orbit equivalence.** Siemons–Wagner [SW85], Seress [Ser97, verify], Seress–Yang [SY08, verify], Dalla Volta–Siemons
  [DVS, Theorem 2.6, checked in arXiv:1010.3536v1], and the tuple-closure theorem of Ponomarenko–Skresanov–Vasil'ev
  [PSV25]. Neuen's work on hypergraph isomorphism for $\Gamma_d$ has no orbit-closure statement (as far as one automated check found).
- **Universal readings.** Possible prior art not yet read at source: Babai–Pyber [BP94, verify] on orbits on subsets
  versus thickness; Livingstone–Wagner [LW65, verify] and Kantor [Kan72, verify] on $k$-homogeneity, to which singleton
  classes covering all points reduce; Araújo, Cameron and coauthors on the existential and universal transversal
  properties [AC, verify]; Dixon–Mortimer [DM96, Theorem 5.2B, verify] on subgroups of small index in $S_b$.
- **Torus polynomials and CC⁰.** The torus-polynomial approach to CC⁰ lower bounds and the Constant Degree Hypothesis
  of Barrington, Straubing and Thérien remain the context [BST90, BHLR19, verify]; this draft does not touch either for
  unrestricted circuits.

## 12. Status of each result

| result | status |
|---|---|
| Lemma 2.1, Theorem 2.2 usage, Lemma 8.2 | standard; proofs included; checked with the theorems that use them |
| Theorem 1 | proof complete; fresh check passed; adversarial check found no gap; repairs applied |
| Theorem 1, setwise improvement for $k\ge3$ | supplementary observation, checked by brute force on $A_7$, unreviewed |
| Corollary 3.1 | proof complete; checked with Theorem 1; size measure is our choice |
| Lemma 4.1, Theorem 2, Corollary 4.2 | proof complete; fresh check passed; adversarial check sound with repairs, applied |
| Theorem 3, Lemmas 5.1, 5.3, 5.4 | proof complete; fresh check passed; adversarial check sound with repairs, applied; constructions checked by certificate on 159 small instances |
| Remark 5.2 (bounded-depth equivalence) | unreviewed as a separate statement |
| Depth $O(\log n)$ in Section 5.4 | found in the fresh check, confirmed in the adversarial check; not checked as a separate statement |
| Theorem 4 | proof complete; fresh check passed; adversarial check found no gap; provisional on Seress 1997 and Seress–Yang 2008 not containing it; uses Seress's list as restated in HMPW15 (remark after the proof) |
| $\Gamma$-invariant $\Rightarrow\bar\Gamma$-invariant transfer | supplementary observation; checked only as part of Theorem 5 |
| Lemma 7.1 | proof complete; checked with Theorems 4 and 5 |
| Theorem 5 | proof complete; fresh check passed; adversarial check sound, scope repairs applied; (7.3) not checkable by brute force |
| $w=O((a+1)L)$, Theorem 7(a) exponent $O(a+1)$, last remark of Section 5.4 | Burness–Shalev Theorem 2.5 checked at source; the step from thickness to their class is ours, unreviewed; published fallback $n^{f(a)}$ |
| Theorem 6 | proof complete; fresh check passed; adversarial check sound; repairs applied |
| Degree $\le3$ and characteristic-$p$ examples | proved; checked with Theorem 6 |
| BCH low-degree failure, sharpness of (7.6), arbitrary fixings | supplementary observations, unreviewed |
| Theorem 7(b)–(d) | proof complete; fresh check passed; adversarial check sound with repairs, applied; constructions machine-checked at small $p$ |
| Frobenius-group bound, smooth-divisor condition, $p=m$ counterexample | supplementary observations (the last machine-checked), unreviewed |
| Theorem 8(a), (c) except the positive-density statement | proof complete; fresh check passed; adversarial check sound; repairs applied; construction (c) checked by computation |
| Theorem 8(b) | corollary of You–Yang, checked at source; label provisional (older sources unchecked) |
| Positive-density statement in Theorem 8(c) | added as a repair during the adversarial check; unreviewed (not independently re-checked) |
| Everything in Sections 10.2 (conditional), 10.3, 10.4 | open, conjectural or unreviewed, as marked |

All checks were automated and in-house. There has been no external peer review and no formal verification.
Version 2 applies the corrections from two further automated readings of version 1 of this write-up; no expert has
read it.

## References

- **[AC]** J. Araújo, P. J. Cameron and coauthors. Papers on the existential and universal transversal properties,
  arXiv:1204.2195, arXiv:1512.05608, arXiv:1808.06085. [verify: search results only]
- **[AD17]** M. Anderson, A. Dawar. On symmetric circuits and fixed-point logics. Theory Comput. Syst. 60 (2017).
  Definition 5, Proposition 1 (p. 528) and Lemma 7 (§4.1, p. 538) checked at source.
- **[Bab16]** L. Babai. Graph isomorphism in quasipolynomial time. arXiv:1512.03547v2, §3.2 and Theorem 8.5.1, p. 64.
  Unrefereed in this form; whether the theorem appears in the refereed STOC 2016 extended abstract was not checked
  [verify].
- **[Bab18]** L. Babai. Groups, graphs, algorithms: the graph isomorphism problem. Proc. ICM 2018 [verify: title]. Definition 4.1,
  Theorems 4.2 and 4.5, §5, pp. 3307–3308, checked at source (prepublication PDF).
- **[BabH]** L. Babai. Automorphism groups, isomorphism, reconstruction. Handbook of Combinatorics, ch. 27.
  Theorem 6.3 and p. 66 of the author PDF checked.
- **[BabN]** L. Babai. Lecture notes on groups and graph isomorphism (2017), Theorem 11.21, checked.
- **[BBT92]** L. Babai, R. Beals, P. Takácsi-Nagy. STOC 1992. [verify: bibliographic record only]
- **[BGK06]** J. Bourgain, A. A. Glibichuk, S. V. Konyagin. Estimates for the number of sums and products and for
  exponential sums in fields of prime order. J. London Math. Soc. (2) 73 (2006) 380–398. [verify]
- **[BP55]** R. A. Beaumont, R. P. Peterson. Set-transitive permutation groups. Canad. J. Math. 7 (1955) 35–42.
  [verify]
- **[BCP82]** L. Babai, P. J. Cameron, P. P. Pálfy. On the orders of primitive groups with restricted nonabelian
  composition factors. J. Algebra 79 (1982) 161–168. [verify: used through Bab18 and BabH]
- **[BHLR19]** A. Bhrushundi, K. Hosseini, S. Lovett, S. Rao. Torus polynomials: an algebraic approach to ACC lower
  bounds. ITCS 2019. [verify]
- **[BP94]** L. Babai, L. Pyber. Permutation groups without exponentially many orbits on the power set. J. Combin.
  Theory Ser. A (1994). [verify]
- **[BS22]** T. C. Burness, A. Shalev. J. Algebra 607A (2022) 160–185, Theorem 2.5 (p. 4 of the accepted manuscript)
  and the inequality $|G|\le n^{b(G)}$ (p. 1), checked at source. The linear function is quoted there from
  Liebeck–Shalev [LS99].
- **[BST90]** D. A. M. Barrington, H. Straubing, D. Thérien. Non-uniform automata over groups. Inform. and Comput.
  89 (1990). [verify]
- **[CK91]** P. Clote, E. Kranakis. SIAM J. Comput. 20 (1991). [verify: bibliographic record only]
- **[Dix67]** J. D. Dixon. J. Austral. Math. Soc. 7 (1967). [verify]
- **[DM96]** J. D. Dixon, B. Mortimer. Permutation Groups. Springer, 1996. Theorems 5.2A, 5.2B. [verify]
- **[DVS]** F. Dalla Volta, J. Siemons. arXiv:1010.3536v1, Theorems 2.6 and 7.1, checked.
- **[DW20]** A. Dawar, G. Wilsenach. Symmetric arithmetic circuits. ICALP 2020. [verify: search snippets only]
- **[Has66]** H. Hasse. Math. Ann. 166 (1966). [verify]
- **[Hel19]** H. A. Helfgott. Isomorphismes de graphes en temps quasi-polynomial (d'après Babai et Luks,
  Weisfeiler–Leman, ...). Séminaire Bourbaki, Astérisque 407 (2019). [verify]
- **[HMPW15]** E. K. Horváth, G. Makay, R. Pöschel, T. Waldhauser. Open Math. 13 (2015), Theorem 2.4 (Theorem 2.3 in
  arXiv:1210.1015v2), checked.
- **[IKK]** P. Idziak, P. Kawałek, J. Krzaczkowski. Proposition 3.1, as credited in [Pag26, Theorem 20]. [verify]
- **[Kan72]** W. M. Kantor. k-homogeneous groups. Math. Z. (1972). [verify]
- **[KS26]** V. Krishan, J. Sarma. On CC⁰ lower bounds for AND via torus polynomials. MFCS 2026, LIPIcs 386,
  62:1–62:16; also ECCC TR26-116 and arXiv:2607.10236. Definitions 6, 8, 19; Theorems 9, 20 and the proof of
  Theorem 20 (p. 62:10); Lemmas 13 (p. 62:8), 16 (p. 62:9), 18; Open Problem 27 (p. 62:13) checked at source; page
  numbers 62:8–62:13 not re-checked against the published PDF. In arXiv:2607.10236, Open Problem 27 is Open Problem 1
  and Theorem 20 is Theorem 3.1; Theorem 9 is credited there to [KV26].
- **[KV26]** V. Krishan, S. Vishwanathan. ITCS 2026, Theorem 7, as credited in [KS26]; preprint "Degree lower bounds
  for torus polynomials and MAJORITY vs ACC⁰", arXiv:2607.12346. [verify: ITCS version not read at source]
- **[KW25]** P. Kawałek, A. Weiß. STACS 2025. [verify: abstract level, through Pago]
- **[LDL17]** C. Li, C. Ding, S. Li. LCD cyclic codes over finite fields. IEEE Trans. Inform. Theory 63(7) (2017)
  4344–4356, Theorem 4 and the following remark, checked. [verify: title]
- **[LS99]** M. W. Liebeck, A. Shalev. J. Amer. Math. Soc. 12 (1999). [verify]
- **[Luk82]** E. M. Luks. Isomorphism of graphs of bounded valence can be tested in polynomial time. J. Comput. System
  Sci. 25 (1982). [verify: described through Bab18, §5]
- **[LW65]** D. Livingstone, A. Wagner. Transitivity of finite permutation groups on unordered sets. Math. Z. 90
  (1965). [verify]
- **[Mar02]** A. Maróti. On the orders of primitive groups. J. Algebra 258 (2002), Theorem 1.1 (author version p. 2),
  checked.
- **[MarS]** A. Maróti. "Minimal degree, base size, order" (survey, author's web page), p. 5 (Seress's base bound for
  solvable primitive groups; Liebeck–Shalev). Checked; originals [verify].
- **[MW93]** O. Manz, T. R. Wolf. Representations of Solvable Groups. Cambridge Univ. Press, 1993. Corollary 1.10,
  Theorem 2.11. [verify]
- **[Pag26]** B. Pago. Optimal lower bounds for symmetric modular circuits. ICALP 2026, LIPIcs 374, article 187.
  Theorem 1 (p. 187:2), Theorem 2 (p. 187:3), open question 2 (p. 187:4), §2.2 (pp. 187:6–7), Lemmas 4, 9, 12
  (p. 187:10), Corollary 11 (p. 187:9), Theorem 20 (p. 187:13), Theorem 24 (p. 187:14), Lemma 25 (p. 187:17) and the
  proof of Lemma 6(2) (p. 187:20) checked at source. Full version arXiv:2604.04760v2, which numbers differently:
  Theorem 1 = Theorem 1.1, Theorem 2 = Theorem 1.2, Corollary 11 = Corollary 3.2, Lemma 25 = Lemma A.1. Other
  numbers in this paper refer to the LIPIcs version.
- **[PSV25]** I. Ponomarenko, A. Skresanov, A. Vasil'ev. Closures of permutation groups with restricted nonabelian
  composition factors. Bull. Math. Sci. 15:2 (2025) 2550012; arXiv:2406.03780. Theorem 1.1, Corollary 1.2, §5.3,
  read at source in one automated check.
- **[PW82]** P. P. Pálfy, J. Algebra (1982); T. R. Wolf, (1982). Order of solvable primitive groups. [verify: used
  through BabN, Theorem 11.21 and BabH, p. 66]
- **[Ser97]** Á. Seress. Bull. London Math. Soc. 29 (1997). [verify: used through HMPW15]
- **[Sie82]** J. Siemons. Arch. Math. 38 (1982) 391–403. [verify: as cited in SW85]
- **[SW85]** J. Siemons, A. Wagner. On finite permutation groups with the same orbits on unordered sets. Arch. Math.
  45 (1985) 492–500. §1 and Theorem A(vi), checked.
- **[SY08]** Á. Seress, K. Yang. Contemp. Math. 470 (2008). [verify: bibliographic record only]
- **[YM94]** X. Yang, J. L. Massey. Discrete Math. 126 (1994) 391–393. [verify]
- **[YY25]** You, Yang. On the orbits of a finite solvable primitive linear group. Arch. Math. 125 (2025) 455–461.
  Definition 2.1, Theorem 2.2(4),(7), Lemma 2.3, checked.
