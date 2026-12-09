# Pass complexity of one-way functions on two-tape machines

Draft of 9 December 2026.

**Status.** Draft; checked by automated reviews only, not peer reviewed, not machine-checked.
We give full proofs for some results and proof sketches for others: Theorems 4.3, 6.3, 6.4, 6.5,
7.2, 7.3, 7.6, 7.7 and 7.10, Claim 4.11, Lemmas 4.4, 5.2, 6.1, 6.2 and Propositions 3.1, 7.4 are
given as proof sketches, and a reader cannot check every step of them from this text (Section 12
names the steps most likely to hide an error). In Section 8, the set-disjointness case of
Theorem 8.4 and Remark 8.7 were added after the last full review and have had one further automated check only (Section 12).
Items that are less checked, and conjectures, are collected in Section 9 and are not claimed. A
read by an outside expert is needed before any result is claimed. Two statements rest on
parts that are not printed in full or not verified at source; they and their consequences are
marked *conditional* where they are used: Claim 4.11 (a sketch; hence Corollary 4.12(b)), and
Theorem 7.6, which
assumes Hypothesis 7.6-H on the construction of [DSW, §6] (hence the every-length forms of
Theorem 7.7 and Corollary 7.9). The prior-art search is incomplete: [KGY89] and [YY94] were
not reached in full text and are known to us through [CM01], [Pap10] and [PY14, §1]; the
journal versions of [GKS89a, GKS89b] were read at abstract level only; the works citing
[PY14] and [HS08] were searched in OpenAlex and Semantic Scholar; the search did not include Google Scholar
(Section 11).

## Abstract

We study one-way functions (OWFs) computed by deterministic Turing machines with t ≥ 2 external
read-write tapes, O(log n) bits of internal memory and r *scans*, where r − 1 is the total number
of head reversals on the external tapes (the reversal measure of Hernich and Schweikardt [HS08]).
The input is on tape 1 and the other tapes start blank. We classify the existence of OWFs by r.
We give full proofs or proof sketches; the Status note above lists which results have only a
sketch.
1. **r ≤ 2: no OWF.** If at most one external head ever reverses, every function computed with
   O(1) scans and O(log n) memory is inverted, counted exactly and unranked in deterministic
   polynomial time, worst case (Lemma 3.2, Corollary 3.3). The special case of one read-only
   input tape whose head makes O(1) scans, with a write-only output, is known: inversion in
   polynomial time is [Pap10, Lemma 5.1.4], and the corresponding statement for pseudorandom
   generators is [KGY89] (as described in [CM01, §1] and [Pap10, §1.4.2]).
2. **r = 3, and every constant r ≥ 3: an OWF exists if and only if an OWF computable in
   logarithmic space exists** (Theorem 4.7). For constant r both directions are known:
   Papakonstantinou and Yang [PY14, Corollary 1] build a streaming OWF with five passes, hence
   O(1) scans, from any OWF in logspace (the logspace uniformity this needs is [RS21, Theorem 32,
   Remark 31]), and O(1) scans compute only logspace functions by [HS08, Theorem 4.9(a)] in
   function form (Proposition 4.6). What is new is the exact threshold: no OWF at two scans
   (item 1), and three scans suffice. For the latter we lay out randomized encodings in the style
   of Kilian and of Applebaum, Ishai and Kushilevitz so that two tapes compute them in three scans
   (Theorems 4.2, 4.3); the compiler of [AIK04] from logspace functions to NC⁰₄ encodings is
   logspace-uniform (Lemma 4.4, a known result [RS21]; we include a proof of the NC⁰₄ form). The
   machine can be taken oblivious, with O(1) bits of data memory, in plain linear time (Lemma 4.8).
   Worst-case inversion at three scans is NP-hard (Theorem 4.1). Every function computed by an
   oblivious three-scan machine with O(log n) memory and O(1) data memory is inverted in time 2^{O(√T)}·poly(T) (Theorem 4.10), so at
   running time T = o(n²) no such function is 2^{εn}-secure. Conditional on Claim 4.11, of
   which only a proof sketch is given, the same holds for every three-scan function, in time
   2^{O(√T(s + t log T))}, at T = o(n²/log² n) and s = O(log n) (Corollary 4.12).
3. **Passes.** In the streaming model of Papakonstantinou and Yang [PY14], where passes are
   forward scans counted over all streams, an OWF in logspace gives a streaming OWF with 4 passes
   (one read-only and one read-write stream), and no streaming OWF has ≤ 3 passes when the
   non-input streams start blank (Theorem 5.3). [PY14, §7] state that 4 passes are optimal, and in
   the same passage that it is open whether their pass counts are optimal; we did not find a proof
   of the lower bound in [PY14] or in the thesis version [Y15]. The model of Theorem 5.3 (blank
   streams, passes counted in total) is our reading of [PY14] and [Y15]. Our proof covers output
   conventions defined by an automaton reading the streams. Its special case with a read-only input
   stream and a second stream that is only written (a logspace transducer with O(1) passes) is
   [Pap10, Lemma 5.1.4].
4. **Polylogarithmic scans.** With a polynomial time bound, a machine with r scans and O(log n)
   memory is the r-fold composition of one logspace map on configurations, hence in
   logspace-uniform FNC of depth O(r log² n) (Theorem 6.5; for O(1) memory this is Parberry's
   theorem [Par87, Cor. 3.3]). Under a subexponential hardness assumption, padding gives an OWF
   at O((ω(2n) log n)^{a/γ}) scans in linear time, for every unbounded, slowly growing ω
   (Theorem 6.4). A one-stream relative, with an additional assumption (an OWF in ⊕L/poly), is
   [Pap10, Thm 5.2.3].
5. **r = 4 and treewidth.** Run graphs of machines with at most two reversals are planar
   (Lemma 4.9), which is what drives the inverter at r = 3. At r = 4 this fails in a strong form:
   for infinitely many n there are four-scan two-tape trajectories with run graphs of treewidth
   Ω(n) and T = O(n) (Theorem 7.5, using the 3-monotone expanders of Dujmović, Sidiropoulos and
   Wood [DSW]), and, conditional on Hypothesis 7.6-H (a logspace reading of the construction of
   [DSW, §6]), one oblivious two-tape machine with O(log n) memory and four scans has such run
   graphs at every even input length n ≥ n₀ (Theorem 7.6, also using the monotone expanders of
   Bourgain and Yehudayoff [BY]); its data-flow graph and the primal graph of the 3-local function
   it computes also have treewidth Ω(n) (Theorem 7.7). So, at running time T = O(n), r = 4 is the
   least scan count at which width-based inversion analyses over these named graphs stop at
   2^{Ω(n)} (Corollary 7.9). At r ≤ 3 an oblivious machine with O(1) tapes, alphabet and data
   memory needs time Ω(n²) to compute that 3-local function, while M_P computes it with four scans
   in time O(n) (Corollary 7.9(1); unconditional at infinitely many n on the trajectories of
   Theorem 7.5, where M_P is an oblivious machine whose trajectory is given as advice, and at every
   even n, as an O(log n)-memory machine, under Hypothesis 7.6-H). For the natural candidate
   on that trajectory every machine with no data memory is inverted in 2^{⌊n/2⌋}·poly(n)
   (Theorem 7.10). A simpler four-scan trajectory, the tent, has run-graph treewidth and
   pathwidth Θ(n/log n) (Theorems 7.2, 7.3).
6. **Unconditional one-wayness against few-reversal adversaries.** If the adversary, not the
   honest machine, is bounded, one-wayness holds unconditionally. Through the encoding of
   Theorem 4.3, the lower bound of Beame, Jayram and Rudra [BJR07, Thm 2(a)] for the inner product
   gives a function g_IP, computed with O(1) scans and O(log N) memory, that every randomized
   read/write stream algorithm with a·log N reversals in total and N^{1/5−ε} memory, with O(1)
   tapes, inverts with probability at most N^{−ω(1)}; b ↦ g_IP(b, ρ) is a perfectly binding
   commitment that hides b from the same class (Theorems 8.4, 8.5; via set disjointness, a
   weaker form with constant success, not reviewed). O(log N) reversals with O(log N) memory invert it with
   probability 1, by sorting (Proposition 8.6), so its inversion reversal complexity is Θ(log N).
   The bounds hold at the sparse lengths at which [BJR07] holds.

The labels of Section 1.4 apply. The reduction of the constant-scan question to the question
whether an OWF exists in logspace is known ([PY14, Cor. 1] with [RS21], and [HS08, Thm 4.9(a)]),
and so is Lemma 4.4 [RS21]. New as far as we found, with known techniques: the exact threshold
(none at two scans, one at three), the pass lower bound of Theorem 5.3, the inverters at three
scans, the treewidth results at four scans, and the unconditional bounds of Section 8 against
few-reversal adversaries. None of the results decides whether OWFs exist;
whether an OWF exists in logspace is open.

## 1. Introduction

### 1.1 The question

A one-way function computable by a two-tape Turing machine in linear time exists if and only if a
one-way function exists at all: pad the input so that a polynomial-time computation on a short
prefix fits in linear time (Lemma 6.1 below with an unbounded number of scans). Levin makes a
related remark about the time bound of his universal function [Lev87, §5.1]: "Any simple time
bound > ‖x‖ log ‖x‖ in the definition of u works as well. One can even take O(‖x‖) if the Turing
machine model is modified slightly." Linear time on one tape is expected to be different: a
one-tape machine running in time o(n log n) has crossing sequences of bounded length, and we
expect the crossing-sequence method to invert it; we do not prove that here, and Proposition 3.1
proves the reversal-bounded analogue. This paper studies a measure between the two, the number of times the heads of
a two-tape machine change direction. A machine with few reversals reads its tapes in a few long
sweeps; it models streaming and external-memory computation [GrKS05, HS08], and with the input on a
read-only stream it is the multi-stream model in which Papakonstantinou and Yang [PY14] built
one-way functions.

We ask: what is the least number of scans r with which an O(log n)-memory machine on two tapes
can compute a one-way function, and what does each scan count buy?

### 1.2 Results

The table lists the classification. "⇔ OWF in FL" means: an OWF computable in the class exists if
and only if an OWF computable by a logspace transducer exists, for each of the usual security
notions (strong or weak, uniform or non-uniform adversaries, almost-everywhere or infinitely-often
security), each time with the same notion on both sides.

| scans r(n), O(log n) memory, t ≥ 2 tapes | OWF in the class | where |
|---|---|---|
| ≤ 2 (any t) | none; worst-case inversion, counting and unranking in polynomial time | Lemma 3.2, Cor 3.3 |
| exactly 3 (t = 2, oblivious, O(1) data memory, linear time) | ⇔ OWF in FL | Thm 4.7, Lemma 4.8 |
| any constant | ⇔ OWF in FL (known: [PY14, Cor. 1] with [RS21]; [HS08, Thm 4.9(a)]) | Thm 4.7 |
| any constant, 4 forward passes (streaming count, blank streams) | ⇔ OWF in FL (⇒ uses Prop 4.6 for the output convention of Thm 5.1, see the remark after Prop 4.6); ≤ 3 passes: none | Thm 5.1, Thm 5.3 |
| (log n)^{O(1)}, polynomial time | ⇒ OWF in logspace-uniform FNC; under a subexponential hardness assumption an OWF exists here, in linear time | Thm 6.5, Thm 6.4 |

Against a bounded adversary instead (Section 8; unconditional; reversals r counted over all
tapes as in [BJR07]; lengths as in [BJR07, Thm 2]):

| adversary: randomized read/write stream algorithms, O(1) tapes | the O(1)-scan function g_IP | where |
|---|---|---|
| r ≤ a·log N, memory N^{1/5−ε} | inverted with probability ≤ N^{−ω(1)}; b ↦ g_IP(b, ρ) a perfectly binding, hiding commitment | Thms 8.4, 8.5 |
| r = O(log N), memory O(log N), 4 tapes | inverted with probability 1 | Prop 8.6 |

Facts about the classes themselves (unconditional unless marked):
- worst-case inversion is polynomial at r ≤ 2 and NP-hard at r = 3 (Theorem 4.1);
- at r = 3 every oblivious function is inverted, counted and unranked in
  2^{O((s_d + 1)√T)}·poly(T)·2^{O(s)} (Theorem 4.10); conditional on the sketched Claim 4.11,
  every function is inverted in 2^{O(√T_max(s + t log T_max))};
- at r = 4 and T = O(n) there are two-tape trajectories whose run graphs have treewidth Θ(n)
  (Theorem 7.5; for one oblivious O(log n)-memory machine at every even n, conditional on
  Hypothesis 7.6-H, Theorem 7.6), and r = 4 is the least r with this property at T = O(n); the same
  holds for the data-flow graph and for the primal graph of a 3-local function with each input in
  ≤ 3 outputs (Theorem 7.7, Proposition 7.8);
- at r ≤ 3, every oblivious machine with O(1) tapes, alphabet and data memory that computes that
  3-local function runs in time Ω(n²), while four scans compute it in time O(n): a 3-versus-4-scan
  separation for oblivious machines (Corollary 7.9(1); unconditional at infinitely many n on the
  trajectories of Theorem 7.5; at every even n under Hypothesis 7.6-H);
- on that four-scan trajectory every machine with no data memory computes a function that is
  inverted in 2^{⌊n/2⌋}·poly(n) (Theorem 7.10);
- for the inner product on the permuted input layout of [BJR07], the encoder of Theorem 4.3 needs
  O(1) scans, while decoding it needs more than a·log N reversals at memory N^{1/5−ε}
  (Section 8.3).

### 1.3 Techniques

- *Crossing sequences on the reversing tape.* If only one head ever reverses, the other heads read
  each cell at most once. We fold them into the finite control and run the crossing-sequence
  dynamic programme over the boundaries of the reversing tape, with the input bits attached to
  the visits during which the monotone input head reads them (Section 3).
- *Randomized encodings in three scans.* Kilian's randomization of a group program has
  components that each depend on one input bit and two adjacent random group elements. We pad
  every program element to its own sweep over the input, as in [PY14, §3.2], and make the sweeps
  alternate in direction, so that each component depends on one block of the tape and the same
  column of the next block. Two tapes compute that in three scans: copy, then read the tape
  backward against its copy at a fixed offset (Section 4.2).
- *Run graphs.* Vertices are the macro-steps of a run, edges join consecutive steps and
  consecutive visits of a head to a cell. With at most two reversals this graph has a two-page
  book embedding, so it is planar, and planar separators give 2^{O(√T)} inverters (Section 4.4).
  At four scans we embed monotone expanders into the run graph (Section 7).

### 1.4 Labels and reach

We label each result by the novelty of its statement and, separately, by what it moves: *route*
(it reduces an open question to another named open question, or opens a path toward one),
*barrier* (it shows that a named class of methods cannot go further), *precision* (it sharpens a
bound or a threshold), or none. "New result (known technique)" means that we found no published
statement of it, and that its method comes from the cited sources.

| Result | Label | Reach |
|---|---|---|
| Lemma 3.2, Cor 3.3 (≤ 2 scans) | New result (known technique: crossing sequences [Hen65]; cut-based inversion as in Teng [Ten94]). Known special cases: one read-only input tape with O(1) scans and a write-only output (a logspace transducer with O(1) passes) is inverted in polynomial time by [Pap10, Lemma 5.1.4] (via NL[O(1)] = NL, [Pap10, Cor. 3.5.11]; [Pap10] reports that Allender's thesis [All85] inverts these functions in NC, not read); the pseudorandom-generator form, for one-way and finite-reversal logspace machines, is [KGY89] (as described in [CM01, §1]; not read); for one read-write stream with O(1) passes, [Y15, Thm 2.5]. Not covered by these: read-write input tapes with other tapes present (Case B in general), a monotone input head with a reversing work tape (Case A), counting and unranking | precision (lower end of the scan threshold) |
| Thm 4.1 (NP-hard at 3 scans) | New result (known technique: tableau checking as in [HS08, Thm 4.1], which shows NTime(2^t) ⊆ NST(3, O(t), 2) by the same three-scan two-tape check; new here is O(1) memory, obtained by putting the tableau in the input) | precision |
| Thms 4.2, 4.3, Cor 4.5 (encodings in 3 scans) | New result (known technique: Kilian [Kil88] and Barrington [Bar89], each as stated in [AIK04] and [PY14]; iterated commutators as in Barrington's construction; sweep padding [PY14]) | precision (moves the known O(1)-scan construction of [PY14] down to 3 scans) |
| Lemma 4.4 (logspace uniformity of the [AIK04] compiler) | Known result [RS21, Thms 28, 30, 32, Remark 31] (DLOGTIME uniformity, OWF form; the clock of Remark 31 is step 1 of our proof). Proof included for the perfect NC⁰₄ encoding form with explicit ρ, μ | none |
| Prop 4.6 (O(1) scans ⊆ FL, function form) | Decision form: known result [HS08, Thm 4.9(a)]. Function form: new result (known technique), computed inside the proof of [HS08, Lemma 4.8] | precision |
| Thm 4.7 (c) ⇒ (b) (OWF in FL ⇒ OWF at O(1) scans) | Known result [PY14, Cor. 1] (5 passes over two streams), with [RS21] for the uniformity step; up to the output convention, which [PY14] do not fix | none |
| Thm 4.7 (b) ⇒ (c) | See Prop 4.6 | precision |
| Thm 4.7 (a) (exactly 3 scans) and the threshold statement (none at ≤ 2, 3 suffices) | New result (known technique: Thm 4.2's layout with [AIK04]; Cor 3.3) | precision (exact threshold) |
| Lemma 4.8 (exact 3 scans in linear time) | New result (known technique: suffix padding) | precision |
| Lemma 4.9 (≤ 2 reversals ⇒ planar run graph) | New result (known technique: the nesting argument of [PPST83, Lemma 3.2], which partitions the arcs by tape and direction into ≤ 2t non-crossing classes; 2 pages ⇒ planar as in [CLR87, Thm 4.1]). Closest published statement: [Li85, Lemma 2], two pushdown stores give a planar computation graph (Section 11) | precision |
| Thm 4.10, Claim 4.11 (subexponential inversion at 3 scans; 4.11 is a proof sketch, not claimed, and Cor 4.12 is conditional on it) | New result (known technique: planar separators [LT79]; separator-ordered guessing as in [Li85, Thm 1] and [GKS89a]; guess-then-check-predecessors alternation as in the proof of [PPST83, Thm 3.3]) | barrier (unconditional cap on 3-scan security) |
| Thm 5.3 (4 forward passes optimal) | New result (known technique); the optimality is stated without proof in [PY14, §7] and [Y15, §2.6], and [PY14, §7] also calls the optimality of their pass counts open. Known special case: with a read-only input stream and a second stream that is only written, Thm 5.3 is [Pap10, Lemma 5.1.4] | precision |
| Lemmas 6.1, 6.2, Thms 6.3, 6.4 (padding) | New result (known technique: padding a hard function onto a short prefix, as in [Pap10, Example 5.1.1]). Closest published statement: [Pap10, Thm 5.2.3], an OWF with O(log n) space and log^{ε′} n passes over one read-only input, from a 2^{n^ε}-hard OWF and an OWF in ⊕L/poly; Thm 6.4 uses two tapes and linear time and needs no second assumption | precision |
| Thm 6.5 (phase map) | At O(1) memory: known result [Par87, Cor. 3.3]. At O(log n) memory, [HS08, Cor. 4.14] already gives uniform circuits of depth O(r³s³) for ST(r, s, O(1)). Depth O(r log² n) with O(log n) memory, as a composition of one FL map, in function form: new result (known technique: the phase simulation of [Pip79], as described in [HS08, §4.3], and [Par87], with [Bor77]) | precision |
| Prop 7.1, Thms 7.2, 7.3 (tent trajectory) | New result (known technique: multicommodity routing; de Bruijn cutwidth [RSV95]) | barrier and precision |
| Thms 7.5, 7.6 (linear treewidth at r = 4; 7.6 conditional on Hypothesis 7.6-H) | New result (known technique: [BY], [DSW], κ-fold models) | barrier (for width-based analyses; not a lower bound for inverters) and precision |
| Thm 7.7, Prop 7.8, Cor 7.9 (data-flow and primal graphs; at every even n conditional on Hypothesis 7.6-H) | New result (known technique). Prop 7.8 is not in [AMS18]; its closest published relatives are [AMS18, Thms 5, 25] (Section 11) | barrier (same scope) |
| Cor 7.9(1), last sentences (3-versus-4-scan separation: f_P is computed by the oblivious four-scan machine M_P in time O(n), and by no oblivious machine with ≤ 3 scans and O(1) tapes, alphabet and data memory in time o(n²)) | New result (known technique: Prop 7.8, Lemma 4.9), as far as searched; the reversal hierarchies of [HS08] concern decision classes and, as summarized in its introduction, do not give it; nor does [CY91] in its 1986 technical-report version, whose hierarchy needs Ω(log n) reversals (the journal version was not read; Section 11). Unconditional for f_P on the trajectories of Thm 7.5 (infinitely many n); at every even n conditional on Hypothesis 7.6-H | precision (a scan separation for oblivious machines) and barrier |
| Thm 7.10 (the 2^{n/2} fold bound) | New result (known technique: crossing-sequence dynamic programming) | precision (caps the candidate) |
| Thms 8.4, 8.5, Lemmas 8.2, 8.3, Prop 8.6 (one-wayness and hiding against a·log N-reversal read/write streams; tight at Θ(log N)) | New result (known technique: the "honest class encodes, adversary class cannot decode" shape of [DVV16]; the encoding of Thm 4.3 with the sweep padding of [PY14, §3.2]; [BJR07, Thm 2(a), Cor. 8], Lemma 8.3 being the proof of [BJR07, Thm 2(a)] without its Markov and error-reduction steps; tape merge sort as stated in [BJR07, p. 2]). We found no statement of one-wayness against reversal- or pass-bounded adversaries in [PY14], [Y15] or [Pap10], whose adversaries are polynomial-time | precision |
| Lemmas 2.2, 2.3, 7.11 (graph facts) | Known results; proofs included for completeness | none |

**What the results move.** The results are classifications and barriers built with known
techniques. They do not decide whether one-way functions exist. What they change is the form of
the question at few scans: at a constant number of scans it is the question whether OWF existence
implies an OWF in FL (known, by [PY14, Cor. 1], [RS21] and [HS08, Thm 4.9(a)]); we show that the
threshold is exactly three scans; and at four scans the width-based analyses that settle three
scans provably stop at 2^{Ω(n)} on one machine. Progress beyond this would need either a proof
that an OWF implies one in FL (or in logspace-uniform NC), or a security argument at four scans
that is not width-based; Section 10 states both as testable questions. Section 8 is of a
different kind: it is unconditional because it bounds the adversary, and it stops exactly where
the adversary can sort (Θ(log N) reversals); it says nothing about adversaries with ω(log N)
reversals.

## 2. Preliminaries

### 2.1 Machines

**Model** [HS08, Def. 2.1–2.2]. A machine M has t external read-write tapes and internal tapes of
total size s(n). Tape 1 holds the input x ∈ {0,1}^n in cells 1..n (followed by blanks); every
other external tape starts blank. Tapes are two-way infinite. A head *reverses* when it moves in
the direction opposite to its previous move; steps in which a head stays are not moves.
M is *(r, s, t)-bounded* if on every input the total number of reversals of the external heads is
at most r(n) − 1; we say M uses r *scans*. FST(r, s, t) is the class of functions computed by
(r, s, t)-bounded machines that halt on every input; **the output is the content of tape 1 at the
end, from cell 1 up to the first blank at or after cell 1** (cells ≤ 0 and cells after that blank
are ignored; other output conventions are treated in Section 5). FSTP adds a
polynomial time bound, FSTL a bound O(n) in plain machine steps. Every run of an
(r, s, t)-bounded machine has length at most n·2^{O(r(t+s))} [HS08, Lemma 2.3], so at r = O(1),
s = O(log n) the time bound is automatic.

**Macro-steps.** Steps in which no external head moves only change the internal memory. We merge
each maximal run of them with the next step that moves a head into one *macro-step*. Since M
halts, a run of stay steps from a reachable configuration has length at most 2^{O(s)}·|Γ|^t; when
we evaluate a macro-step on a configuration that no run reaches, we cut it after that many steps
and reject. T denotes the number of macro-steps. Reversal counts are not affected by merging.

**Trajectory, obliviousness, data memory.** The *trajectory* of M on x is the sequence of head
moves of its macro-steps. M is *oblivious* if the trajectory depends only on n. M has *data memory
s_d* if its internal memory, which includes the finite state, splits as a pair (c, d) with
|d| ≤ s_d such that, for every n and τ, the *control part* c after macro-step τ is the same on all
inputs of length n: c = c(n, τ). The data part d and the written symbols may depend on the input,
and c may depend on n (for example after the machine has read the blank at cell n + 1). So s_d = 0
means that no part of the state or memory depends on the input beyond its length, and c(n, τ) can
be read off a run on 0^n. (The definition is semantic: it constrains the values c takes on runs,
not the form of the transition function.)

**Realisable trajectories.** If a move function (n, τ) ↦ (head moves at macro-step τ) is
computable in space O(log n), and it does not depend on n before head 1 first reads cell n + 1,
then an oblivious machine with O(log n) memory and s_d = 0 has exactly that trajectory: one
macro-step may run the whole logspace computation on its O(log n)-bit counters. We use this for
Theorem 7.6 and for the machine M_P of Section 7.3.

**Streams** [PY14, §2; Y15, Def. 1.1]. A (p, s, t)-streaming algorithm has t streams and
memory s; stream 1 holds the input; it may make p passes in total over all streams, each pass a
left-to-right scan of one stream, and the passes over different streams need not be
synchronized. A rewind costs no pass. In Section 5 the non-input streams start blank. This model
is our reading of [PY14] and [Y15]: [Y15, Def. 1.1] does not say that the other streams start
blank, and its wording ("allow only p many unidirectional sequential passes … over them") does
not by itself fix a total count. Blank streams appear in the proof of [Y15, Thm 2.8] ("the input
is written in one external stream while the other is blank"), and the total count in the same
proof ("totally 5 passes over 2 external streams").

### 2.2 One-way functions

A function family f = (f_n) computable in polynomial time is *one-way* (strong, non-uniform,
almost everywhere) if every family of circuits of polynomial size inverts f_n on f_n(U_n) with
probability n^{−ω(1)} for all large n. The weak, uniform and infinitely-often variants are the
usual ones; every reduction below maps each variant to the same variant, keeps n fixed up to a
polynomial change of length, adds polynomial time and keeps the success probability (up to a
negligible statistical distance where stated). The order of quantifiers is: the machine (and its
constants) first, then the adversary, then n.

"An OWF in FL" means a one-way function computed by a logspace transducer. "An OWF in
logspace-uniform NC¹" means one computed by a family of fan-in-2 circuits of depth O(log n) that
a logspace transducer prints on input 1^n.

### 2.3 Graphs

tw and pw denote treewidth and pathwidth. A set X is a *1/2-balanced separator* of a graph G on N
vertices if every component of G − X has at most N/2 vertices.

**Fact 2.1** [GM09, Lemma 9]. (1) If tw(G) ≤ w then for every W ⊆ V(G) there is X with
|X| ≤ w + 1 such that every component of G − X contains at most |W|/2 vertices of W. (2) If
tw(G) > 3k then some W of size 2k + 1 has no such X of size ≤ k. (These are [GM09, Lemma 9(2)]
and [GM09, Lemma 9(1)], checked at source; there a k-separator has exactly k vertices, and a
balanced separator with fewer vertices can be enlarged to k vertices.)

**Lemma 2.2 (κ-fold models).** Let every vertex v of G have a non-empty connected branch set
β(v) ⊆ V(H), let every vertex of H lie in at most κ branch sets, and let β(u), β(v) intersect or
be joined by an edge of H for every edge uv of G. Then tw(G) + 1 ≤ κ·(tw(H) + 1).

*Proof.* From a tree decomposition (W_t) of H, put W′_t := {v : β(v) ∩ W_t ≠ ∅}. Then
|W′_t| ≤ κ|W_t|; the bags containing v form a union of subtrees indexed by the connected set
β(v), hence a subtree; and each edge uv of G lies in a bag through the shared vertex or the H-edge
between β(u) and β(v). ∎

This is a standard fact (G is a minor of H ⊠ K_κ); κ = 1 is minor-monotonicity.

**Lemma 2.3 (expansion ⇒ separators).** If |N(A) ∖ A| ≥ c|A| for every A ⊆ V(G) with
|A| ≤ N/2, where c ∈ (0, 1], then every 1/2-balanced separator of G has ≥ cN/4 vertices and
tw(G) ≥ cN/4 − 1.

*Proof.* Let X be such a separator and S a union of components of G − X of maximum size subject to
|S| ≤ N/2. If S takes every component, |X| ≥ N/2. Otherwise maximality gives |S| ≥ N/4, and
N(S) ∖ S ⊆ X gives |X| ≥ c|S| ≥ cN/4. Fact 2.1(1) with W = V gives the treewidth bound. ∎

This is [GM09, Prop. 1] up to constants. A bipartite graph on A ⊔ B with |A| = |B| = N is a
*two-sided ε-expander* if |N(S)| ≥ (1 + ε)|S| for every S inside one class with |S| ≤ N/2; then
|N(U) ∖ U| ≥ (ε/3)|U| for |U| ≤ N, and Lemma 2.3 gives tw ≥ εN/6 − 1.

## 3. At most two scans: no one-way function

**Proposition 3.1 (one external tape).** Every f ∈ FST(r, s, 1) is inverted, counted exactly and
unranked, worst case, in deterministic time 2^{O(r(s + log s))}·poly(n). In particular
r·s = O(log n) excludes OWFs of every kind.

*Proof sketch.* Fold the internal memory into the state: 2^{O(s + log s)} states. One scan
crosses each tape boundary at most once, so every crossing sequence has length ≤ r. Run the
crossing-sequence dynamic programme over the boundaries (the one in the proof of Lemma 3.2, Case
B). ∎

The separation that matters is between this and two tapes. Let g(x) := x‖x^R. At the boundary
between cells n and n + 1 the final content to the right of it, x^R, is a function of the crossing
sequence there, which takes (2^{O(s)} + 1)^{r+1} values; so g ∉ FST(r, s, 1) when r(s + 1) = o(n).
But g ∈ FST(2, O(1), 2): copy x to tape 2 while tape 1 moves forward, then let tape 2 reverse and
read x backward while tape 1 continues forward writing x^R. Tape 1 never reverses.

**Lemma 3.2 (one reversing head).** Let M be a deterministic machine with t ≥ 2 external tapes
(input on tape 1, the others blank, two-way infinite), internal memory s = O(log n), that halts on
every input. Let a set O of output places be fixed: a subset of the external tapes, each read
either as its whole final content (y_k on cells 1..|y_k|, blank elsewhere) or as in FST (y_k on
cells 1..|y_k| and a blank on cell |y_k| + 1, all other cells free), or a one-way write-only
output tape. Let A_n be the set of x ∈ {0,1}^n on whose run at most one external head ever reverses, and
that head makes at most r = O(1) scans. Given (1^n, (y_k)_{k∈O}) one can, in deterministic time
poly(n),
- decide whether some x ∈ A_n has output y, and find one;
- count such x exactly, and unrank them in lexicographic order.

Exact uniform sampling of preimages is Las Vegas polynomial time.

*Proof.* Call a head *monotone* on a run if it never reverses.

*Step 0 (monotone non-input tapes fold).* A monotone head on a tape j ≠ 1 moves only onto cells it
has never visited, which are blank, and never returns to a cell it has left. So the only relevant
content of tape j is the scanned cell: replace the tape by one symbol of finite control (a factor
|Γ|). If tape j is an output place, its written cells are final when left; they are checked
against y_j in order, with a counter of the cells written so far (O(log n) bits, since every head
position is polynomially bounded, below). The control also carries one direction bit per head
(unset, left, right), so that "this head is monotone" is a local check.

*Tape lengths.* Let F be the number of configurations of the folded control together
with the scanned symbols; F = 2^{O(s)}·poly(n), since the folded control carries O(log n)-bit
position counters, and F = poly(n) at s = O(log n). Here the input cells 1..n of tape 1 count as visited from the start
(they are never-visited by the head but not blank, so a repeated configuration on them is not a
loop); this is why the bound below starts from n + 2 visited cells. A maximal stretch of steps
in which every moving head is on a never-visited blank cell repeats a configuration within F
steps unless it ends, and a repeat is an infinite loop, which totality excludes. Within one scan each head passes every previously visited
cell at most once. So each scan adds at most F·(t·U + 1) new cells to the U visited before it,
and the visited length after r scans is ≤ (tF + 1)^r·(n + 2) = poly(n) at r = O(1),
s = O(log n).

*Case B: every head other than head 1 is monotone.* After Step 0 the machine has one external
tape. A *record* at the boundary between tape-1 cells c and c + 1 is the folded control state
after a crossing, together with the number of reversals of head 1 so far (≤ r). The head crosses
each boundary at most once per scan, so a crossing sequence has at most r records, with
alternating directions. For each cell c a *local check* takes the crossing sequences at its two
boundaries, guesses the cell's initial content (x_c for 1 ≤ c ≤ n, blank otherwise), simulates
the visits of head 1 to c in time order (each visit enters from the next unread record on one side
and must leave with the next unread record on the side it moves to), and accepts if the final
content of c equals y_1[c] (if tape 1 is an output place; under the FST reading only cells
1..|y_1| + 1 are compared, with a blank required at |y_1| + 1, by cell index). The weight of the check is the number of
initial contents for which it accepts. Layering the boundaries and taking weighted path sums
counts the pairs (x, run) with x ∈ A_n and output y; by determinism this is the number of such
x [Hen65]. (A consistent family cannot contain a closed chain of visits detached from the run that
starts at the initial record: such a chain on one tape would have to reverse, and the reversal
counter in the records strictly increases along it.) The number of crossing sequences is 2^{O(r(s + log r))}, so the programme
runs in polynomial time.

*Case A: head 1 is monotone and one head j ≠ 1 reverses.* Fold every other tape by Step 0. The
programme now runs over the boundaries of tape j. A record is (folded state, the position p of
head 1, the content of the tape-1 cell under head 1, the reversal count of head j). Head 1 never
reverses, so it *arrives* at each input cell at most once; at that moment x_p is read, and we
attach x_p to the visit of head j during which the arrival happens. The local check at a tape-j
cell c simulates the visits of head j to c in time order; while head j stays on c, head 1 may
advance across many input cells. For fixed entry and exit records of a visit, and fixed contents
of cell c before and after it, the number κ of input segments x_{p_in+1..p_out} that drive the
visit between them is a path count in a layered graph with (p_out − p_in + 1)·2^{O(s)} nodes; each
tape-1 cell is checked against y_1 when head 1 leaves it, since it is never visited again (under
the FST reading only cells 1..|y_1| + 1, located by head 1's position counter). At the halting
cell, the never-visited input cells beyond head 1's final position are forced to equal y (under
the FST reading, only those up to cell |y_1| + 1). If tape 1 is not an output place, each
never-visited input cell is unconstrained and contributes a factor 2 to the count (and, under
the FST reading, so does each never-visited input cell beyond cell |y_1| + 1).
Consecutive visits consume consecutive segments of input positions, so the segments tile [1, n]
with no gap or overlap; by induction on time, a consistent family of crossing sequences with
consistent segments is exactly the run of the x they spell. Records have O(s + log n) bits, so
the programme runs in polynomial time.

*Combining.* Let P_j be "every head other than head j is monotone, and head j makes ≤ r scans",
and P_∅ "all heads are monotone". Then A_n = P_1 ∪ … ∪ P_t and P_i ∩ P_j = P_∅ for i ≠ j, so the
count is Σ_j #P_j − (t − 1)·#P_∅, each term computed by the programme of Case A or B with the
corresponding monotonicity checks. Finding and unranking fix x_1, …, x_i one at a time and
recount. ∎

For general r the same proof gives time 2^{O(r(rs + log n))}·poly(n). A sharper bound with
r·(s + log n + log r) in the exponent is in Section 9.

**Corollary 3.3 (no OWF at two scans).** Every function in FST(2, O(log n), t), for every t, is
inverted, counted and unranked in deterministic polynomial time, worst case. Hence no function
computed with at most two scans and O(log n) memory is one-way in any of the senses of
Section 2.2.

*Proof.* Two scans allow one reversal in total, so at most one head reverses, with ≤ 2 scans:
A_n = {0,1}^n in Lemma 3.2, with tape 1 as the output place under the FST reading. ∎

The class of Lemma 3.2 strictly contains the one-tape class of Proposition 3.1: x ↦ x‖x^R is in
the first and not the second. In streaming terms, Lemma 3.2 says that O(1) passes over any number of
streams with O(log n) memory compute no OWF if only one stream is ever rewound. This is consistent
with [PY14, Theorem 8], whose four-pass construction rewinds both streams.

*Known special cases.* When tape 1 is read-only, its head makes O(1) scans and the output goes to
a write-only tape (a logspace transducer with O(1) passes over its input), polynomial-time
inversion is [Pap10, Lemma 5.1.4], proved there from NL[O(1)] = NL [Pap10, Cor. 3.5.11]; the
pseudorandom-generator form of this case (range recognition in polynomial time for one-way and
finite-reversal logspace machines) is [KGY89], as described in [CM01, §1] (Section 11). The
general form of Lemma 3.2 adds read-write tapes, Case A (a monotone input head with a reversing
work tape, which is what x ↦ x‖x^R uses), and exact counting and unranking.

## 4. Three scans

### 4.1 Worst-case hardness

**Theorem 4.1.** For every language L ∈ NP there is f ∈ FST(3, O(1), 2) such that a worst-case
inverter for f, on outputs of a fixed form, solves the search problem of L. So worst-case
inversion in FST(3, O(1), 2) is in polynomial time only if P = NP.

*Proof.* Let N be a one-tape nondeterministic machine for L with configurations of length
L′ = |φ|^c and k = |φ|^c steps; accepting configurations repeat until step k. The input is
x = β·P·#·C_0#C_1#…#C_k, where β is one bit and P is φ padded to length L′; symbols other than β
are coded in blocks of O(1) bits; any other shape is malformed. Scan 1 copies tape 1 to tape 2.
In the backward phase both heads move left: tape 2 reverses first and moves alone to the previous
separator (scan 2), then tape 1 reverses (scan 3), so that tape 2
reads C_i[j−1..j+1] (a three-cell window in memory) while tape 1 reads C_{i+1}[j]. The machine
checks that the separators coincide (this forces equal lengths), that C_k is accepting, that each
C_{i+1}[j] follows from its window by N's transition relation, and that C_0 is the initial
configuration on P; behind its head tape 1 overwrites C_0 # … # C_k with 0s, each cell read once
before it is erased. It then writes on β the bit b = 1 iff every check passed. Each head reverses
once: r = 3, and the memory is O(1). On y = 1·P·#·0^{|W|} a preimage is an accepting tableau;
|P| and |W| are read off y and fix L′ and k. ∎

The construction adapts the tableau check of [HS08, Thm 4.1]. With Corollary 3.3: worst-case
inversion with two tapes is polynomial at r ≤ 2 and NP-hard at r = 3. If P = NP, every r = O(1)
is polynomial and there is no worst-case threshold.

### 4.2 Randomized encodings in three scans

A *randomized encoding* of f is a function ĝ(x, ρ) with a decoder B and a simulator S such that
B(ĝ(x, ρ)) = f(x) for all x, ρ (perfect correctness) and S(f(x)) is distributed as ĝ(x, U)
(perfect privacy) or within negligible statistical distance of it (statistical privacy). If f is
one-way and ĝ is perfectly correct and statistically private, with efficient evaluation,
decoding and simulation, then ĝ, as a function of (x, ρ), is one-way [AIK04, Lemma 5.2]: given
y = f(x), sample z ← S(y) and run an inverter of ĝ on z; a preimage (x′, ρ′) has
f(x′) = B(z) = f(x).

**Group programs.** Let UT₅(F₂) be the group of upper unitriangular 5×5 matrices over F₂ (order
2¹⁰; an element is 10 uniform bits). With A_k(a) := I + a·E_{k,k+1} and [X, Y] := XYX⁻¹Y⁻¹,
iterated commutators give [[[A₁(a), A₂(b)], A₃(c)], A₄(d)] = I + abcd·E₁₅. So every monomial of at
most 4 variables has a program of length ≤ 22 with product I + m(x)·E₁₅, and, since I + E₁₅ is
central, the concatenation of the programs of the monomials of a 4-junta h (padded to the fixed
length L = 16·22 = 352; a 4-junta has at most 16 monomials, the constant one included, and each has a program of length ≤ 22) has product I + h(x)·E₁₅. This replaces the group S₅ of [Bar89] by a 2-group, in
which uniform elements are sampled exactly. Every A_k(a) is its own inverse, so each program
element is A_k(a), with a one input bit or the constant 1, or the identity (padding).

**Kilian's randomization** [Kil88], as stated in [AIK04, §2] and [PY14, §3.1]. For a
program e₁, …, e_ℓ output (e₁R₁, R₁⁻¹e₂R₂, …, R_{ℓ−1}⁻¹e_ℓ) with independent uniform R_j. For
fixed x the map (R_j) ↦ (c₁, …, c_{ℓ−1}) is a bijection and c_ℓ is fixed by the product. The decoder
multiplies and reads entry (1, 5); the simulator draws c₁, …, c_{ℓ−1} uniformly and sets c_ℓ by
the product.

**Sweep layout.** Let g : {0,1}^n → {0,1}^m have every output depending on ≤ 4 inputs, with a
logspace description (n, b) ↦ (inputs and truth table of output b). Each program element (b, τ)
gets its own *sweep* over the input positions i = 0..n−1: at i = pos(b, τ) it applies e_{b,τ}(x_i),
elsewhere the identity ("a permutation branching program … recognizes exactly the same function
after inserting dummy instructions" [PY14, §3.2]). We make even sweeps run 0 → n−1 and odd sweeps
n−1 → 0, so consecutive sweeps meet at the same input position, the *turning position*
p(τ) := n − 1 for even τ and p(τ) := 0 for odd τ. There is one chain per output b: the elements
(b, τ, i) in sweep order form one program of length nL, and there is no link between the last
sweep of b and the first sweep of b + 1. (One chain over all b would encode only ⊕_b g_b(x), since
its product would be I + (Σ_b g_b(x))·E₁₅.) Each link of each chain carries an independent uniform
R, and the decoder multiplies each chain and reads its entry (1, 5). The *component* at (b, τ, i)
is R_prev⁻¹·e_{b,τ,i}(x_i)·R_next, where R_prev and R_next are the links before and after (b, τ, i)
in its chain (the identity at the two ends of the chain).

The tape layout is: 10 padding cells (cells 1..10), then blocks i = 0..n−1 of width W = 20mL + 1.
Block i consists of mL *columns* of 20 cells, one for each (b, τ), in lexicographic order of (b, τ)
from left to right, followed by one cell holding x_i. Column (b, τ) of block i holds two 10-cell
slots: the *link slot* S(b, τ, i) and the *turn slot* T(b, τ, i).
- For i ≥ 1, S(b, τ, i) holds the link between the elements of sweep (b, τ) at positions i − 1
  and i (whichever of the two comes first in the sweep).
- For τ ≥ 1, T(b, τ, p(τ − 1)) holds the link between the last element of sweep (b, τ − 1) and
  the first element of sweep (b, τ), both at position p(τ − 1).
- All other slots (S(b, τ, 0), T(b, 0, i), and T(b, τ, i) for i ≠ p(τ − 1)) are dummy inputs,
  ignored by ĝ. So every link is stored exactly once.

From the definition of the sweeps, R_prev and R_next of (b, τ, i) are as follows. For even τ:
R_prev = S(b, τ, i) if i ≥ 1, T(b, τ, 0) if i = 0 < τ, the identity if i = τ = 0; R_next =
S(b, τ, i + 1) if i ≤ n − 2, T(b, τ + 1, n − 1) if i = n − 1 and τ < L − 1, the identity otherwise.
For odd τ: R_prev = S(b, τ, i + 1) if i ≤ n − 2, T(b, τ, n − 1) if i = n − 1; R_next = S(b, τ, i) if
i ≥ 1, T(b, τ + 1, 0) if i = 0 and τ < L − 1, the identity otherwise. Hence component (b, τ, i)
depends only on
(i) x_i;
(ii) the two slots of its own column (b, τ) in block i;
(iii) the turn slot T(b, τ + 1, i) of the next column to the right in block i (used only when
(b, τ, i) ends its sweep and τ < L − 1);
(iv) the link slot S(b, τ, i + 1) of the same column of block i + 1, at offset W (used only when
i ≤ n − 2).

**Theorem 4.2.** Let g have output locality 4 (any constant k works, with UT_{k+1}(F₂)) and a
logspace description. Then ĝ above is a perfectly correct, perfectly private randomized encoding
of g with linear-time decoder and simulator, and ĝ is computed by an oblivious machine in
FST(3, O(log N), 2) with data memory s_d = O(1), where N = Θ(n·m) is the input length of ĝ. The
same machine with a forward schedule uses two forward passes on each tape.

*Proof.* *Encoding.* For fixed x, each chain is Kilian's randomization of a program with product
I + g_b(x)·E₁₅, so the map from its links to its first nL − 1 components is a bijection and the
last component is fixed by the product. The decoder multiplies each chain and reads entry (1, 5);
the simulator draws the first nL − 1 components of each chain uniformly and sets the last by the
product. Both run in linear time. The machine below writes the components at fixed positions
with constants elsewhere (a fixed injection plus constant padding); the decoder first extracts the
components and the simulator pads its output in the same way, so all three properties carry over.

*Schedule.* Number the cells 1..N with N = 10 + nW. Scan 1: both heads move right from cell 1 to
the first blank, cell N + 1, and tape 2 copies tape 1. At the blank the machine knows N and computes
n, m, L and W in space O(log N) (at a length N that is not of this form, it uses the convention of
Corollary 4.5: the extra cells are at the right end and get the constant 0 in scan 2). Scan 2: head
1 reverses and moves left alone over block n − 1, cells N..N − W + 1; head 2 stays on cell N + 1.
Scan 3: when head 1 moves from cell N − W + 1 to cell N − W, head 2 reverses and moves to cell N;
from then on both heads move left one cell per macro-step, head 2 exactly W cells right of head 1,
until head 1 has scanned cell 1. Each head reverses once, so r = 3. Tape 2 is never written after
scan 1, so whenever head 1 is on a cell of block i ≤ n − 2, head 2 is on the same cell of block
i + 1, which holds its input value.

*Reading.* Head 1 meets block i from the right: first x_i, which it stores, then the columns from
(m − 1, L − 1) down to (0, 0). In column (b, τ) head 1 reads the two slots of the column, and head 2
(if i ≤ n − 2) reads S(b, τ, i + 1). A register TR holds the turn slot of the column processed just
before, which is T(b, τ + 1, i) if (b, τ + 1) is a column. So when head 1 has read the leftmost cell
of column (b, τ), the inputs (i)–(iv) of component (b, τ, i) are in data registers. Which of them
are used, and the element e_{b,τ,i}(·), are functions of (n, b, τ, i), computed by the control in
O(log N) space from the description of g. The machine computes the component (two products in UT₅),
appends its 10 bits to a FIFO buffer, and copies T(b, τ, i) into TR.

*Writing.* In every macro-step of scans 2 and 3, head 1 reads the scanned cell and overwrites it
with the first bit of the FIFO as it was at the start of the step (removing that bit), or with 0 if
the FIFO was empty; it then moves left. So every cell is read before it is overwritten, in the same
step. The 10 bits of component (b, τ, i) are written onto the next 10 cells head 1 scans after the
leftmost cell of column (b, τ): the right half of the column to its left; for column (0, 0) of
block i ≥ 1, the cell x_{i−1} and 9 cells of column (m − 1, L − 1) of block i − 1; for column (0, 0)
of block 0, which occupies cells 11..30, the padding cells 10..1. Consecutive appends are at least
20 macro-steps apart and the FIFO is emptied 10 macro-steps after each append, so it never holds
more than 10 bits. The times of appends and writes depend only on N, so the cell receiving each
component bit is given by a fixed injection π_N, and every other cell of 1..N receives 0. Head 1
scans every cell 1..N in scans 2–3 and never writes on cell N + 1, so the output is the string of
length N with the components at the positions π_N and 0 elsewhere. No input bit of ĝ (an x_i, a
link or a dummy slot) survives on tape 1.

*Memory.* The control part c holds the counters (block, column, position in the column, the head
offset), n, m, L, W, and the logspace computation of e_{b,τ,i} and of the case distinctions; all of
these are functions of (N, τ), and so is the trajectory: M is oblivious. The data part holds x_i,
the two slots of the current column, the slot read by head 2, TR, the FIFO and the work space of
two products in UT₅: O(1) bits, so s_d = O(1).

*Forward schedule.* Mirror the layout (cells numbered from the right end, blocks and columns in
reverse order). Pass 1 on each tape copies tape 1 to tape 2; both heads rewind (a rewind is not a
pass in the streaming count); pass 2 on each tape runs the reading and writing above with both
heads moving right, head 2 trailing head 1 by W cells (it starts once head 1 has passed the first
block). The argument is the mirror image
of the one above.

Ignored dummy inputs do not affect one-wayness: an inverter for ĝ′(u, z) := ĝ(u) gives one for ĝ
with the same success. ∎

*Read-only input.* Swapping the roles of the tapes gives a machine that never writes tape 1: copy
in scan 1, then tape 2 leads backward and tape 1 trails at offset W, and the output is written on
tape 2 (so this variant computes ĝ with output place tape 2, one of the conventions of Section 5,
and is outside FST as defined in Section 2.1). This is the "1 RO & 1 RW" stream configuration of [PY14, Table 2]. The machine learns N at
the first blank, so it is uniform.

**Theorem 4.3 (Barrington route).** Let f be computed by a logspace-uniform family of fan-in-2
circuits of depth ≤ c·log n. Then f has a perfectly correct, statistically private randomized
encoding, with a probabilistic polynomial-time simulator and a linear-time decoder, computed by an
oblivious machine in FST(3, O(log N), 2) with s_d = O(1); the read-only variant and the forward
version with 2 + 2 passes also hold.

*Proof sketch.* Use Barrington's width-5 programs over S₅ [Bar89] of length 4^{c⌈log n⌉} (the
length 4^d as quoted in [PY14, Thm 2]; [Bar89] itself not read)
in the layout above. Instruction τ of output b is found by a walk down the circuit steered by the
base-4 digits of τ, with the current gate, its target 5-cycle, a NOT-suffix and the digit position
in O(log n) bits; a child is found by rerunning the circuit generator; OR and other fan-in-2 gates
are fixed gadgets of constant depth; shallow leaves are padded with identities. ([Y15, p. 34]
asserts the logspace-uniform case without proof; [BIS90] treat DLOGTIME uniformity.)
Uniform elements of S₅ are sampled online by rejection from 7-bit chunks of a slot of 7κ cells,
κ = ⌈log² n⌉, with the identity on failure: per element the distance from uniform is ≤ 2^{−4κ},
in total ≤ N·2^{−4κ}, negligible. Correctness is perfect because the chain telescopes for every
choice of the R's. The simulator draws c₁, …, c_{ℓ−1} with the same sampler and fixes c_ℓ by the
product; its output is within 2N·2^{−4κ} of the real encoding. The machine is the one of
Theorem 4.2 with 7-bit components, slots of 7κ cells and 7 padding cells: the sampler runs online
while a slot is read, and the FIFO bound is unchanged because a column has 14κ ≥ 7 cells. ∎

**This is known.** Ren and Santhanam [RS21, §3.7] state (Theorem 28, attributed to [AIK04]) that
the randomized encoding P_CMD of the ⊕L-complete problem CMD is "computable in DLOGTIME", with
output distribution exactly uniform over the strings with the same value; (Theorem 30) "CMD is
⊕L-complete under projections", with DLOGTIME-computable projections; (Remark 31) that the
published proof "does not show that the projections are DLOGTIME-uniform. In particular, the
reduction needs to calculate the topological order of the underlying (parity) branching program",
and that "We can fix this issue by adding a clock to the log-space Turing machine"; and (Theorem
32, attributed to [AIK04]) "Suppose there is a one-way function computable in ⊕L. Then there is a
one-way function computable in DLOGTIME." The one-way function that [RS21, Thm 32] builds is the
[AIK04] encoding P_CMD composed with the projections of [RS21, Thm 30]; each output of P_CMD reads
≤ 4 bits of its instance and randomness [AIK04], and projections preserve this, so it is 4-local
(the general claim "DLOGTIME
implies constant locality" depends on the index-tape convention of the DLOGTIME model, and we do
not use it). Its index map (n, o) ↦ (inputs and truth table of output o) is logspace-computable.
So [RS21, Thm 32] already gives what Corollary 4.5 uses, with constant locality, which Theorem 4.2
accepts. [RS21] define one-way functions against uniform PPT
adversaries [RS21, Def. 21]; the construction is a perfect randomized encoding, so [AIK04,
Lemma 5.2] transfers the other notions of Section 2.2. We include a proof of the exact form we
use, a perfect encoding of locality exactly 4 with explicit ρ and μ. Its step 1 is the clock of
[RS21, Remark 31].

**Lemma 4.4 (the [AIK04] compiler is logspace-uniform; known [RS21]).** Let f ∈ FL be computed by a logspace
transducer M. Then there is F : {0,1}^n × {0,1}^{ρ(n)} → {0,1}^{μ(n)} such that
(i) F is a perfect randomized encoding of f in the sense of [AIK04];
(ii) every output bit of F depends on at most 4 input bits;
(iii) n ↦ (ρ(n), μ(n)), and (n, o) ↦ (the input indices of output o and its truth table), are
computable in space O(log n).

*Proof sketch.* W.l.o.g. f is length-regular: a padded transducer M′ writes f(x)‖1‖0^{ℓ(n)−|f(x)|−1}
with ℓ(n) := (number of configurations of M) + 1, which is logspace-computable. (i) is the
construction in the proof of [AIK04, Thm 4.18] (Lemmas 4.15, 4.17 and the composition and
concatenation lemmas); the work is (ii)–(iii).
1. *Branching program of output bit j.* Nodes are s, the triples (τ, c, k) with τ ≤ T :=
   |Conf_n|, c a configuration of M′ without the output tape and k the number of output symbols
   written so far, and t. Edges go from (τ, c, k) to the successor configuration for each value of
   the scanned input bit, labelled by that literal; the step that writes output symbol j goes to t
   if it writes 1 and has no edge if it writes 0. Nodes are numbered so that every edge goes up, as
   [AIK04, Fact 4.13] requires. M′ is deterministic, so the number of s–t paths mod 2 is f_j(x).
   Each entry of the adjacency matrix is computed from (n, j, u, v) by decoding u, v and simulating
   one step of M′ on an O(log n)-bit configuration.
2. *[AIK04, Lemma 4.15] by index.* Entry (a, b) of R₁L(x)R₂ is written as the sum over all
   (k, l), zero terms included, of R₁[a, k]·L[k, l]·R₂[l, b]; each term depends on ≤ 3 input bits,
   and its indices and truth table are computed from (n, j, a, b, k, l) in space O(log n). Including
   zero terms makes the term list independent of the program's sparsity.
3. *[AIK04, Construction 4.16, Lemma 4.17] by index.* Each sum T₁ + … + T_K is encoded by
   T_i − r_i and the telescoping chain r₁ − r′₁, r′_{i−1} + r_i − r′_i, …, r′_{K−1} + r_K: locality
   ≤ 4.
4. *Layout.* Inputs and outputs are ordered lexicographically by their indices; every offset is a
   sum or product of O(log n)-bit numbers, and ρ, μ are explicit increasing polynomials. ∎

**Corollary 4.5 (OWF at three scans from an OWF in FL).** If an OWF in FL exists, then an OWF
exists in oblivious FST(3, O(log N), 2) with s_d = O(1), for the same security notion. Without
a uniform compiler (Lemma 4.4 or [RS21, Thm 32]), the same holds from an OWF in logspace-uniform
NC¹ (Theorem 4.3).

*Proof.* F of Lemma 4.4 is one-way by [AIK04, Lemma 5.2]; apply Theorem 4.2 to F. (Equivalently,
apply Theorem 4.2, with k the locality, to the DLOGTIME OWF of [RS21, Thm 32].) Each step keeps n
fixed up to a polynomial, adds polynomial time and keeps the success probability. Lengths: pad the
number of outputs to be non-decreasing (extra constant outputs), so that n ↦ N(n) is injective;
at a length N not of the form N(n), use the largest n with N(n) ≤ N and treat the remaining cells
as ignored inputs at the right end. This covers almost-everywhere and infinitely-often security
alike. ∎

**Remark (sharpness; conditional).** The encoding has length N ≥ Θ(n²) once m ≥ n. If some logspace-uniform
NC⁰ function with m = O(n) outputs were 2^{εn}-secure, its encoding would be 2^{Ω(√N)}-secure;
Theorem 4.10 caps every oblivious three-scan function with s_d = O(1) at 2^{O(√N)}. So, under
that assumption, the cap is tight up to the constant.

### 4.3 The converse, and linear time

**Proposition 4.6 (constant scans compute only FL functions).** FST(O(1), O(log n), O(1)) ⊆ FL:
every f computed with r scans, memory c·log n and t tapes, with r, c, t constants, is computed by a
logspace transducer.

*Proof.* [HS08, Thm 4.9(a)] gives ST(O(1), O(log n), O(1)) ⊆ L for languages (from their Lemma
4.8, whose proof computes the content of each cell after each reversal in space O(r²s)). The bit
graph {⟨x, i, b⟩ : cell i of tape 1 holds b at the end}, with b ∈ {0, 1, blank}, is decided with
r + 5 scans and O(log n) memory: scan the input, reject malformed or over-long indices, return,
run M, walk to cell i. A logspace transducer then prints cells i = 1, 2, … by deciding the bit
graph, and stops at the first blank. ∎

The same proof gives the function form for the other output conventions used in this paper,
for example the content of tape 2 (as in the read-only variant of Theorem 4.2 and in
Theorem 5.1): the bit graph of that output place is decided in the same way, walking on the
output tape instead of tape 1. With the pass-to-scan reduction in the proof of Theorem 5.3, this
gives the direction "a streaming OWF with O(1) passes ⇒ an OWF in FL" in the table of
Section 1.2.

**Theorem 4.7 (classification).** For each security notion of Section 2.2, the following are
equivalent:
(a) an OWF exists in FST(3, O(log n), 2), indeed computed by an oblivious machine with s_d = O(1);
(b) an OWF exists in FST(O(1), O(log n), O(1));
(c) an OWF exists in FL.

Hence the least r such that an OWF is computed with r scans and O(log n) memory is 3 if an OWF in
FL exists, and no r = O(1) works otherwise. Moreover "∃ OWF ⇒ ∃ OWF at O(1) scans" is equivalent
to "∃ OWF ⇒ ∃ OWF in FL".

*Proof.* (a) ⇒ (b) is immediate; (b) ⇒ (c) is Proposition 4.6 applied to the same function; (c)
⇒ (a) is Corollary 4.5. The least r is ≥ 3 by Corollary 3.3. ∎

*Credit.* (b) ⇔ (c) is known. (c) ⇒ (b) is [PY14, Cor. 1]: "A streaming one-way function exists
if a one-way function exists in Logspace", with five passes over two streams, hence O(1) scans,
up to the uniformity step closed by [RS21] and the output convention, which [PY14] do not fix.
(b) ⇒ (c) is the function form of [HS08, Thm 4.9(a)] (Proposition 4.6). What Theorem 4.7 adds is
(a), that three scans suffice, and with Corollary 3.3 that the threshold is exactly three.

**Lemma 4.8 (exact three scans in linear time).** In Theorem 4.7(a) the machine can be taken to
run in time O(n) in plain machine steps.

*Proof.* Let ĝ be the encoding of Corollary 4.5 on its admissible lengths 𝒩, and d a constant
such that its backward phase, and the computation of its parameters from bin(N), take ≤ N^d steps
at length N. Put m(n) := max{N ∈ 𝒩 : N ≤ n^{1/d}} and f′(x) := x_{1..n−m}‖ĝ(x_{n−m+1..n}). Scan 1
copies all of tape 1 to tape 2 and counts n; at the first blank it computes m(n) by binary search
in o(n) steps. Then the backward phase of Theorem 4.2 runs on the suffix, starting at the right
end where scan 1 left both heads; the prefix is never visited again. Tape 1 changes direction once
and tape 2 once (a stay is not a reversal): r = 3, time O(n). Since N(n′ + 1) ≤ N(n′)^e for a
constant e, m ≤ n ≤ poly(m), and inverting f′ at length n with the prefix fixed inverts ĝ at
length m; uniform adversaries enumerate the poly(m) lengths n with m(n) = m. Every large m ∈ 𝒩 is
m(n) for n = m^d, so infinitely-often security transfers. ∎

At r = O(1), FST(O(1), O(log n), O(1)) is a strict subclass of FL: it does not contain the AC⁰
problem Short-Set-Equality [HS08, Remark 4.12]. Theorem 4.7 says that this strict subclass
still carries an OWF whenever FL does.

### 4.4 Security caps at three scans

**Run graph.** Fix M and x. The *run graph* G_x has the macro-steps 0..T−1 as vertices, an edge
between consecutive steps, and, for every tape j, cell c and consecutive visits [s₀, e₀], [s₁, e₁]
of head j to c, an *arc* (e₀, s₁). The arc carries the symbol written at the end of the first
visit and read at the start of the second.

**Lemma 4.9 (pages ≤ reversals).** Let ρ be the total number of head reversals on x. Then G_x has
a book embedding with the steps in time order on the spine and at most max(1, ρ) pages. If ρ ≤ 2,
G_x is planar.

*Proof.* Between two consecutive visits of head j to c the head leaves c and returns, so some
reversal of head j lies between them; assign the arc to the first such reversal. Two arcs on the
page of one reversal R, at cells c < c′ (head moving right before R, say), satisfy
e₀(c) < e₀(c′) < s₁(c′) < s₁(c): after leaving c′ the head stays right of c′ until it returns
there, and must pass c′ before reaching c. So the arcs of a page are nested and do not cross. Path
edges cross nothing. A two-page book embedding is planar: one page above the spine, one below. ∎

No obliviousness is used: Lemma 4.9 holds for every run of every machine.

**Run CSP.** For a fixed trajectory π, put a variable at each step (state, memory, scanned and
written symbols), with constraints along path edges (the transition), along arcs (the symbol read
equals the symbol last written), at first visits of input cells (a free input bit), at last
visits of tape-1 cells (the output), and at the ends. A satisfying assignment is exactly the run
of M on an x with trajectory π and output y (induction on time, by determinism). Input cells
that the run never visits carry no variable: those inside the output region are fixed by y, and
each of the u never-visited input cells beyond it is free. So the number of solutions, times 2^u,
is #{x : trajectory π, f(x) = y}.

**Theorem 4.10 (oblivious machines).** Let M be oblivious with at most two reversals in total
(any number of tapes), memory s, data memory s_d and T macro-steps. Given (1^n, y), one can decide
whether y has a preimage, find one, count the preimages exactly and unrank them, in deterministic
time 2^{O((s_d + 1)√T)}·poly(T)·2^{O(s)}.

*Proof.* The trajectory and the control part c(n, τ) of the memory are read off a run on 0^n. The
run graph is planar (Lemma 4.9), so it has a tree decomposition of width O(√T) found in time
poly(T) by recursive planar separators [LT79]. With c fixed, each variable of the run
CSP has 2^{s_d + O(1)} values, so the standard dynamic programme over the decomposition
counts the solutions in the stated time (the programme of [Fre90] for solving tree-structured
CSPs, with sums in place of existence). Find and unrank by fixing input bits
and recounting. ∎

**Claim 4.11 (every machine; proof sketch, not claimed).** Let M have t tapes, memory s, at most two reversals on every
input, and at most T_max(n) macro-steps, with T_max computable within the bound. Given (1^n, y),
one can decide whether y has a preimage and find one in deterministic time
2^{O(√T_max·(s + t log T_max))}. Counting is not claimed.

*Proof sketch.* The run graph is not known in advance, so we guess a separator rather than the
trajectory. A *record* of step τ is (τ, state, memory, head positions, scanned and written
symbols, moves, and for each head whether it moved at τ − 1): O(s + t log T) bits. Let C be a set
of steps containing 0, T − 1 and every step at which a head reverses; the *gaps* are the maximal
intervals of steps outside C. *Key fact:* from the records of C alone one can locate both ends of
every arc of any trajectory that agrees with these records and reverses only at steps of C (each
end is a step of C or lies in a named gap), and no arc has both ends in one gap: inside a gap every
head sweeps monotonically between two recorded positions, which fixes its visits, and two visits
of one cell are separated by a reversal. The algorithm is a recursive AND–OR search. At the top it
guesses T, the ≤ 2 reversal steps and the records of {0, T − 1} and those steps. At a node with
step set A it guesses a set C′ ⊂ A of ≤ c√|A| steps, their records and a side for every gap, and
checks from records only that no arc joins the two sides, that both sides have ≤ 2|A|/3 steps,
that every constraint between two known steps holds, and that the guessed moves respect the
directions fixed at the top; it then recurses on both sides. Soundness: in an accepting tree each
edge of the assembled run graph is checked at the lowest common ancestor of the nodes where its
ends were guessed (or rejected there by the side check). Completeness: the true run graph is
planar, so each induced subgraph has a Lipton–Tarjan separator of size O(√|A|). The cost
recurrence gives 2^{O(√T(s + t log T))}. ∎

The sketch does not write out the definition of the known steps, the representation of the step
set A as a union of gaps, or the cost recurrence; the full proof is longer than this sketch, and we
do not claim Claim 4.11 beyond it. Every statement below that uses Claim 4.11 is marked
conditional.

*A route to a full proof (not carried out).* At most two reversals means that either one head
reverses twice, or two heads reverse once each. Runs of the first kind satisfy the hypothesis of
Lemma 3.2 (at most one head reverses, with ≤ 3 scans), so the inverter of Lemma 3.2 handles them
in polynomial time; the search then needs to meet only runs of pattern (1, 1). There each tape
carries a single nested family of arcs, the key fact becomes a statement about two sweeps per
head, and the top-level guess is the two reversal records. The cost recurrence should close by
the invariant that the records a node inherits are the separator vertices of its ancestors,
whose sizes form a geometric series, so that a node holds O(√T) records in total.

**Corollary 4.12.** (a) (Unconditional, from Theorem 4.10.) No function computed by an oblivious
machine with three scans, data memory s_d, memory s = O(log n) and T = o(n²/(s_d + 1)²)
macro-steps is 2^{εn}-secure, for any ε > 0. (b) (Conditional on Claim 4.11.) No function
computed with three scans, memory s and T_max = o(n²/(s + t log n)²) macro-steps is
2^{εn}-secure, for any ε > 0; at T = O(n), s = O(log n), every three-scan function is inverted in
2^{O(√n log n)}.

Theorem 4.10 and Claim 4.11 extend the classical one-tape fact (planar computation graphs, √T
separators) to at most two reversals over any number of tapes.

## 5. Passes in the streaming model

[Y15, §2.6, p. 52] writes: "our generic streaming one-way function is done with 5 passes, whereas
when starting from a concrete assumption … we can do it with 4 passes, which is optimal." [PY14,
§7] has the same claim in the form "we can do it with 4, which is optimal", and the sentence
before it reads "It is also open whether the number of passes we achieve (see Table 2 below) are
optimal". So [PY14] call the counts of their table open and the count 4 optimal in the same
passage. The only OWF impossibility proved in either text is the one-stream case [Y15, Thm 2.5].
We give the matching upper bound for the generic construction and a proof of the lower bound, in
the model of Section 2.1 (blank non-input streams, passes counted in total), which is our reading
of [PY14] and [Y15].

**Theorem 5.1 (four passes suffice).** If an OWF exists in FL (or in logspace-uniform NC¹), then
an OWF is computed by a streaming algorithm with two streams, O(log n) memory and 4 passes in
total (2 per stream), with the input stream read-only and the output on stream 2.

*Proof.* The forward, read-only version of Theorems 4.2–4.3 applied to F of Lemma 4.4 (or to the
NC¹ family): reverse the address order, copy in one pass of each stream, rewind both, then let
stream 2 lead and stream 1 trail W cells behind. ∎

The output convention of a streaming function is not fixed in [PY14] or [Y15]: neither names the
stream or region from which the output is read. We therefore prove the lower bound for a family of
conventions.

**Lemma 5.2 (output targets given by automata).** In the setting of Lemma 3.2 with every
non-reversing head moving rightward, let U(n) = poly(n) bound all head positions, and for each
output place k let W_k(x) be its final content on cells −U..U (or the written string, for a
write-only tape). Given (1^n) and explicit DFAs (D_k)_{k∈O}, one can decide in time
poly(n, max_k |D_k|) whether some x ∈ A_n has W_k(x) ∈ L(D_k) for all k, find one, count such x
and unrank them. This covers: the whole content, a position window, a marker-delimited part, a
fixed per-cell projection of any of these.

*Proof sketch.* Run the programme of Lemma 3.2 with the DFA states added to the records: the
check that formerly compared a final cell content with y_k[c] now advances D_k over the cells in
left-to-right order, which is the order in which the layered programme meets them on the
reversing tape and the order in which a rightward monotone head finalises them. ∎

**Theorem 5.3 (no OWF with three passes).** Let A be a streaming algorithm with t ≥ 2 streams,
O(log n) memory and at most 3 passes in total, whose non-input streams start blank, and fix any
output convention of Lemma 5.2. Then the function computed by A is inverted, counted and unranked
in deterministic polynomial time, worst case. So no streaming OWF has fewer than 4 passes in this
model, and Theorem 5.1 is optimal.

*Proof.* With ≤ 3 passes, at most one stream gets ≥ 2 passes; every other stream is scanned at
most once and its head never moves left. A stream with p ≤ 3 passes is a Turing-machine head with
at most 2p − 1 ≤ 5 scans, each rewind being one leftward scan that uses nothing it reads. Since
which stream is rewound may depend on the input, the simulating machine keeps one position counter
per stream (O(log n) bits each, as all positions are polynomially bounded, the stream machine's
own steps being bounded as in Lemma 3.2 with the rewinds counted as breaks of the fresh
stretches), and a rewind counts that counter down to the first cell. On every input at most one
head reverses, with ≤ 5 scans, so A_n = {0,1}^n and Lemmas 3.2 and 5.2 apply. ∎

**Scope.** (i) The non-input streams must start blank. The outline of [PY14, Thm 8] also mentions
placing the random bits on the second stream; preloaded streams are not covered (Section 9).
(ii) All heads move rightward outside rewinds, so only the rightward case of Lemma 5.2 is used;
the leftward case is not claimed. (iii) "Passes" are total forward passes over all streams, as in
the proof of [Y15, Thm 2.8] ("totally 5 passes over 2 external streams"); [Y15, Def. 1.1] does
not by itself fix a total count.

**Credit.** The statement that four passes are optimal is the claim of Papakonstantinou and Yang
[PY14, §7]. What we add is a proof of the lower bound in the model above, and the generic
construction with four passes from any OWF in FL. That construction needs a uniform compiler: the
step [PY14, Cor. 1] and [Y15, Cor. 2.9] take from [AIK04], whose classes are polynomial-time
uniform unless stated otherwise [AIK04, §3], while [Y15, p. 38] needs logspace-uniform branching
programs. This gap is closed by [RS21, Thm 32, Remark 31] (DLOGTIME uniformity); Lemma 4.4 gives
a proof of the NC⁰₄ form.

## 6. Constant and polylogarithmic scans: padding and the phase map

**Lemma 6.1 (padding template).** Let k(n) ≤ n be non-decreasing and computable from bin(n) in
time O(n) and space O(log n). Let g be length-preserving and computed by an (r_g, s_g, t)-bounded
machine in time T_g with T_g(k(n)) ≤ n. Then f(x) := g(x_{1..k(n)})‖x_{k(n)+1..n} is in
FST(r_g(k(n)) + t + 2, s_g(k(n)) + O(log n), t), in time O(n).

*Proof sketch.* Scan to the first blank counting n internally; return to cell 1 copying x_{1..k}
onto a second track (a down-counter locates cell k + 1); run g's machine on that track with end
markers; then one sweep per tape, with one turn each, writes g's result onto track 1 and clears the
rest. ∎

**Lemma 6.2 (padding does not lower scans).** With f, g as in Lemma 6.1 and n(k) the least n
with k(n) = k: if f ∈ FST(r, s, t), then g at length k is computed with r(n(k)) + t + 2 scans and
memory s(n(k)) + O(log n(k)).

*Proof sketch.* Extend z to z‖0^{n(k)−k} in the first scan, return, run f's machine, and blank
cell k + 1. ∎

So padding moves g's scan count to block length k, and never divides it by n as it does time.
Internal memory does pad: at block length k = (log n)^{1/ε}, memory O(log n) is Θ(k^ε).

**Theorem 6.3 (scans × memory).** Suppose some length-preserving g is computed by an
(r₀, c·k^ε, t)-bounded machine that halts on every input, and is 2^{k^γ}-hard (every circuit of size
2^{k^γ} inverts it with probability ≤ 2^{−k^γ}) for all large k, where r₀, t are constants and
0 < ε < γ < 1. Then with block length k(n) ≈ (δ log n)^{1/ε} for a suitable δ > 0, the padded f
of Lemma 6.1 is in FSTL(r₀ + t + 2, O(log n), t) and is a strong non-uniform OWF (uniform, and
infinitely-often forms, transfer); hence an OWF in FL exists, and an OWF at O(1) scans exists
without a uniform compiler (Lemma 4.4 or [RS21]).

*Proof sketch.* [HS08, Lemma 2.3] bounds g's runs by k·2^{O(r₀(t + ck^ε))}, which is ≤ n for δ
small, and the memory c·k^ε is O(log n). Hardness: k^γ = ω(log n) because γ > ε, so fixing the
padding by averaging turns a polynomial-size inverter for f into one for g of size 2^{o(k^γ)}. The
block length is interpolated so that it steps by ≤ 1 and hits every large k. Proposition 4.6
gives FL. ∎

The hypothesis is empty for t = 1 (Proposition 3.1) and for r₀ ≤ 2 (Lemma 3.2, through the
time bound 2^{O(r(rs + log n))}·poly(n) stated after it, at s = c·k^ε), which invert in
2^{O(k^ε)}·poly(k); its content starts at r₀ = 3, t = 2. For near-linear-time g at r₀ = 3, Claim 4.11, if
it holds (conditional; Section 4.4), restricts it further to γ ≤ 1/2 + ε (up to the o(1) in the
running time); for oblivious g with O(1) data memory, Theorem 4.10 gives the same restriction
unconditionally.

**Theorem 6.4 (polylogarithmic scans under a hardness assumption).** Suppose some
length-preserving g is computed by a two-tape machine in time k^a and is 2^{k^γ}-hard for all large
k, for constants a ≥ 1 and rational γ ∈ (0, 1). Let ω be unbounded and non-decreasing, with
(ω(n) log n)^{a/γ} ≤ n for large n (so that T_g(k(n)) ≤ n in Lemma 6.1), and
k(n) ≈ (ω(n) log n)^{1/γ} (computable as in Lemma 6.1). Then the padded f is in
FSTL(O((ω(2n) log n)^{a/γ}), O(log n), 2) and is a strong non-uniform almost-everywhere OWF; a
uniform form holds if the hardness is against uniform 2^{k^γ}-time algorithms, and an
infinitely-often form if the block length steps by ≤ 1.

*Proof sketch.* A two-tape machine in time k^a makes ≤ 2k^a reversals; apply Lemma 6.1. A circuit
of size n^c inverting f with the padding fixed by averaging inverts g at length k with the same
success; 2^{k^γ} ≥ n^{ω(1)} gives the bound. ∎

The hypothesis can hold only if subexponentially hard OWFs exist; γ = 1 is excluded
because a lookup table of 2^k/k² pairs inverts any g with probability ≥ 1/k².

*Credit.* Padding a hard function onto a short prefix of the input, so that a small machine can
evaluate it, is [Pap10, Example 5.1.1 and Fact 5.1.2] (one pass, ω(log n) space). With
O(log n) space on one read-only stream, [Pap10, Thm 5.2.3] obtains an OWF with log^{ε′} n passes
from a 2^{n^ε}-hard OWF together with an OWF in ⊕L/poly, through the NC⁰ compiler of [AIK04];
[Pap10, §1.4] conjectures that 2^{n^ε}-hard OWFs exist if and only if OWFs with O(log n) space
and log^{ε′} n passes exist. Theorem 6.4 is a two-tape, linear-time relative of the forward
direction that needs no second assumption: the work tape replaces the NC⁰ compiler.

**Theorem 6.5 (the phase map).** Let M be (r, s, t)-bounded, s ≥ log n, halting within T(n)
steps, with r, s, T bounded by functions computable from 1^n in space O(log n). Encode a
configuration as a string of length L(n) = O(tT + s + t log T) (state, internal memory, head
positions, last move direction of each head, the contents of cells −T..T + 1 of each tape). Let Φ
map a configuration to the first later configuration that is halting or after which the next step
reverses some head (Φ fixes halting and malformed configurations). Then
1. Out(Φ^{r(n)}(Init(x))) = f_M(x);
2. Φ is computed in space O(s + t log T); at s = O(log n), T = poly(n), t = O(1), Φ ∈ FL;
3. hence f_M has logspace-uniform circuits of depth O(r log² n) and polynomial size, and
   FSTP(log^j n, O(log n), O(1)) ⊆ logspace-uniform FNC^{j+2} for j ≥ 0.

*Proof sketch.* (1) The reversal steps cut the run into at most r phases, and Φ maps the
configuration before one reversal step to the configuration before the next. (2) Within a phase
every head is monotone, so a head never returns to a cell it left during the phase: the symbol it
finds on arriving at a cell is that cell's content in the input configuration, and the phase is
simulated with only the state, memory, positions and scanned symbols. A cell's content after the
phase is the last symbol written on it in the phase, or its old content. (3) FL ⊆ logspace-uniform
NC² [Bor77]; compose r copies. ∎

At O(1) memory, item 3 is [Par87, Cor. 3.3] ("A T(n) time, R(n) reversal bounded deterministic
k-tape Turing machine can be simulated by a uniform circuit of O(R(n) log² T(n)) depth", with
logspace uniformity, [Par87, §2]); [Pip79] has the same phase decomposition with a larger depth,
according to [HS08, §4.3]. With O(log n) internal memory, [HS08, Cor. 4.14] gives uniform
circuits of depth O(r³s³) for ST(r, s, O(1)). What Theorem 6.5 adds is depth O(r log² n) with
O(log n) internal memory at no cost in reversals, the function form and the form "r-fold
composition of one FL map". With Proposition 4.6
and Theorem 4.7, an OWF at polylogarithmic scans in polynomial time is an OWF in logspace-uniform
FNC. The converse direction (an OWF in logspace-uniform FNC gives one at polylogarithmic scans) is
in Section 9.

## 7. Four scans: treewidth of run graphs

Theorem 4.10 and Claim 4.11 rest on planarity (Lemma 4.9). This section asks how large the treewidth of
a run graph can be at four scans, and shows that four scans already reach Θ(n). These are
statements about width- and separator-based analyses. They are not lower bounds on inverters.

For a two-tape trajectory let B_n be the bipartite *incidence graph* on tape-1 cells ⊔ tape-2
cells, with a ~ c if some step has the heads at (a, c). The branch set of a cell (the steps at
which a head is on it) is connected in the run graph R_n, and each step lies in two branch sets,
so Lemma 2.2 gives **tw(B_n) + 1 ≤ 2(tw(R_n) + 1)** for every trajectory. Here R_n is the run
graph of Section 4.4 for the given trajectory (for an oblivious machine it does not depend on x).

### 7.1 The tent trajectory

Two tapes, x in cells 1..n of tape 1, both heads on cell 1. Phase 1 copies (positions (i, i),
i = 1..n + 1). Phase 2 moves both heads backward, head 2 at half speed (h₁ = n − κ,
h₂ = n − ⌊κ/2⌋, κ = 0..n − 1). Phase 3 moves head 1 forward while head 2 continues backward at
half speed. Head 1 reverses twice and head 2 once: r = 4, T = 3n, oblivious. Let
t* := (n + 1)/2 and f(x) := 2x − n for x ≥ t*, f(x) := n + 2 − 2x otherwise, a 2-to-1 tent map of
[1, n] onto itself; k := ⌈log₂(n − 1)⌉.

**Proposition 7.1.** Contracting in R_n the steps at which head 1 is on cell i (at most 3 steps,
connected) gives H_n = {i ~ i + 1 : 1 ≤ i ≤ n} ∪ {j ~ f(j) : 1 ≤ j ≤ n, f(j) ≠ j}.

*Proof.* Path edges become edges i ~ i ± 1. Each tape-2 cell j ≤ n is visited once in phase 1
(with head 1 on j) and once in phases 2–3, at κ = 2(n − j), where head 1 is on 2j − n if j ≥ t*
(phase 2) and on n + 2 − 2j otherwise (phase 3): this is f(j). ∎

**Theorem 7.2.** For every n ≥ 3, every 1/2-balanced separator of H_n − {n + 1} has Ω(n/k)
vertices, and tw(R_n) ≥ tw(H_n) = Ω(n/log n). (We do not claim an explicit constant.)

*Proof sketch.* Route every ordered pair (u, v) by k steps along approximate inverse branches of
the tent map, steered by the itinerary of v (each step a walk of length ≤ 2 in H_n with rounding
error ≤ 1/2, so the accumulated error stays < 1), then one path edge. Counting the pairs whose walk
passes near a vertex at each step gives vertex load O(k·n). A 1/2-balanced separator X must meet
the walks of all pairs in different components, at least (N − |X|)(N/2 − |X|) of them, so
|X|·O(kn) ≥ that, which gives the bound; Fact 2.1(1) turns it into treewidth, and
minor-monotonicity moves it to R_n. ∎

**Theorem 7.3.** pw(R_n) = O(n/log n). Hence tw(R_n) and pw(R_n) are both Θ(n/log n).

*Proof sketch.* The tent itineraries of adjacent level-k tiles form a reflected Gray code: they
differ in one bit, after which both are forced to 1·0…0. Each such flip routes in the de Bruijn
graph DB(k) with O(1) congestion, so H_n embeds in DB(k) with edge congestion ≤ 18. The cutwidth
of DB(k) is Θ(2^k/k) ([RSV95, Thm 2.1]; [RSV95, p. 509]: "Barth et al. [1] proved that cutwidths
of the n-dimensional shuffle-exchange and the binary de Bruijn graphs are of order Θ(2^n/n)",
[1] being [BPRR95]), so cw(H_n) = O(n/log n). Pathwidth is at most cutwidth (order the vertices by a
minimum-cutwidth layout and take as bag i the vertex v_i together with the earlier vertices that
have a neighbour at or after i). Each class of the contraction has ≤ 3 steps, so pw(R_n) =
O(pw(H_n)). ∎

So the tent trajectory separates r = 3 (planar, treewidth O(√T)) from r = 4 in run-graph
treewidth, unconditionally: O(√n) against Θ(n/log n) at T = Θ(n).

### 7.2 Linear treewidth at four scans

Take a two-tape trajectory with three reversals in which both heads move in every phase, and
write I (both heads move the same way) and D (opposite ways). If the heads reverse at three
distinct transitions, there are four monotone phases and the types alternate: (I, D, I, D), with
an order in which the heads reverse at the three transitions. If one transition is a simultaneous
reversal of both heads (which uses two reversals), there are three phases, of type (I, I, D) or
(I, D, D). Up to mirroring tape 2 (which swaps I and D) this list is complete.

**Proposition 7.4 (which types can carry a matching union).** Take a two-tape trajectory with
three reversals and keep one matching of visited cell pairs from each phase. Let Z be a head that
reverses at most once and delete the ≤ 3 Z-cells under head Z at transitions where head Z does
not reverse. The union of the kept matchings is then a pseudoforest (a star forest if Z never
reverses), so it has treewidth ≤ 4 before the deletion, except for type (I, D, I, D) with the
once-reversing head reversing at the middle transition.

*Proof sketch.* Inside a sweep of head Z (an interval in which Z does not reverse), each remaining
Z-cell lies in at most one phase, so it has degree ≤ (number of sweeps). If Z reverses once, a
degree-2 Z-cell has one edge on each side of the reversal; when the reversal is at the first or
last transition, the matching of the first (or last) phase covers all degree-2 cells, and an
injective assignment of edges to vertices shows every component has no more edges than vertices.
The remaining case analysis leaves only the middle orders. ∎

So linear treewidth from one matching per phase needs type (I, D, I, D) with order (1, 2, 1) or
(2, 1, 2). The construction below uses it.

**The R4 trajectory.** Let h, g be increasing partial injections on [K]. On tape 1 put
l_t := K + 1 − t and m_t := K + 1 + t (pivot K + 1); on tape 2 copy cells 1..2K + 1 and
y_t := 3K + 1 − t. Let δ(l_t) := m_{h(t)} and δ(m_t) := l_{g(t)}; δ is a decreasing partial
injection. Phase 0 (I): (i, i), i = 1..2K + 1. Phase 1 (D): head 1 back, head 2 forward, through
(m_t, y_t). Phase 2 (I): both back, through (l_t, y_t), ending at (1, 2K + 1). Phase 3 (D): head 1
forward, head 2 back, a decreasing staircase through the points (δ(y), y) for y ∈ dom δ, in
decreasing y. Head 1 reverses twice and head 2 once: r = 4 (once |dom δ| ≥ 2), order (1, 2, 1),
and T ≤ 8K + O(1). Contracting in B_n the pairs (x, copy x) of phase 0, (l_t, y_t) of phase 2 and
(m_t, y_t) of phase 1 turns the phase-3 pairs into the edges {t, h(t)} and {t, g(t)}: **h ∪ g is a
minor of B_n**.

**3-monotone expanders.** A bipartite graph with ordered classes is *3-monotone* if its edges
split into three increasing matchings. Dujmović, Sidiropoulos and Wood [DSW, Thm 2 and its proof in
§6] give an infinite family of 3-monotone two-sided bipartite ε-expanders G′ on N + N vertices.
Merging the two classes along one of the matchings, M₀ (rank each vertex in the merged order "the
unmatched vertices of each class, then the matched pair", which extends both orders and identifies
matched pairs), turns the other two matchings into increasing partial injections h, g on [m],
m ≤ 2N, with h ∪ g = G′/M₀. Each vertex of h ∪ g carries at most two vertices of G′, so Lemma 2.2
gives tw(h ∪ g) + 1 ≥ (tw(G′) + 1)/2 ≥ εN/12.

**Theorem 7.5 (four scans, non-uniform).** For infinitely many n there is a two-tape trajectory
with r = 4, T ≤ 4n + O(1), and tw(R_n) ≥ εn/96 − 1, where ε is the constant of [DSW, Thm 2].

*Proof.* Take h, g from G′ as above, K := m and n := 2K (tape 1 holds the input, tape 2 is a work
tape of 3K + 1 cells). tw(B_n) ≥ tw(h ∪ g) ≥ εN/12 − 1 ≥ εn/48 − 1, and tw(R_n) + 1 ≥
(tw(B_n) + 1)/2. ∎

With Lemma 4.9: **r = 4 is the least number of scans at which two-tape run graphs can have
treewidth Θ(n)** at T = O(n). A trajectory given for each n is polynomial advice, not an
O(log n)-memory machine; the next theorem removes this.

**Hypothesis 7.6-H (a logspace reading of [DSW, §6]).** Given D increasing matchings on [N],
for every N, each with its inverse computable in space O(log N), and whose union is a one-sided
vertex expander with constant c₀ > 0, the construction of [DSW, §6] (with cycle length parameter
k as in step (2) below) outputs a 3-monotone two-sided ε-expander, ε > 0 a constant depending on
D and c₀, on N′ + N′ vertices with N ≤ N′ ≤ C·N for a constant C, whose class orders and three
matchings are computable in space O(log N). We have read [DSW, §6] (arXiv v3) and believe the
construction is a constant table plus index arithmetic (step (2) below), but we have not written
out the index arithmetic or checked every lemma of [DSW, §6] in this form; the hypothesis records
exactly what is used from [DSW]. The input to the hypothesis, step (1) of the proof below (that the
discretised maps of [BY] give such matchings, with bounded degree and in FL), is argued there only
as a sketch; Theorem 7.6 therefore rests on Hypothesis 7.6-H and on that sketch.

**Theorem 7.6 (one machine; conditional on Hypothesis 7.6-H).** Assume Hypothesis 7.6-H. There
are constants c > 0, n₀ and one oblivious two-tape machine
with O(log n) memory and s_d = 0 whose trajectory on every input of every even length n ≥ n₀ has
r = 4, type (I, D, I, D) with order (1, 2, 1), T ≤ 4n + O(1) macro-steps, and
tw(R_n) ≥ c·n − O(1). The constants are not explicit; the machine hard-wires the constants of
[BY] and is not explicit either.

*Proof sketch.* (1) *Monotone expanders in FL.* Bourgain and Yehudayoff [BY, Thm 1.2] give a
finite family Ψ of near-identity Möbius maps of [0, 1] (entries of a common rational denominator)
and c₀ > 0 with |Ψ(A)| ≥ (1 + c₀)|A| for every measurable A ⊆ [0, 1] with |A| ≤ 1/2. Discretize
with half-open cells I_a := [(a − 1)/n, a/n): put (a, b) in R_ψ if ψ(I_a ∩ dom ψ) meets I_b.
Expansion transfers from [BY, Thm 1.2]; half-open cells make each R_ψ non-crossing (a chain in the
product order); bounded derivatives bound the degrees by a constant Δ; colouring the chain by rank
mod Δ splits it into Δ increasing matchings. Membership and rank are O(1) comparisons of rationals
with O(log n)-bit numerators and running sums, so each matching and its inverse are in FL. (That
the discretised graph is a bounded union of non-crossing sets, and explicit, is stated in [BY, p.
2]; the half-open cells, the split into matchings and the FL form are ours.) (2) *DSW's layout in
FL (this is Hypothesis 7.6-H).* The construction of [DSW, §6] replaces each vertex of a constant-size subgraph of the wall by
a track (a copy of one class in its order); between two tracks the edges are the identity or one of
the input matchings. So positions and the three matchings of G′ are a constant table plus index
arithmetic plus step (1); we use the two-sided form given by the lemmas of [DSW, §6], with the
cycle length parameter k := max(2D, ⌈12/min(c₀, 1)⌉) (D the number of matchings in step (1)). (3)
*Merging along M₀ in FL*: the ranks above are counts over a scan. (4) *Move function in FL*: phases
0–2 are arithmetic in (n, τ); in phase 3 the move is found by scanning y downward with counters
and one call to h, g or an inverse. Phase 0 runs to the end marker, so the move function does not
depend on n before head 1 reads cell n + 1, and the realisability remark of Section 2.1 gives the
machine. (5) *Bound:* as in Theorem 7.5, with N ≥ K/(2C) − O(1) at K = n/2, C the constant of
Hypothesis 7.6-H (this changes only the inexplicit constant c). ∎

*Note on [DSW, §6].* In [DSW, §6] as read (arXiv v3), the condition "k ≥ 3/ε" is used for
(2k + 7)/(2k + 1) ≤ 1 + ε/4, which needs k ≥ 12/ε − 1/2; since k is a free constant there, the
theorems of [DSW] are unaffected. Our choice of k above uses the repaired condition.

### 7.3 Data flow and the primal graph

The run graph contains arcs that carry no information the function uses. We show that the width
survives in the graphs that a cleverer analysis would use.

**The machine M_P.** Keep the trajectory of Theorem 7.6 (K := n/2, even n ≥ n₀) and change only
what the steps write. Tape-1 cells carry tracks (in, p2, p3). Phase 0 copies in(c) to tape-2 cell
c. Phase 1 at (m_t, y_t) writes in(m_t) to y_t. Phase 2 at (l_t, y_t) writes y_t into p2 of l_t.
Phase 3 at (δ(y), y) writes copy y (which holds x_y) into p3 of δ(y). At the last visit of head 1
to a cell a ≤ n (in phase 1, 2 or 3) the cell is overwritten with P(in, p2, p3), where
P(u, v, w) := u ⊕ w ⊕ (u ∧ v) and an empty track counts as 0. Which action fires at a step depends
only on (n, τ) and is an FL test, so M_P is oblivious with s_d = 0, O(log n) memory, the same
trajectory, r = 4 and T ≤ 4n + O(1). It computes the function f_P with
f_{l_s} = P(x_{l_s}, x_{m_s}, x_{m_{g⁻¹(s)}}), f_{m_s} = P(x_{m_s}, 0, x_{l_{h⁻¹(s)}}) (absent
arguments are 0) and f_a = x_a otherwise. Every output depends on ≤ 3 inputs and every input feeds
≤ 3 outputs.

Define three graphs. The *wire graph* W_n has a node for each input and each macro-step, and an
edge from the producer of each datum to each step that consumes it (no time-order edges). The
*live data-flow graph* L_n is R_n minus every arc after which its cell is never read again. The
*primal graph* Prim(f) has vertex set [n], with i ~ j if some output bit depends essentially on
both x_i and x_j.

**Theorem 7.7.** For M_P at every even n ≥ n₀ (conditional on Hypothesis 7.6-H, through
Theorem 7.6; for the machine-free form, M_P on the trajectories of Theorem 7.5 at infinitely many
n, the statement is unconditional):
(a) tw(W_n) ≥ tw(h ∪ g) − 1;
(b) tw(L_n) + 1 ≥ tw(h ∪ g)/2;
(c) tw(Prim(f_P)) ≥ tw(h ∪ g) − 1, and the factor graph (inputs and outputs, an output joined to
its inputs) has tw + 1 ≥ tw(h ∪ g)/3.
With Theorem 7.6, each of these widths is Ω(n).

*Proof sketch.* (a) For each t < K, the set of the input nodes x_{l_t}, x_{m_t} and the steps that
act on cells l_t, m_t (phase-0 copies, the phase-1 and phase-2 steps of index t, the final
evaluations, and the phase-3 steps landing on l_t or m_t) is connected by wires, the sets are
disjoint, and the phase-3 wires from the copies of l_t and m_t join the sets of t and h(t), and of
t and g(t). So (h ∪ g) − K is a minor of W_n. (b) Truncate the branch set of each tape-2 cell after
its last read; every arc used is followed by a read, so it is live; each step lies in ≤ 2 branch
sets, and Lemma 2.2 applies with κ = 2. (c) P depends essentially on each distinct argument in
every pattern that occurs, so the scope of each output is its argument set; contracting the edges
l_s m_s (from f_{l_s}) leaves the edges {s, g⁻¹(s)} and {s, h⁻¹(s)}. For the factor graph, replace
each constraint in each bag by its ≤ 3 variables (Lemma 7.11). ∎

**Proposition 7.8 (primal width is bounded by run-graph width).** Let an oblivious machine with
t tapes, alphabet Γ and data memory s_d compute a function f whose outputs are the final contents
of fixed cells of tape 1 (as for f_P), in which every output depends on ≤ k inputs and every input
occurs in ≤ d outputs. Then tw(Prim(f)) ≤ 3(w + 1)(1 + k + 4k²d·b₀), where w := tw(R_n) and
b₀ := t⌈log₂|Γ|⌉ + s_d.

*Proof.* The trajectory, the run graph R_n and the control part c(n, τ) do not depend on x. The
*scope* of an output is the set of inputs on which it depends essentially. Let D(τ) be the t symbols
that the heads write on the cells they scan during macro-step τ (the symbols they leave on those
cells, before moving), together with the data memory after τ; it has ≤ b₀ bits. The *first read* of input x_c is the first macro-step at which head 1 is on cell c; the
*producer* of an output is the last macro-step at which head 1 is on its cell (outputs at cells
that head 1 never visits equal their own input bit and have no primal edges).

(i) *Locality.* D(τ) is a function F_τ of the data memory after τ − 1, of the symbols that the
heads find at τ, and of c(n, τ). A symbol found at τ on tape j was written at τ − 1 (if head j is
still on the same cell), or at the end of the previous visit of head j to that cell (an arc of
R_n ending at τ), or is the initial content (x_c at the first read of an input cell, blank
otherwise). So every predecessor of τ is a neighbour of τ in R_n. Let S be a set of steps and C a
union of components of R_n − S. By induction on time, for τ ∈ C, D(τ) is a function of
(D(σ))_{σ∈S} and of the inputs first read in C, because each predecessor of τ lies in S or in C.

(ii) *Separator.* Let W ⊆ [n]. First reads are injective (a macro-step reads one tape-1 cell), so
the set W′ of first reads of the read inputs of W has |W′| ≤ |W|. Fact 2.1(1) applied to R_n and
W′ gives S with |S| ≤ w + 1 such that every component of R_n − S contains ≤ |W|/2 first reads of
W. Call an output *cross* if its scope contains two inputs first read in different components of
R_n − S, and let Q be the set of cross outputs. Put X := (inputs first read in S) ∪ ⋃_{o∈Q}
scope(o), so |X| ≤ (w + 1) + k|Q|. Every edge i ~ j of Prim(f) − X comes from an output o with
i, j ∈ scope(o); o is not cross and i, j are not first read in S, so i and j are first read in one
component. Hence every component of Prim(f) − X consists of inputs first read in a single
component of R_n − S, or is a single never-read input, and contains ≤ |W|/2 vertices of W (for
|W| ≥ 2).

(iii) *Counting cross outputs.* Outputs produced in S number ≤ |S| ≤ w + 1, since a macro-step
produces at most one tape-1 cell. Let Q₁ be the cross outputs produced outside S. Each output
shares an input with ≤ k(d − 1) others, so a greedy choice gives Q₂ ⊆ Q₁ with pairwise disjoint
scopes and |Q₂| ≥ |Q₁|/(k(d − 1) + 1) ≥ |Q₁|/(kd). For o ∈ Q₂ let C(o) be the component of its
producer and choose j_o ∈ scope(o) first read in a component other than C(o) (one exists, as o is
cross). Colour the components of R_n − S red or blue uniformly and independently; o is *kept* if
C(o) is red and the component of j_o is blue, which has probability 1/4. Fix a colouring with a
set K of kept outputs, |K| ≥ |Q₂|/4. Let B := {j_o : o ∈ K}; these inputs are distinct and
first read in blue components. Fix every input outside B as follows: for o ∈ K, give
scope(o) ∖ {j_o} values under which o depends on x_{j_o} (they exist because o depends
essentially on x_{j_o}, and the scopes are disjoint, so these choices do not conflict and do not
touch B); give every other input the value 0. Then each o ∈ K is an injective function of
x_{j_o} alone, so x_B ↦ (o)_{o∈K} takes 2^{|K|} values. On the other hand every o ∈ K is part of
D(producer of o) with the producer in a red component, and every input first read in a red
component is fixed; by (i) with C the union of the red components, (o)_{o∈K} is a function of
(D(σ))_{σ∈S}, which takes ≤ 2^{b₀(w+1)} values. So |K| ≤ b₀(w + 1), |Q₁| ≤ 4kd·b₀(w + 1), and
|Q| ≤ (w + 1)(1 + 4kd·b₀).

(iv) So |X| ≤ (w + 1)(1 + k + 4k²d·b₀) =: q for every W, and Fact 2.1(2) (with |W| = 2q + 1)
gives tw(Prim(f)) ≤ 3q. ∎

The leading factor 3 comes from Fact 2.1(2); see the note there.

**Corollary 7.9 (least r and the width barrier).** Items 1–3 hold for f_P and M_P at every
even n ≥ n₀ conditional on Hypothesis 7.6-H; for f_P and M_P built on the trajectories of
Theorem 7.5 they hold unconditionally at infinitely many n.
1. At r ≤ 3, tw(R_n) = O(√T) (Lemma 4.9), so L_n ⊆ R_n and Prim(f) for local f have width
   O(√T) too (Proposition 7.8). So r = 4 is the least scan count at which the run graph, the live
   data-flow graph and (for f_P, with |Γ|, s_d = O(1)) the primal graph reach treewidth Θ(n) at
   T = O(n). Since Prim(f_P) has treewidth Ω(n) (Theorem 7.7(c)) and f_P is 3-local with each
   input in ≤ 3 outputs, Proposition 7.8 gives b₀·O(√T) = Ω(n) for every oblivious machine with
   r ≤ 3 that computes f_P, so T = Ω(n²/b₀²). Hence a *3-versus-4-scan separation for oblivious
   machines*: f_P is computed by the oblivious four-scan machine M_P in time O(n), and by no
   oblivious machine with ≤ 3 scans and t, |Γ|, s_d = O(1) (so b₀ = O(1)) in time o(n²). We do not
   exhibit an oblivious machine with ≤ 3 scans that computes f_P at any time bound; if none exists,
   the time part holds vacuously and the content of this item is the separation. Prior work on
   reversal hierarchies ([HS08]: one external tape, one extra reversal gives a strictly larger
   decision class for r(n) = o(n/log² n), and hierarchies for several tapes at reversal counts
   growing like (log n)^{1/k}, as stated in its introduction; [CY91], read in its 1986
   technical-report version, proves its hierarchy only for reversal counts Ω(log n)) concerns
   decision classes; we found no
   statement of this separation for computing a function with oblivious tapes and constant memory
   (Section 11).
2. For every oblivious machine computing f_P (any r), tw(R_n) = Ω(n/b₀) − 1.
3. On M_P, every tree-decomposition dynamic programme over R_n, W_n, L_n, Prim(f_P) or its factor
   graph has width Ω(n), and by Fact 2.1(2) each of these graphs has a vertex set of size Θ(n)
   with no balanced separator of size o(n). So analyses whose cost is exponential in the width or
   the separator size of these graphs cannot show that this four-scan function inverts in
   2^{o(n)}.

The barrier concerns those methods only. It says nothing about methods that use the algebra of P
(f_P is a sparse system of degree ≤ 2 over GF(2)), about width methods on extended encodings with
auxiliary variables, or about non-oblivious machines. No hardness of f_P is claimed.

### 7.4 The fold bound

**Theorem 7.10.** Let M be any oblivious two-tape machine on a trajectory of the R4 form of
Section 7.2 (for example those of Theorems 7.5 and 7.6), with
phase-3 convention "between consecutive staircase points, first move head 1, then head 2", with
s_d = 0, any tape alphabet Γ and any writes. Then for every z one can count |f_M⁻¹(z)| and find a
preimage in time 2^{⌊n/2⌋}·O(T·|Γ|³), worst case.

*Proof sketch.* Let G be the input cells from the pivot rightward, cells K + 1..n
(|G| = K = n/2), so that the left inputs are the cells 1..K, and fix x_G. (1) In
phases 0–2 every step moves both heads, except two steps at the transition from phase 1 to
phase 2, which move head 1 only; with s_d = 0 information moves only through scanned cells; tracing them shows that, when phase 3 starts, every cell it will scan holds a known
constant or a known function of a single left input x_c. (2) In phase 3 each step moves one head,
head 1 right and head 2 left, so the machine is a one-pass transducer whose state is the symbol of
the one cell the two consecutive steps share. (3) Each left input x_c enters phase 3 at most twice:
when head 1 reaches tape-1 cell c (times increasing in c) and when head 2 reaches its copy (times
decreasing in c); under the convention every first entry precedes every second one, so the entries
are nested. (When head 2 enters the copies of left cells, head 1 is already at a cell ≥ K + 2.
Tape-2 cell 2K + 1 is both y_K and the copy of cell 2K + 1, so x_1 reaches phase 3 through three
cells, two of them in the first step.) (4) A dynamic programme over the nesting, recursing on the outermost pair and summing
over x_c and the carried symbols, counts the x_L consistent with z in O(T·|Γ|³). Sum over the
2^{⌊n/2⌋} choices of x_G. ∎

So every machine with no data memory on this trajectory, f_P included and every other choice of
writes, computes a function inverted in 2^{⌊n/2⌋}·poly(n). The sketch uses only the R4 form of
the trajectory (Section 7.2), not the choice of h and g, so we do not mark Theorem 7.10 as
conditional on Hypothesis 7.6-H. This is consistent with Corollary 7.9,
which concerns 2^{o(n)}. A machine that beats 2^{n/2} must change the trajectory, not only the
writes (Section 9 lists a windowed variant of M_P as an example; not claimed).

**Lemma 7.11 (factor graph to primal graph).** For a constraint system of arity ≤ k,
tw(primal) + 1 ≤ k(tw(factor graph) + 1): replace each constraint in each bag by its variables.
The argument is that of [SS10, Lemma 2(3)] ("tw dominates {tw*, arity}"), whose proof transforms
the decomposition "by replacing each constraint C in the bags by var(C)" and attributes the bound
to Kolaitis and Vardi; the inequality printed there has a different form, and the one above
follows from the same replacement.

## 8. Unconditional one-wayness against few-reversal inverters

Sections 3–7 bound the machine that computes the function and leave the adversary unrestricted, so
every one-wayness statement there is conditional. This section bounds the adversary instead. We
give a function g, computed with O(1) scans and O(log N) memory, that every randomized read/write
stream algorithm with O(1) tapes, a·log N reversals and memory N^{1/5−ε} inverts with probability
at most N^{−ω(1)}, at the input lengths where [BJR07, Thm 2] applies. The statement is
unconditional. It rests on the lower bound of Beame, Jayram and Rudra [BJR07] and on
the encoding of Theorem 4.3. It is tight in the reversal count: O(log N) reversals and O(log N)
memory invert g with probability 1 (Proposition 8.6), because such machines can sort. The shape
of the argument is that of fine-grained cryptography [DVV16]: the honest class computes a
randomized encoding, and the adversary class provably cannot decode it.

**Notation in this section.** As in [BJR07], r counts head reversals in total over all tapes (so
r reversals are r + 1 scans in the sense of Section 2.1), s is the internal memory in bits
(log₂ of the number of states), and t is the number of tapes. The input of the hard problem P
consists of 2m blocks of n bits, N₀ := 2mn, and N denotes the output length of g. These n, m and N
are not those of Sections 2–7.

### 8.1 The adversary class

**Definition 8.1** [BJR07, Def. 1]. "Let r, s : N → N and t ≥ 1 be an integer. An (r, s, t)-read/write
stream algorithm A is a family {A_N}_{N∈N} of t-tape automata over a fixed tape alphabet Σ, with the
property that A_N has at most 2^{s(N)} states, each tape of A_N is unbounded with one read/write head
that moves independently of the heads on other tapes and, on every N-bit input, A_N halts after
having made at most r(N) reversals." The family is non-uniform. Reversals are counted over all
tapes, and a head may reverse anywhere [BJR07, p. 2 and footnote 2].

A *randomized (r, s, t)-algorithm* is a probability distribution over deterministic (r, s, t)-
automata, each of which makes at most r reversals on every input. [BJR07] use randomness through
Yao's principle in exactly this form and do not fix a coin model. Machines that toss coins online
reduce to this class:

**Lemma 8.2 (online coins).** Let T be a t-tape machine over Σ with at most 2^s states and a
transition relation, which in each step moves to a uniformly random allowed successor, and suppose
every run of T (every sequence of configurations the relation allows) is finite and makes at most r
reversals. Let B := 2^s·|Σ|^t. Then every run on an N-bit input has length at
most ℓ_N := (N + 2)·(3t(B + 1))^{r+1}, and T is a probability distribution over deterministic
(r, s′, t)-automata with s′ = s + ⌈log₂(ℓ_N + 1)⌉ = s + log₂N + O((r + 1)(s + t log|Σ| + log t)),
with the same output distribution on every input.

*Proof.* Fix an input and a run, and split it into phases, maximal intervals with no reversal;
there are at most r + 1. For tape j let I_j(τ) be the smallest interval containing the input
region (j = 1) and every cell head j has visited up to time τ; cells outside it are blank. Let W_k
be the largest |I_j| at the end of phase k, so W₀ ≤ N + 1. In phase k call a move of head j
*inside* if it lands in I_j at the start of the phase. Head j moves monotonically, so it makes at
most W_{k−1} inside moves, and after its first outside move every move lands on a blank cell never
visited. Between two consecutive inside moves the local configuration (state, scanned symbols)
cannot repeat at a non-halting state: if it did, repeating the coin choices made between the two
occurrences would be allowed forever (a stationary head reads its own cell, which only its own
writes change, and these repeat; a moving head moves outward onto blanks), without any reversal,
an infinite run. So such a stretch has at most B steps, and phase k has at most (tW_{k−1} + 1)(B + 1)
steps. Put U₀ := N + 1 and U_k := U_{k−1} + (tU_{k−1} + 1)(B + 1) ≤ 3t(B + 1)·U_{k−1}. By induction
W_k ≤ U_k, so phase k has at most U_k − U_{k−1} steps, and the run length is at most
U_{r+1} − U₀ < (N + 1)·(3t(B + 1))^{r+1} ≤ ℓ_N. (The width W_k need not grow with every step, so the
step count is bounded through U_k rather than by W_{r+1}.) For the distribution,
let d_max be the largest number of allowed successors and λ := lcm(1, …, d_max). Draw
R₁, …, R_{ℓ_N} uniform in {0, …, λ − 1} and at step i take successor number R_i mod (number of
allowed successors), which is uniform among them, independently per step. The automaton with
states (state of T, step counter) and R hardwired is deterministic, has at most 2^{s′} states, and
follows a run of T, hence makes at most r reversals on every input. ∎

### 8.2 The lower bound and its advantage form

We use the following from [BJR07] (read at source; theorem numbers of the STOC version).
- *Skeletons* [BJR07, Prop. 1, from [GS05, GHS06]]. A deterministic (r, s, t)-algorithm A on
  inputs in X^{2m}, n = ⌈log₂|X|⌉, induces a map σ (the skeleton) with (a) log₂|σ(X^{2m})| ≤
  d·m²·(r·s + log₂(mn)), d depending only on t; (b) σ(u) = σ(v) ⇒ A(u) = A(v); (c) for every
  skeleton ξ and permutation φ of [m] there is I ⊂ [m] with |I| = m − t^{2r}·sortedness(φ) such
  that for every i ∈ I and every a ∈ X^J, J = [2m] ∖ {i, m + φ(i)}, the set {v : σ(v) = ξ, v_J = a}
  is an (i, m + φ(i))-rectangle (it agrees outside i, m + φ(i), and its projection there is a
  rectangle A × B). Here sortedness(φ) is the length of the longest monotone subsequence of φ.
- *Discrepancy* [BJR07, Def. 5]: Disc_µ(R, f) = |µ(R ∩ f⁻¹(1)) − µ(R ∩ f⁻¹(0))|, and Disc_µ(f) is
  its maximum over rectangles R.
- f^⊕_φ(v₁, …, v_m, v′₁, …, v′_m) = ⊕_{i=1}^m f(v_i, v′_{φ(i)}) [BJR07, Def. 7]; f^∨_φ likewise with
  ∨ [BJR07, Def. 8]. The permutation φ\* "sorts the indices into √m blocks of √m inputs that are
  increasing within a block but decreasing between blocks", so sortedness(φ\*) ≤ 2√m [BJR07, p. 4].
- [BJR07, Thm 2(a)]: if Disc_µ(f) ≤ 2^{−γn}, then for every integer t ≥ 1, ε > 0 and c ≥ 4/ε such
  that m = n^{1/c} is a sufficiently large integer, there is a > 0 such that, with N₀ = 2mn, no
  randomized (a·log₂N₀, N₀^{1−ε}, t)-algorithm with two-sided error at most δ < 1/2 solves f^⊕_{φ\*}.
  [BJR07, Cor. 3] is the case f = IP. [BJR07, Cor. 8]: for every ε > 0 and δ < 1/2 there is a such
  that no randomized (a·log N₀/log log N₀, N₀^{1/2−ε}, t)-algorithm with two-sided error δ solves
  SD^∨_{φ\*}, where **SD(u, v) = 1 iff u ∩ v ≠ ∅** (u, v read as subsets of [n]); it comes from
  [BJR07, Thm 4] with [BJR07, Lemma 6]. The constant a of [BJR07, Thm 2] depends only on c and t;
  that of [BJR07, Thm 4], hence of Cor. 8, on c, δ and t.
- *Polarity of SD.* [BJR07, §5] prints "SD(u, v) = 1 if u ∩ v = ∅". This is a misprint, and we
  use the opposite polarity, for three reasons, each checked against the source: [BJR07, Thm 4]
  needs µ(f⁻¹(1)) ≤ 1/m, which holds for "intersect" under the uniform law on sets of weight
  k = √(n/m) (union bound: k·k/n = 1/m) and fails for "disjoint";
  corruption [BJR07, Def. 6] bounds µ(R ∩ f⁻¹(1)) from below, and the proof of [BJR07, Lemma 6]
  bounds Pr[S ∩ T ≠ ∅ | (S, T) ∈ R] from below; and the proof of [BJR07, Thm 5] uses
  "SD^∨_{φ\*}(v) = 0 if and only if Disj(A, B) = 0", with "Disj(A, B) = 0 if and only if
  A ∩ B = ∅". So SD^∨_{φ\*}(v) = 1 iff some pair (v_i, v′_{φ\*(i)}) intersects.
- *The relation between c and ε in Cor. 8* (our derivation; not reviewed). [BJR07, Cor. 8] does
  not state it. Its source [BJR07, Thm 4] asks for corruption (n^γ, ∆) with a fixed γ ∈ (0, 1],
  c ≥ 4/ε₄ and gives memory N₀^{γ−ε₄}; [BJR07, Lemma 6] gives corruption
  ((1/16)·√(n/m), 1/(96m log₂m)) with √(n/m) = n^{(1 − 1/c)/2}. Take γ := 1/2 − 1/c: then
  n^γ ≤ (1/16)·n^{(1−1/c)/2} for large n, and corruption at a larger threshold implies it at a
  smaller one. Memory N₀^{1/2−ε} needs ε₄ := ε − 1/c, and c ≥ 4/ε₄ holds iff c ≥ 5/ε. So Cor. 8
  holds for every c ≥ 5/ε with m = n^{1/c} a sufficiently large integer (r ≤ a·log N₀/log log N₀
  comes from the factor log₂(1/(m∆)) = Θ(log log N₀) of the error reduction in Thm 4).

**Lemma 8.3 (advantage form of [BJR07, Thm 2(a)]).** Let f, µ, t, c, m = n^{1/c} be as in
[BJR07, Thm 2(a)], ν := µ^m_{φ\*} (the pairs (v_i, v′_{φ\*(i)}) independent with law µ), and let
a₀ = a₀(c, t) > 0 be such that r ≤ a₀ log₂N₀ implies t^{2r}·sortedness(φ\*) ≤ m/50 (such a₀ is
fixed in the proof of [BJR07, Thm 2]). Then every deterministic (r, s, t)-automaton A with
r ≤ a₀ log₂N₀ satisfies

  |ν(A = f^⊕_{φ\*}) − ν(A ≠ f^⊕_{φ\*})| ≤ κ·Disc_µ(f),  log₂κ ≤ d·m²·(r·s + log₂(mn)).

*Proof.* Write the left side as |Σ_ξ S(ξ)| over skeletons ξ, with S(ξ) := Σ_{v ∈ σ⁻¹(ξ)}
ν(v)·(−1)^{A(v) ⊕ f^⊕(v)}. By Prop. 1(b), A is constant on σ⁻¹(ξ). By Prop. 1(c) and the choice of
a₀, I(ξ) is non-empty; fix i ∈ I(ξ), i′ := m + φ\*(i) and J := [2m] ∖ {i, i′}. The sets
{v : σ(v) = ξ, v_J = a}, a ∈ X^J, partition σ⁻¹(ξ), and each is {a} × R_a with R_a a rectangle.
Since ν is a product over pairs, ν({a} × {(u, w)}) = p_a·µ(u, w) with Σ_a p_a = 1, and on {a} × R_a
we have f^⊕(v) = f(u, w) ⊕ b(a), where b(a) is the parity of the other m − 1 pairs. Hence
|S(ξ)| ≤ Σ_a p_a·Disc_µ(R_a, f) ≤ Disc_µ(f). Summing over the κ skeletons and Prop. 1(a) give the
claim. ∎

This is the proof of [BJR07, Thm 2(a)] with its two Markov steps and its error reduction removed;
we did not find it stated as an advantage bound (the journal successor of [BJR07] was not read).
For IP on n bits under the uniform distribution, Disc ≤ 2^{−n/2} [BJR07, before Cor. 3; Lindsey's
lemma], ν is uniform, and for r ≤ a₀ log₂N₀ and s ≤ N₀^{1−ε} the computation of [BJR07, p. 5,
before inequality (1)] gives log₂κ ≤ c′·m^{c−1−ε}·log₂m = o(n) (using c ≥ 4/ε). So every such
automaton predicts IP^⊕_{φ\*} on a uniform input with advantage at most 2^{−n/2 + o(n)}.

### 8.3 The function

Let P ∈ {IP^⊕_{φ\*}, SD^∨_{φ\*}} on X = (v₁, …, v_m, v′₁, …, v′_m) ∈ ({0,1}^n)^{2m}, written as a bit string
in this order (the layout of [BJR07]), N₀ = 2mn. Both are logspace-uniform formulas over AND and NOT:
SD^∨ has AND-depth D ≤ ⌈log₂m⌉ + ⌈log₂n⌉ + 1, and IP^⊕ (XOR as two AND levels) has
D ≤ 2⌈log₂(mn)⌉ + 1. Let P̂ be the encoding of Theorem 4.3 applied to P: Barrington programs over S₅
of length C = 4^D (so C ≤ 16N₀² for SD and C ≤ 4N₀⁴ for IP), one chain, swept as in Section 4.2,
with random S₅ elements sampled from slots of q = 7κ cells, κ = ⌈log²N₀⌉. Its input is the layout
λ(X, ρ) = [7 pad cells] block₀ … block_{N₀−1}, where block i holds 2qC slot cells and then the bit
X_i; so N := 7 + N₀(2qC + 1), which gives N ≤ 225·N₀³·log²N₀ for SD and N ≤ 60·N₀⁵·log²N₀ for IP.
P̂ is perfectly correct, and by Theorem 4.3 it is within 2N·2^{−4κ} of a simulator that sees only
P(X).

Fix inputs x₀, x₁ with P(x_b) = b whose bits are computable from (b, index) in space O(log N)
(SD: all zeros, all ones; IP: all zeros, one intersecting pair). Define

  **g(b, ρ) := P̂(λ(x_b, ρ)),**

with input b followed by the layout, the N₀ cells for X being ignored placeholders. So g maps
N + 1 cells to N cells, and an inverter's resources are measured in N. g is computed with O(1)
scans and O(log N) memory: one scan substitutes x_b while copying the layout, and the machine of
Theorem 4.3 follows (O(1) reversals in total, O(1) bits of data memory, an input-independent
trajectory). The sweep padding of [PY14, §3.2] is what keeps the encoder's reversal count constant on the
permuted layout of [BJR07]: every program element sweeps all of X in tape order, so the encoder
never routes. All the routing cost sits in the decoder, which must multiply the components in
sweep order, a transposition of the tape. (The reduction below, run without A, shows that decoding
P̂ itself needs more than a·log N reversals at memory N^{1/5−ε} for IP.)

*Output convention.* An inverter writes its output on a designated tape from the cell where that
tape's head starts, up to the first blank. Any output that is not N + 1 symbols of {0, 1} counts as
a failure.

*Success.* For an inverter A at length N, Succ_A := Pr_{b, ρ, coins}[g(A(g(b, ρ))) = g(b, ρ)] with
(b, ρ) uniform.

### 8.4 Results

**Theorem 8.4 (constant success).** Let t ≥ 1, let K := 3 for SD and K := 5 for IP, let
ε ∈ (0, 1/(2K)) for SD and ε ∈ (0, 1/K) for IP, ε′ := Kε/2, and let α ∈ (0, 1]. Let c ≥ 4/ε′ for
IP, and c ≥ 5/ε′ for SD (Section 8.2). There is a > 0 such that, for all large n
with m = n^{1/c} an integer, at length N = N(n) no randomized (r, s, t)-algorithm with
- SD: r ≤ a·log N/log log N and s ≤ N^{1/6−ε},
- IP: r ≤ a·log N and s ≤ N^{1/5−ε}

has Succ ≥ α. By Lemma 8.2 the same holds for online-coin inverters with ε/2 in place of ε (which
halves ε′, so c, a and the admissible lengths change accordingly). The SD case rests on the
corrected polarity of SD and on our derivation of the relation between c and ε (Section 8.2); it
was added after the last full review and has had one further automated check only (it checked the polarity and the parameters against [BJR07]). The IP case does not use either.

*Proof.* Let A have Succ_A ≥ α, let p_b be its success given b, and pick b\* with p_{b\*} ≥ α. Put
q′ := (1 − α)/(2 − α) < 1/2. The decider D for P, on input X:
1. writes λ(X, ρ) in one scan and computes z := P̂(λ(X, ρ)) as in Section 8.3, and keeps a copy of z;
2. runs A on z, keeping a 3-valued flag that records whether A's output head is left of, on, or
   right of its start cell (A's running time is not bounded, so D cannot count the displacement);
3. returns that head to its start cell, checks the output format, computes g(b′, ρ′) from A's
   output (on fresh tapes) and compares it with the copy of z;
4. outputs b′ if the check passes, and otherwise b\* with probability q′ and 1 − b\* with
   probability 1 − q′.
D is a distribution over deterministic automata (the coins ρ, the last coin and A's automaton are
drawn and hardwired, indexed by O(log N)-bit counters), with r_D ≤ r + 20, s_D ≤ s + O(log N) and
t_D = t + O(1).

*Verified answers are correct.* If g(b′, ρ′) = z, decoding both sides gives b′ = P(x_{b′}) = P(X),
because the chain telescopes for every choice of the random elements (perfect correctness).

*Distribution.* By Theorem 4.3, z and g(P(X), U) are both within 2N·2^{−4κ} of the simulator's
output on P(X), so they are within Δ₂ := 4N·2^{−4κ} of each other, and A verifies on X with
probability at least p_{P(X)} − Δ₂.

*Error.* If P(X) = b\*, D is correct with probability ≥ (α − Δ₂) + (1 − α)q′; otherwise with
probability ≥ 1 − q′. Both are ≥ 1/(2 − α) − Δ₂, so D has two-sided error at most
(1 − α)/(2 − α) + Δ₂ < 1/2 on every X, for large n.

*Parameters.* N ≤ 60·N₀⁵·log²N₀ (IP) gives log N = Θ(log N₀), and s ≤ N^{1/5−ε} gives
s_D ≤ N₀^{1−5ε}·(60 log²N₀)^{1/5} + O(log N₀) ≤ N₀^{1−ε′}. With a := a₂/(2K), where a₂ is the
constant of [BJR07, Thm 2(a)] at (c, t_D, δ), r ≤ a·log N gives r_D ≤ a₂·log N₀ for large n. So D
contradicts [BJR07, Thm 2(a)] for f = IP. For SD the same arithmetic with N ≤ 225·N₀³·log²N₀ gives
s_D ≤ N₀^{1/2−ε′} and r_D ≤ a₈·log N₀/log log N₀, contradicting [BJR07, Cor. 8]. ∎

**Theorem 8.5 (negligible success and hiding, IP).** Let t ≥ 1, ε ∈ (0, 1/5), ε′ := 5ε/2 and
c ≥ 4/ε′. There is a = a(c, t) > 0, independent of any success parameter, such that for all large n
with m = n^{1/c} an integer, with N = N(n) and Δ₂ = 4N·2^{−4⌈log²N₀⌉}:
1. every randomized (r, s, t)-algorithm with r ≤ a·log N and s ≤ N^{1/5−ε} has
   **Succ ≤ 2^{−n/4} + Δ₂ + 2^{−mn−1}**;
2. every such algorithm T with one output bit has
   |Pr[T(g(1, U)) = 1] − Pr[T(g(0, U)) = 1]| ≤ 2^{−n/4} + 2Δ₂ + 2^{−mn}.
Since n = N^{Ω(1)} and Δ₂ = N^{−Ω(log N)}, both bounds are N^{−ω(1)}: g is strongly one-way against
the class, and, as g(0, ·) and g(1, ·) have disjoint images, b ↦ g(b, ρ) is a perfectly binding
commitment that hides b from the class.

*Proof.* (1) Let D′ be steps 1–3 of the decider above, outputting b′ if verified and a fair coin
otherwise. Since verified answers are correct, Pr[D′(X) = P(X)] − Pr[D′(X) ≠ P(X)] = Pr[verify | X]
for every X. Lemma 8.3, averaged over the automata in the support of D′ (taken at t_D, ε′ and
a := a₀(c, t_D)/(2K), with the arithmetic of Theorem 8.4), gives E_X[Pr[verify | X]] ≤ κ_D·2^{−n/2}
≤ 2^{−n/4} for large n, as log₂κ_D = o(n). On the other side, Pr[verify | X] ≥ p_{P(X)} − Δ₂, and
under the uniform X the bias of IP^⊕_{φ\*} (an inner product of mn bit pairs) is
|Pr[P(X) = b] − 1/2| = 2^{−mn−1}, so E_X[Pr[verify | X]] ≥ (p₀ + p₁)/2 − 2^{−mn−1} − Δ₂ =
Succ − 2^{−mn−1} − Δ₂. (2) Let t_b := Pr[T(g(b, U)) = 1] and let D″ compute z and output T(z). For X
with P(X) = b, Pr[T(z) = 1] is within Δ₂ of t_b (Theorem 8.4, Distribution). With
π_b := Pr[P(X) = b], the advantage of D″ is π₁(2t₁ − 1) + π₀(1 − 2t₀) ± 2Δ₂ = (t₁ − t₀) +
(π₁ − π₀)(t₁ + t₀ − 1) ± 2Δ₂ ≥ (t₁ − t₀) − 2^{−mn} − 2Δ₂ (wlog t₁ ≥ t₀), and Lemma 8.3 bounds it
by 2^{−n/4}. Finally
N ≤ 60·N₀⁵·log²N₀ and n = (N₀/2)^{c/(c+1)} give n = N^{Ω(1)}. ∎

**Proposition 8.6 (tightness).** For P ∈ {SD, IP}, a deterministic (O(log N), O(log N), 4)-
algorithm inverts g with probability 1 on every point of its image. So inverting g_IP takes
Θ(log N) reversals: O(log N) suffice with memory O(log N), and a·log N do not suffice even with
memory N^{1/5−ε}.

*Proof.* The tool is tape merge sort: M records of O(log N) bits with O(log N)-bit keys are sorted
with three tapes, O(log M) reversals and O(log N) memory (in each of ⌈log₂M⌉ rounds, distribute runs
of length 2^j alternately to two tapes, rewind, merge with the two current records in memory and
fixed run lengths kept by counters, rewind); [BJR07, p. 2] state the sorting bound, citing
[GS05]. The inverter:
1. *Tag.* One scan of z writes, for each component, a record (k, code) with its chain index k
   (sweep number times N₀ plus the position in the sweep's direction), M = N₀·C records.
2. *Sort* the records by k.
3. *Decode.* One pass multiplies the components in chain order; the product is the identity or the
   target 5-cycle, which gives b′ = P(X) (if it is neither, z is not in the image).
4. *Rebuild.* One pass computes, for k = 0, …, M − 2, the program element e_k on the input x_{b′}
   (an O(log N)-space index walk; x_{b′} is computable from (b′, index)), R_k := e_k⁻¹R_{k−1}c_k with
   R_{−1} := id (Kilian's bijection), and writes (address of R_k's slot, code(R_k)).
5. *Sort* these records by address.
6. *Write ρ′.* One scan of the layout writes b′, each slot's element as its first code < 120 (so the
   rejection sampler reads it back), and zeros elsewhere.
Kilian's bijection gives the unique chain with c_k = R_{k−1}⁻¹e_kR_k for k < M − 1, and the last
component matches because a preimage with this b′ exists and forces the chain. So g(b′, ρ′) = z.
Steps 1, 3, 4, 6 take O(1) reversals and steps 2, 5 take O(log M) = O(log N), with memory O(log N). ∎

**Remark 8.7 (not reviewed).**
- *A sharper distance.* Using the same ρ for z and g(P(X), ρ), the event that some slot's sampler
  fails depends on ρ only and has probability at most N·2^{−4κ}; given that no slot fails, the
  random elements are independent and uniform, and by Kilian's lemma both outputs have the same law.
  So Δ₂ in Theorems 8.4 and 8.5 can be replaced by N·2^{−4κ}, with no use of the simulator.
- *Every block length (IP).* The proof of Lemma 8.3 uses Prop. 1 of [BJR07], which has no relation
  between m and n, and two inequalities in m, n. With m := ⌊n^{1/c}⌋ and φ\* built from ⌈√m⌉
  blocks, both inequalities still hold when (c + 1)·ε′ > 3, so Theorem 8.5 holds at every sufficiently large n (the function is
  defined at every n), and
  the lengths N(n) are polynomially dense (consecutive ratios bounded by a constant). This removes
  the restriction that m = n^{1/c} be an integer, which makes the admissible lengths very sparse
  (c ≥ 160 at ε = 0.01).

**Reach.** Theorems 8.4–8.5 add an unconditional, tight data point: against read/write streams
the inversion reversal complexity of a constant-scan function is Θ(log N). They say nothing about
inverters with ω(log N) reversals. Every such inverter can sort, and a function whose only obstacle
is the decoder's transposition is inverted by sorting (Proposition 8.6). Going above log N would
need either a lower bound for a class that can sort, or a conditional version of the same shape:
if a ⊕L-complete problem has no randomized polylog-reversal, polynomial-memory algorithm, then some
constant-scan function is one-way against that class. That would follow from the reduction above
with the encoding of Lemma 4.4 in place of Theorem 4.3, if that encoding keeps O(1) encoder
reversals on the input layout used (not checked).

## 9. Unreviewed and conjectural items (not claimed)

The following are less checked than Sections 3–7, are sketches, or are conjectures. We list them
so that the boundaries of the claims above are visible.
- *Sharper general-r bound for Lemma 3.2:* time 2^{O(r(s + log n + log r))}·poly(n), from a
  tape-length bound U = 2^{O(s)}·r·(n + r) for the case "head 1 monotone".
- *Leftward heads in Lemma 5.2:* incomplete as written; not used. The convention "output = a
  stream's content up to its head's final position" reduces to Lemma 5.2 by one extra non-moving
  step that marks the scanned cells at the halt; this reduction is not checked.
- *Preloaded streams.* Whether Theorem 5.3 holds when the second stream starts with uniformly
  random bits (the variant mentioned in the outline of [PY14, Thm 8]) is open.
- *Cellular-automaton steps in three scans.* One step of a radius-ρ two-dimensional cellular
  automaton is computed by an oblivious two-tape machine in three scans; with Decode-hardness
  [AIK10, Cor. 6.2] this would give an OWF at three scans from a specific assumption. The ρ = 3
  form needed for that application is less checked. (Corollary 4.5 makes it a special case.)
- *Subexponential inversion on the tent:* every oblivious machine on the tent trajectory is
  inverted in 2^{O((s_d + 1)n/log n)} (Theorem 4.10's programme on Theorem 7.3's decomposition).
- *Any monotone phase 3:* Theorem 7.10 with 2^{⌊n/2⌋}·|Γ|^{O(√n)}·poly(n) for every phase-3 path
  in which each step moves one head. No proof is given here, and this is not claimed.
- *An explicit constant in Theorem 7.6, and odd n:* c = min(c₀, 1)/(256(D + 2)) for every
  n ≥ 16(D + 2), by contracting the cycles of the [DSW, §6] construction. Not checked.
- *A window cap for f_P:* a pathwidth programme in the order of the [BY] labels gives
  2^{2c_L n + O(D)} with c_L = O(√ε_BY + 1/K_BY), better than 2^{n/2} only for small enough
  [BY] parameters. The constant is not checked.
- *A windowed variant of M_P* (the trajectory of Theorem 7.6 followed by a reversal-free tail,
  r = 4, s_d = 0, alphabet 2^{O(w)}): primal treewidth ≥ tw(h ∪ g) − 1 and every vertex cover of
  its primal graph of size ≥ (1 − 1/w)n − 4, yet the argument of Theorem 7.10 still applies to it,
  and its primal pathwidth is ≤ ⌊n/2⌋ + w − 1. No proof is given here.
- *Theorem 7.5 at r = D + 1 for one machine* (BY maps as phases); superseded in r by Theorem 7.6.
- *The converse at polylogarithmic scans:* logspace-uniform FNC^j ⊆ FSTP(O(log^{j+1} n),
  O(log n), 4), by level-by-level evaluation with external merge sort (the decision form is
  attributed to [Pip79] by [HS08, §4.3]). Sketch only; with it, an OWF at polylogarithmic scans
  (t ≥ 4, polynomial time) would be equivalent to an OWF in logspace-uniform FNC.
- *Conjectures (no example is known; open in both directions).* (i) The tent-Goldreich
  function y_i = x_i ⊕ x_{a(i)} ⊕ x_{b(i)} ⊕ (x_{i−1} ∧ x_{a(i)+1}), with a, b the two inverse tent
  branches, computed by an oblivious four-scan machine with s_d = O(1), is 2^{n^{1/2+δ}}-secure for
  some δ > 0; this would separate the security of r = 3 and r = 4 for T = o(n^{1+2δ}/log² n).
  (ii) f_P is 2^{γn}-secure for some γ > 0; by Theorem 7.10 only γ ≤ 1/2 is possible. (iii)
  Three-phase trajectories of types (I, I, D) and (I, D, D) have run graphs of treewidth o(n); this
  would give, through a guess-and-cut argument (a sketch), inversion in 2^{βn + o(n)} with β < 1
  for every s_d = 0 machine of type (I, D, I, D), order (1, 2, 1). Each of (i) and (ii) implies
  that OWFs exist.

## 10. Limits and open problems

**What is decided.** At O(log n) memory the existence of an OWF at r scans is: never for r ≤ 2;
equivalent to an OWF in FL for every constant r ≥ 3 (Theorem 4.7; for constant r, without the
threshold 3, this follows from [PY14, Cor. 1], [RS21] and [HS08, Thm 4.9(a)]); and at
polylogarithmic r, with a polynomial time bound, an OWF at these scan counts gives an OWF in
logspace-uniform FNC
(Theorem 6.5), while the converse is only sketched (Section 9). Whether OWF existence implies an OWF in FL, or in logspace-uniform NC, is open,
and we know of no published answer; [AIK04] reach NC⁰₄ from ⊕L/poly and NL/poly, not from P.

**Open questions, stated to be testable.**
1. *O(1) scans and NC¹.* Is FST(O(1), O(log n), O(1)) ⊆ NC¹? For OWFs the question no longer
   matters: [RS21, §4] recall from [AIK04] that OWFs in DLOGTIME, uniform NC¹, L and ⊕L are
   equivalent, and [RS21, Thm 32] removes the need for Lemma 4.4. As a class question it is open
   to us: Proposition 4.6 with [Bor77] gives logspace-uniform FNC², and [HS08, Cor. 4.14] gives
   depth O(log³ n); we know no better.
   *Meta-complexity.* [RS21, Thm 1] state "There is a one-way function computable in uniform NC¹
   if and only if KT is bounded-error hard on average." Composed with Theorem 4.7, this would say
   that an OWF at three scans exists if and only if KT is bounded-error hard on average. The
   security notions and uniformity conventions on the two sides have not been matched, so we do
   not state this as a corollary; matching them is a checkable task.
2. *Security at four scans.* Is there an oblivious four-scan machine with s_d = O(1) whose
   function is not inverted in 2^{γn} for some γ > 0 that we can name? Theorem 7.10 rules out
   γ ≥ 1/2 on the trajectory of Theorem 7.6 at s_d = 0; a candidate must change the trajectory.
   A falsifiable form: for the tent-Goldreich function, measure the best guess-and-determine
   depth as a function of n; the conjecture (i) of Section 9 predicts growth faster than n^{1/2+δ}.
3. *Explicitness.* Effective values of the constants of [BY] (and of Breuillard's strong Tits
   alternative, which they use) would make Theorem 7.6 explicit.
4. *The scan cost of preloaded randomness* (Section 9).
5. *Prior art.* Section 11.
6. *Above the sorting threshold.* Is some O(1)-scan function one-way against randomized
   read/write stream algorithms with polylogarithmically many reversals and polynomial memory?
   Unconditionally this needs a lower bound for a class that can sort. A conditional form in the
   shape of [DVV16]: if a ⊕L-complete problem has no such algorithm, then the reduction of
   Section 8, with the encoding of Lemma 4.4 in place of Theorem 4.3, gives one; whether that
   encoding keeps O(1) encoder scans on the needed input layout is not checked. For set
   disjointness, success below a constant (Theorem 8.4) is open: its hardness is one-sided
   (corruption), and Lemma 8.3 needs discrepancy.

**Reach.** Theorem 4.7 turns the constant-scan question into the FL question; it decides neither.
The barriers of Section 7 concern methods that are exponential in the width or separator size of
named graphs; they are not lower bounds for inverters, and they do not apply to algebraic attacks.

## 11. Prior work

- **Hernich and Schweikardt [HS08].** The model and the reversal count; ST(O(1), O(log n), O(1))
  ⊆ L in decision form (Thm 4.9(a)); a strict separation from AC⁰ (Remark 4.12); the run-length
  bound (Lemma 2.3); the tableau technique that Theorem 4.1 adapts (Thm 4.1). Proposition 4.6 is
  the function form, computed inside their proof of Lemma 4.8. The earlier streaming lower bounds
  are described in [BJR07, §1] (we did not read them): Grohe and Schweikardt [GS05] show that
  sorting with o(log N) reversals needs memory Ω̃(N^{1/5}), and Grohe, Hernich and Schweikardt
  [GHS06] extend the technique to decision problems (set equality, also for one-sided error); the
  query-processing bounds of [GrKS05] are in the same line. These are lower bounds for computing
  fixed functions; they neither imply nor contradict the results of Sections 3–7, and Section 8
  uses their skeleton technique through [BJR07, Prop. 1]. Reversal hierarchies: the introduction of [HS08] (arXiv v1) states that for one external
  tape "adding one single extra head reversal leads to a strictly larger ST(⋯) class" for all
  r(n) ∈ o(n/(log n)²), and gives hierarchies for several external tapes at reversal counts
  growing like (log n)^{1/k} (theorem bodies not read in this pass). These are separations of
  decision classes for one external tape, or at non-constant reversal counts; neither gives the
  3-versus-4-scan separation of Corollary 7.9(1), which concerns computing a function with t ≥ 2
  oblivious tapes, O(1) data memory and a time bound. Chen and Yap [CY91] (read in the 1986
  technical-report version; the SIAM version was not read) count reversals over all heads,
  input tape included, for deterministic machines. Their hierarchy theorem (TR Thm 17) needs
  (r₂(n))² = o(r₁(n)) and r₂(n) = Ω(log n), as do their simulation and tape-reduction theorems;
  the report does not mention oblivious machines or time lower bounds. Its closing remarks
  (§8(2)) state without proof or citation that "there are languages accepted with k reversals but
  not with k-1 reversals", a statement about decision classes with no time bound. So the report
  neither states nor implies Corollary 7.9(1). Text that appears only in the journal version is
  unread.
- **Beame, Jayram and Rudra [BJR07]** (read in full, author PDF, 10 pp.). Lower bounds for
  randomized read/write stream algorithms with two-sided error: Def. 1 (the model), Prop. 1 (the
  skeleton properties, from [GS05, GHS06]), Thm 2 and Cor. 3 (f^⊕_{φ\*}, inner product: no
  (a·log N, N^{1−ε}, O(1))-algorithm), Thm 4, Lemma 6 and Cor. 8 (set disjointness: no
  (a·log N/log log N, N^{1/2−ε}, O(1))-algorithm), and the remark (p. 2) that three tapes sort
  with O(log N) reversals. Their results are decision lower bounds; Section 8 turns them into
  one-wayness and hiding of an O(1)-scan function. Lemma 8.3 is the proof of their Thm 2(a)
  stated as an advantage bound; we did not search later work for such a statement.
- **Degwekar, Vaikuntanathan and Vasudevan [DVV16]** (abstract read). Fine-grained cryptography:
  primitives computable in a class and secure against the whole class, e.g. against AC⁰ from the
  parity lower bound. Section 8 has this shape, with reversal-bounded read/write streams in place
  of AC⁰ and [BJR07] in place of the parity lower bound. Follow-ups in fine-grained cryptography
  were not searched at source.
- **Bounded-storage model** (not read; leads only): Maurer [Mau92], Raz [Raz16], Guan and Zhandry
  [GZ19], Dodis, Quach and Wichs [DQW23]. This is the nearest body of unconditional security
  against memory-bounded adversaries. There the adversary reads a long random stream once (or has
  random access) with a memory bound; in Section 8 it has read/write tapes, any memory below
  N^{1/5−ε}, and a reversal bound. We have not checked whether any result there implies or
  contradicts Section 8.
- **Beame and Huynh-Ngoc** [BH08] (not read), a follow-up to [BJR07] on multiple read/write
  streams. It may contain stronger bounds, or an advantage form, which would bear on the label of
  Lemma 8.3.
- **Papakonstantinou and Yang [PY14], Yang [Y15].** Streaming OWFs: 5 passes over two streams
  from logspace-uniform NC¹, with Corollary 1 ("A streaming one-way function exists if a one-way
  function exists in Logspace", via [AIK04]), which is the direction (c) ⇒ (b) of Theorem 4.7;
  4 passes from a concrete assumption, the optimality claim of §7 (with, in the same passage, the
  statement that the optimality of their pass counts is open), and the one-stream impossibility
  [Y15, Thm 2.5], which improves on Kharitonov, Goldberg and Yung [KGY89]. Our Section 5 is a
  response to the optimality claim. Their sweep padding is the source of our layout.
- **Kharitonov, Goldberg and Yung [KGY89]; Yu and Yung [YY94].** Full texts not reached (IEEE
  proceedings only); we report them through refereed and thesis descriptions. [PY14, §1]: "a
  restricted form of the single-stream model with read-only (RO) input was studied in [KGY89,
  YY94]". [CM01, §1]: "Kharitonov et al. [12] proved that no generator that is either a one-way
  logspace machine or a one-way pushdown machine is a strong generator, even when the generator is
  only required to extend the input by a single bit", and their proofs "for one-way logspace
  machines and one-way pushdown machines (and for finite reversal logspace machines) depend on
  showing that the range of these generators can be recognized in polynomial time"; [YY94]
  "considered bidirectional finite state automata and bidirectional machines with sublogarithmic
  space (o(log n) space) as generators", proved that the former are not strong generators even at
  stretch one bit, and that the latter are not pseudorandom at superlinear stretch, again by
  recognizing the range in polynomial time. [Pap10, §5.1, fn. 3]: "[KGY89] shows that no PRG of
  linear stretch can be computed in logspace and a constant number of passes." *Overlap with this
  paper.* Range recognition for finite-reversal logspace machines on a read-only input is the
  decision part of Lemma 3.2 for one read-only tape whose head makes O(1) scans, with a
  write-only output; Lemma 3.2 adds read-write tapes, the case of a monotone input head with a
  reversing work tape (Case A), and exact counting and unranking. [YY94] concerns one read-only tape
  with unbounded reversals and o(log n) memory, a regime that neither contains nor is contained in
  Lemma 3.2 or Proposition 3.1. Neither paper, as described, has two read-write tapes, and neither
  touches Theorem 5.3. Since we did not read either paper, an overlap beyond these descriptions is
  possible.
- **Papakonstantinou [Pap10]** (PhD thesis, University of Toronto, 2010; read in full text for
  §§1.4, 3.5, 5.1–5.3, 5.5). Lemma 5.1.4: "Let k ∈ Z+ be a constant, and f be a function computed by
  a logspace transducer that makes k passes over the input. Then, there exists an algorithm that
  given f(x) computes x′ ∈ f⁻¹(f(x)) in time polynomial in |x|", where passes are scans ("r(n)
  passes (i.e r(n) − 1 head-reversals)", §5.2.1), proved from NL[O(1)] = NL (Cor. 3.5.11; NL[r] is
  logspace with r passes over a nondeterministic tape). It is stated there as improving the main
  result of [KGY89], and Allender's thesis [All85] is credited with inversion in NC (not read).
  This is the read-only, write-only-output special case of Lemma 3.2 (Case B with tape 1 read-only
  and no other external tape) and of Theorem 5.3 (read-only input stream, second stream only written). Theorem 5.2.3:
  from a 2^{n^ε}-hard OWF and an OWF in ⊕L/poly, an OWF in O(log n) space with log^{ε′} n passes
  over a read-only input (see the credit after Theorem 6.4). Theorem 3.5.1, NPdL[2] = NP (a
  logspace machine with a stack verifies NP witnesses in two passes by checking τ, τ^R, …), is close
  in technique to Theorem 4.1 (a reversed copy checked against the original). Corollary 3.5.13
  (under ETH, NL[ω(1)] ⊄ P) and §5.5 (NC⁰ functions of pathwidth w are inverted via
  satisfiability in nondeterministic space O(w), cited there from Georgiou and Papakonstantinou) are relatives of the width-based inverters of Section 4.4.
  [Pap10] does not consider two read-write tapes, the three-scan threshold or pass lower bounds
  with more than one stream.
- **Ren and Santhanam [RS21].** §3.7 states that the [AIK04] route from ⊕L to DLOGTIME is
  DLOGTIME-uniform (Theorems 28, 30, 32 and Remark 31, quoted before Lemma 4.4), which closes the
  uniformity step of [PY14, Cor. 1] and contains Lemma 4.4 in OWF form; Theorem 1 characterizes
  OWFs in uniform NC¹ by the average-case hardness of KT (Section 10).
- **Applebaum, Ishai and Kushilevitz [AIK04, AIK10].** Randomized encodings, the compiler from
  ⊕L/poly to NC⁰₄ (polynomial-time uniform as stated), the transfer lemma, and one-step
  cellular-automaton OWFs from Decode. [AIK10] contains no cellular-automaton OWF from a general
  assumption. The uniformity of the [AIK04] compiler (Lemma 4.4) is not stated in [AIK04], in
  Applebaum's thesis, in [PY14] or in [Y15]; it is stated, in DLOGTIME and OWF form, in [RS21].
- **Kilian [Kil88], Barrington [Bar89]** (not read; bibliographic data checked). Group-program
  randomization and width-5 programs for NC¹. We used them as stated in [AIK04, §2], [PY14, §3]
  and [Y15, p. 34]; the UT₅(F₂) programs of Section 4.2 are verified in the text.
- **Teng [Ten94].** Functions with ring or tree protocols of small communication are inverted by
  a layered cut programme; Lemma 3.2 is near in technique but is not an instance (its input bits
  are attached to data-dependent visits, and it counts).
- **Paul, Pippenger, Szemerédi and Trotter [PPST83]; Chung, Leighton and Rosenberg [CLR87].**
  *Known result:* every t-tape run graph has a book embedding with ≤ 2t pages, one per tape and
  direction of revisit. [CLR87, §1.2] state it without proof ("every k-tape Turing-machine graph
  is embeddable in a 2k-page book"); [PPST83, Lemma 3.2] prove it for block-respecting machines
  (G(M, x) ∈ H_{2l+1}: the path edges and, for each of the l work tapes, "revisits from the right
  and revisits from the left"), which with blocks and segments of one cell and one step is our run
  graph. Lemma 4.9 uses the same nesting argument but assigns arcs to reversals, which gives
  ≤ max(1, ρ) pages and planarity at ρ ≤ 2; neither paper states this. [PPST83, Thm 2.1] (sublinear
  segregators of H_r graphs) and the proof of [PPST83, Thm 3.3] (guess the records of a small
  vertex set, then check every vertex against its predecessors) are a technique source for the
  AND–OR search of Claim 4.11. [CLR87, Prop. 4.6] and [PPST83, Thm 5.1] give 3-page (H₃)
  families with no separators (bifurcators, segregators) of size o(n/log n), the same order as
  Theorems 7.2–7.3 on the tent; [CLR87, §4.2] leave open whether 3-page graphs can need Ω(n), which
  [BY] with [DSW] answer (as [DSW] state for the equivalent problem of [GKS89a]). Neither paper
  concerns machines with few reversals, inversion, or OWFs.
- **Li [Li85].** Read as Cornell technical report TR 85-667 (March 1985); the FOCS and JCSS versions
  were read at abstract level only. [Li85, Lemma 2]: the computation graph of a two-pushdown machine
  on any computation path is planar; [Li85, Thm 1]: a one-tape nondeterministic machine simulates
  two pushdown stores by guessing that graph laid out in recursive Lipton–Tarjan separator order.
  A head that reverses once acts as a pushdown store, so Lemma 4.9 at ρ ≤ 2 is close in content to
  Li's Lemma 2; the statements differ in model (read-write tapes with a reversal budget over all
  heads, against pushdown stores) and in graph (time steps, against pushed symbols). Li's Theorem 1
  is the technique source for Theorem 4.10 and Claim 4.11; it is a nondeterministic simulation, with no
  deterministic inversion and no counting.
- **Galil, Kannan and Szemerédi [GKS89a, GKS89b].** GKS state, without an explicit number of pages
  or proof, that computation graphs of Turing machines are k-pushdown graphs with k depending on
  the number of tapes, and prove that 3-pushdown graphs have sublinear separators if and only if
  one nondeterministic tape simulates two in subquadratic time. We read them as Columbia technical
  reports CUCS-301-87 and CUCS-303-87, and the journal versions at abstract level only (the
  abstracts agree with the reports). We found no reversal-indexed planarity statement (Lemma 4.9)
  or inversion algorithm there.
- **Parberry [Par87], Pippenger [Pip79].** Reversal-bounded machines in uniform NC (Theorem 6.5).
- **Bourgain and Yehudayoff [BY]; Dujmović, Sidiropoulos and Wood [DSW]; Katheder, Kaufmann,
  Pupyrev and Ueckerdt [KKPU].** Monotone expanders, 3-monotone expanders and layouts. A union of
  two increasing and one decreasing matching, read with one class reversed, is a separated layout
  with two queue pages and one stack page in the terminology of [KKPU]; we did not find our
  four-scan statements there.
- **Raspaud, Sýkora and Vrťo [RSV95]; Grohe and Marx [GM09].** De Bruijn cutwidth; separators
  and treewidth.
- **Amarilli, Monet and Senellart [AMS18].** Read in full (ICDT version and arXiv:1709.06188), with
  the main results of the journal successor [ACMS20]. Proposition 7.8 is not stated there: their
  objects are single-output monotone CNF/DNF and their compilations, not primal graphs of
  multi-output functions computed by machines. The closest statements are [AMS18, Thm 5] (a
  circuit of treewidth k has an equivalent d-SDNNF of size O(|C|·f(k)), f singly exponential) and
  [AMS18, Thm 25] (every d-SDNNF for a monotone DNF φ of arity a and degree d has size
  > 2^{⌊tw(φ)/(3a³d²)⌋} − 1). Together they give, for such φ computed by a circuit C of treewidth k,
  tw(φ) ≤ 3a³d²(log₂|C| + O(k)) + O(1): a single-output monotone relative of Proposition 7.8 (our
  combination, unreviewed, not stated in [AMS18]; it does not imply Proposition 7.8).

We searched for statements of Lemma 3.2, Theorem 4.7 (a), Theorem 5.3, Theorems 7.5–7.10 and
Theorems 8.4–8.5 in
the works above and found none beyond the special cases credited above ([Pap10, Lemma 5.1.4];
[KGY89] as described). The search is not exhaustive. The works citing [PY14] in Semantic Scholar and OpenAlex (five in all, December 2026) concern
private simultaneous messages, channel security and surveys; none treats pass counts or one-way
functions in the multi-stream model. The works citing [HS08] in OpenAlex (18 records, December
2026) concern query processing, sorting and set disjointness lower bounds, data compression with
read-write streams, grammar compression, stack machines and restricted randomness, among them
[Pap10]; by title and venue none treats inversion or one-way functions, and [Pap10] was read. The
works citing [KGY89] (20 in OpenAlex) and [YY94] (6) were listed by title: NC⁰ cryptography
([AIK04], [CM01]), compression of samplable sources, hard-core predicates, [PY14] and [Pap10]; we
read [CM01] §1, [Pap10] and the relevant paragraph of [TVZ05] (which credits [KGY89] with "no pseudorandom generator can be implemented as a
logspace machine with one-way access to the seed"). The search did not include Google Scholar. Not searched at source (leads found during the
search):
Greibach on visits, crosses and reversals of nondeterministic off-line machines [Gre78], Baker and
Book on reversal-bounded multipushdown machines [BB74], Jiang on constant-reversal one-tape
alternating machines [Jia90], and Maass, Schnitger, Szemerédi and Turán on two tapes against one.
Case A of Lemma 3.2 (a one-way input with a reversal-bounded work tape) is the kind of model
these study, for languages rather than inversion. This is absence of evidence only.

## 12. Review status and limitations

The status at the top applies. The arguments behind Sections 3–7 and an earlier version of
Section 8 were checked by automated reviews, and the errors they found were repaired; the
present text has been read by automated referees, and the repairs made after the last read
(among them the full proof of Theorem 4.2, the semantic definition of data memory in Section 2.1,
and the polarity of SD in Section 8.2) have not been re-checked. In Section 8, the
set-disjointness case of Theorem 8.4 and Remark 8.7 are not reviewed.

**Limitations.**
- *Sketches.* Several proofs here are sketches of longer arguments; the gaps most likely to hide an
  error are the soundness of the AND–OR search (Claim 4.11, now marked conditional), and Step 3
  of Theorem 7.10 (the nesting under the phase-3 convention). Step (2) of Theorem 7.6 (reading
  [DSW, §6] as a logspace table) is now the explicit Hypothesis 7.6-H.
- *Hypotheses from the literature.* Theorems 7.5–7.7 rest on [BY, Thm 1.2] and on [DSW, Thm 2]
  in the two-sided form given by the lemmas of their §6, read in the arXiv versions; their journal
  versions were not read and their numbering may differ.
- *Uniformity and constants.* Theorem 7.6's machine exists but is not explicit; its constant c is
  not explicit. Only even n is claimed.
- *Scope of Section 7.* Statements about width and separators of named graphs; not lower bounds
  on inversion.
- *Scope of Section 8.* Lower bounds against randomized read/write stream algorithms with
  a·log N reversals only, at the sparse lengths of [BJR07, Thm 2] (Remark 8.7 sketches every
  length for the inner product, unreviewed); the negligible bound is N^{−ω(1)}, not 2^{−N^{Ω(1)}},
  because of the sampler's statistical distance. Theorems 8.4 and 8.5 use the distance bound of
  Theorem 4.3, whose proof is a sketch; Remark 8.7 gives a direct two-line argument (unreviewed).

**What to attack first.** (1) Case A of Lemma 3.2 (attaching input bits to visits) and the pass
reduction of Theorem 5.3. (2) Claim 4.11's soundness by lowest common ancestor. (3) Theorem 7.6,
steps (1) and (2). (4) Novelty: the GKS journal versions (full text), the full texts of [KGY89] and [YY94]
(known to us only through [CM01], [Pap10] and [PY14]), Allender's thesis [All85], the leads
[Gre78, BB74, Jia90] for Case A of Lemma 3.2, the works citing [PY14] in Google Scholar, and, for
Corollary 7.9(1), the journal version of [CY91] and the hierarchy theorems of [HS08].
(5) Hypothesis 7.6-H, by writing out the index arithmetic of [DSW, §6].

## References

- [AIK04] B. Applebaum, Y. Ishai, E. Kushilevitz. Cryptography in NC⁰. FOCS 2004, pp. 166–175;
  SIAM Journal on Computing 36(4), pp. 845–888, 2006. Used: §2, §3, Def. 4.6, Fact 4.13, Lemmas
  4.10–4.17, Construction 4.16, Thm 4.18, Lemma 5.2, Thm 5.7.
- [AIK10] B. Applebaum, Y. Ishai, E. Kushilevitz. Cryptography by cellular automata or how fast
  can complexity emerge in nature? Innovations in Computer Science (ICS) 2010, pp. 1–19.
- [ACMS20] A. Amarilli, F. Capelli, M. Monet, P. Senellart. Connecting knowledge compilation
  classes and width parameters. Theory of Computing Systems 64(5), pp. 861–914, 2020. Read:
  arXiv:1811.02944v2, §1 (Results 1–5).
- [AMS18] A. Amarilli, M. Monet, P. Senellart. Connecting width and structure in knowledge
  compilation. ICDT 2018, LIPIcs 98, Article 6, pp. 6:1–6:17. Read: full text (LIPIcs PDF) and the
  extended version arXiv:1709.06188, Theorems 4, 5, 15, 25, Corollaries 16, 26, Lemma 28.
- [All85] E. Allender. Invertible Functions. PhD thesis, Georgia Institute of Technology, 1985.
  (Not read; known through [Pap10, §5.1].)
- [BB74] B. S. Baker, R. V. Book. Reversal-bounded multipushdown machines. Journal of Computer and
  System Sciences 8(3), pp. 315–332, 1974. (Not read; bibliographic data checked.)
- [Bar89] D. A. Barrington. Bounded-width polynomial-size branching programs recognize exactly
  those languages in NC¹. Journal of Computer and System Sciences 38(1), pp. 150–164, 1989.
  (Not read; bibliographic data checked.)
- [BIS90] D. A. M. Barrington, N. Immerman, H. Straubing. On uniformity within NC¹. Journal of
  Computer and System Sciences 41(3), pp. 274–306, 1990. (Not read; bibliographic data checked.)
- [BJR07] P. Beame, T. S. Jayram, A. Rudra. Lower bounds for randomized read/write stream
  algorithms. STOC 2007, pp. 689–698, doi 10.1145/1250790.1250891. Read: author PDF in full; used Def. 1, Prop. 1, Defs. 5–8, Thm 2 with its proof, Cor. 3, Thm 4 with its proof,
  Lemma 6, Cor. 8, p. 2.
- [Bor77] A. Borodin. On relating time and space to size and depth. SIAM Journal on Computing
  6(4), pp. 733–744, 1977. Theorem 2 and the note after Theorem 4.
- [BPRR95] D. Barth, F. Pellegrini, A. Raspaud, J. Roman. On bandwidth, cutwidth, and quotient
  graphs. RAIRO Informatique Théorique et Applications 29(6), pp. 487–508, 1995. (Not read;
  bibliographic data checked; known through [RSV95])
- [BH08] P. Beame, D.-T. Huynh-Ngoc. On the value of multiple read/write streams for
  approximating frequency moments. ECCC TR08-024, 2008 (title and authors checked on the ECCC
  page; not read).
- [BY] J. Bourgain, A. Yehudayoff. Expansion in SL₂(ℝ) and monotone expanders. Geometric and
  Functional Analysis 23(1), pp. 1–41, 2013; STOC 2012 ("Monotone expansion"), pp. 1061–1078. Read: arXiv:1108.2555v1 ("Monotone
  expansion"), §0, Lemma 1.1 and its proof, Theorem 1.2.
- [CM01] M. Cryan, P. B. Miltersen. On pseudorandom generators in NC⁰. MFCS 2001, LNCS 2136,
  pp. 272–284, doi 10.1007/3-540-44683-4_24. Read: author copy, §1 and the bibliography.
- [CLR87] F. R. K. Chung, F. T. Leighton, A. L. Rosenberg. Embedding graphs in books: a layout
  problem with applications to VLSI design. SIAM Journal on Algebraic and Discrete Methods 8(1),
  pp. 33–58, 1987. Read: full text (author copy); used §1.2, Theorem 4.1, Proposition 4.6, §4.2.
- [CY91] J. Chen, C.-K. Yap. Reversal complexity. SIAM Journal on Computing 20(4), pp. 622–638,
  1991, doi 10.1137/0220039; conference version in Structure in Complexity Theory 1987, pp. 14–19.
  Read: technical report version, J. Chen, C.-K. Yap, "Reversal complexity", Courant Institute
  TR 216, New York University, April 1986 (scan on archive.org), in full; its abstract matches the
  journal abstract. The journal version was not read.
- [DQW23] Y. Dodis, W. Quach, D. Wichs. Speak much, remember little: cryptography in the bounded
  storage model, revisited. EUROCRYPT 2023. (Not read; bibliographic data not checked at source.)
- [DVV16] A. Degwekar, V. Vaikuntanathan, P. N. Vasudevan. Fine-grained cryptography. CRYPTO 2016;
  IACR ePrint 2016/580. Read: abstract only.
- [DSW] V. Dujmović, A. Sidiropoulos, D. R. Wood. Layouts of expander graphs. Chicago Journal of
  Theoretical Computer Science 2016, Article 1. Read: arXiv:1501.05020v3, Theorem 2, §1.2–1.3, §6.
- [Fre90] E. C. Freuder. Complexity of K-tree structured constraint satisfaction problems. AAAI
  1990, pp. 4–9. (Bibliographic data confirmed; k-tree CSPs solved in O(n·d^{k+1}).)
- [Gre78] S. A. Greibach. Visits, crosses, and reversals for nondeterministic off-line machines.
  Information and Control 36(2), pp. 174–216, 1978. (Not read; bibliographic data checked.)
- [GHS06] M. Grohe, A. Hernich, N. Schweikardt. Randomized computations on large data sets: tight
  lower bounds. PODS 2006, pp. 243–252. (Not read; bibliographic data checked.)
- [GKS89a] Z. Galil, R. Kannan, E. Szemerédi. On nontrivial separators for k-page graphs and
  simulations by nondeterministic one-tape Turing machines. Journal of Computer and System
  Sciences 38(1), pp. 134–149, 1989; STOC 1986, pp. 39–49. Read: Columbia University technical
  report CUCS-301-87, Theorem 1; the journal version at abstract level only.
- [GKS89b] Z. Galil, R. Kannan, E. Szemerédi. On 3-pushdown graphs with large separators.
  Combinatorica 9(1), pp. 9–19, 1989. Read: Columbia University technical report CUCS-303-87;
  the journal version at abstract level only.
- [GM09] M. Grohe, D. Marx. On tree width, bramble size, and expansion. Journal of Combinatorial
  Theory, Series B 99(1), pp. 218–228, 2009. Read: author copy (June 2008), Lemma 9 and
  Proposition 1.
- [GS05] M. Grohe, N. Schweikardt. Lower bounds for sorting with few random accesses to external
  memory. PODS 2005, pp. 238–249. (Not read; bibliographic data as in [BJR07]; known through
  [BJR07, §1].)
- [GZ19] J. Guan, M. Zhandry. Simple schemes in the bounded storage model. EUROCRYPT 2019. (Not
  read; bibliographic data not checked at source.)
- [GrKS05] M. Grohe, C. Koch, N. Schweikardt. Tight lower bounds for query processing on streaming
  and external memory data. ICALP 2005, LNCS 3580, pp. 1076–1088; Theoretical Computer Science
  380(1–2), pp. 199–217, 2007. (Not read; bibliographic data checked.)
- [Hen65] F. C. Hennie. One-tape, off-line Turing machine computations. Information and Control
  8(6), pp. 553–578, 1965. (Not read; bibliographic data checked.)
- [HS08] A. Hernich, N. Schweikardt. Reversal complexity revisited. Theoretical Computer Science
  401(1–3), pp. 191–205, 2008. Read: arXiv:cs/0608036v1, whose numbering we use: Def. 2.1–2.2,
  Lemma 2.3, Thm 3.1, Thm 4.1, Lemma 4.8 with proof, Thm 4.9, Remark 4.12, Cor. 4.14, §4.3.
- [Jia90] T. Jiang. On the complexity of 1-tape ATMs and off-line 1-tape ATMs running in
  constant reversals. Theoretical Computer Science 76(2–3), pp. 323–330, 1990. (Not read;
  bibliographic data checked.)
- [KGY89] M. Kharitonov, A. V. Goldberg, M. Yung. Lower bounds for pseudorandom number
  generators. 30th FOCS, 1989, pp. 242–247, doi 10.1109/SFCS.1989.63485. (Full text not reached;
  abstract read; content as described in [CM01, §1], [Pap10, §§1.4.2, 5.1], [PY14, §1] and
  [Y15, p. 28].)
- [Kil88] J. Kilian. Founding cryptography on oblivious transfer. STOC 1988, pp. 20–31. (Not read;
  bibliographic data checked.)
- [KKPU] J. Katheder, M. Kaufmann, S. Pupyrev, T. Ueckerdt. Transforming stacks into queues: mixed
  and separated layouts of graphs. STACS 2025, LIPIcs 327, pp. 56:1–56:18,
  doi 10.4230/LIPIcs.STACS.2025.56; arXiv:2409.17776. Read: arXiv version, §1 (grid view),
  Observation 14, §5.
- [Lev87] L. A. Levin. One-way functions and pseudorandom generators. Combinatorica 7(4),
  pp. 357–363, 1987. Read: author copy, §5.1.
- [Li85] M. Li. Simulating two pushdown stores by one tape in O(n^{1.5}√(log n)) time. FOCS 1985,
  pp. 56–64; Journal of Computer and System Sciences 37(1), pp. 101–116, 1988. Read: Cornell
  University technical report TR 85-667 (March 1985, preliminary version), Theorem A, Lemma 2,
  Theorem 1, Theorem 6; the JCSS version at abstract level only (its numbering may differ).
- [LT79] R. J. Lipton, R. E. Tarjan. A separator theorem for planar graphs. SIAM Journal on
  Applied Mathematics 36(2), pp. 177–189, 1979. (Not read; bibliographic data checked.)
- [Mau92] U. Maurer. Conditionally-perfect secrecy and a provably-secure randomized cipher.
  Journal of Cryptology 5(1), 1992. (Not read; bibliographic data not checked at source.)
- [Pap10] P. A. Papakonstantinou. Constructions, Lower Bounds, and New Directions in Cryptography
  and Computational Complexity. PhD thesis, University of Toronto, 2010. Read: §1.4, §3.5
  (Thm 3.5.1, Cor. 3.5.9–3.5.13), §5.1 (Example 5.1.1, Fact 5.1.2, Lemma 5.1.4), §5.2
  (Thm 5.2.3), §5.5.
- [Par87] I. Parberry. An improved simulation of space and reversal bounded deterministic Turing
  machines by width and depth bounded uniform circuits. Information Processing Letters 24(6),
  pp. 363–367, 1987. Used: §2, Theorem 3.1 and its proof, Corollary 3.3.
- [Pip79] N. Pippenger. On simultaneous resource bounds. FOCS 1979, pp. 307–311. (Not read;
  bibliographic data checked; known through [HS08, §4.3] and [HS08, p. 12]: NC is polynomial time
  with polylogarithmic reversals, depth O(r·(log T)⁴))
- [PPST83] W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter. On determinism versus
  non-determinism and related problems. FOCS 1983, pp. 429–438. Read: preliminary version (Claremont
  HMC faculty scholarship copy), §2 (Theorem 2.1), §3 (Lemma 3.2, Theorem 3.3), §5 (Theorem 5.1).
- [PY14] P. A. Papakonstantinou, G. Yang. Cryptography with streaming algorithms. CRYPTO 2014,
  LNCS 8617, pp. 55–70. Used: §1, §2, §3.1–3.2, Theorem 8 (outline), Table 2, §7.
- [Raz16] R. Raz. Fast learning requires good memory: a time-space lower bound for parity
  learning. FOCS 2016. (Not read; bibliographic data not checked at source.)
- [RS21] H. Ren, R. Santhanam. Hardness of KT characterizes parallel cryptography. CCC 2021,
  LIPIcs 200, pp. 35:1–35:58. Read: LIPIcs PDF, §3.7 (Theorems 28, 30, 32, Remark 31),
  Definition 21, §4 (Theorem 1).
- [RSV95] A. Raspaud, O. Sýkora, I. Vrťo. Cutwidth of the de Bruijn graph. RAIRO Informatique
  Théorique et Applications 29(6), pp. 509–514, 1995. Theorem 2.1.
- [SS10] S. Samer, S. Szeider. Constraint satisfaction with bounded treewidth revisited. Journal of
  Computer and System Sciences 76(2), pp. 103–114, 2010; CP 2006, pp. 499–513. Read: author
  copy, Lemma 2(3) and its proof (we use the argument, not the printed inequality).
- [TVZ05] L. Trevisan, S. Vadhan, D. Zuckerman. Compression of samplable sources. Computational
  Complexity 14(3), pp. 186–227, 2005. Read: §1 and the opening of the logspace-sampler section.
- [Ten94] S.-H. Teng. Functional inversion and communication complexity. Journal of Cryptology
  7(3), pp. 153–170, 1994.
- [YY94] X. Yu, M. Yung. Space lower-bounds for pseudorandom-generators. Structure in Complexity
  Theory Conference 1994, pp. 186–197, doi 10.1109/SCT.1994.315805. (Full text not reached;
  abstract read; content as described in [CM01, §1].)
- [Y15] G. Yang. Cryptography and Randomness Extraction in the Multi-Stream Model. PhD thesis,
  Tsinghua University, 2015. Used: Def. 1.1, Thm 2.5, Thm 2.8 and its proof, Cor. 2.9, §2.6,
  pp. 33–38, 52.
