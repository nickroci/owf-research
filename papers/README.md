# Research notes

Paper proofs on barriers in meta-complexity and for deriving circuit lower bounds from one-way
functions. They are separate from the Lean development in this repository: **nothing here is
machine-checked, and nothing here has been peer reviewed.** Each paper has been checked by automated review only, and
each states its own review status and scope limits. A read by an outside expert is needed before
any result is claimed. The results are barriers; they are not a route to one-way functions, to
circuit lower bounds or to P ≠ NP.

| paper | summary | status |
|---|---|---|
| [One-way functions and NEXP ⊆ P/poly in algebrizing worlds](owf_nexp_algebrization.md) | Oracle constructions at which a uniformly secure one-way function exists and NEXP ⊆ P/poly, in the Impagliazzo–Kabanets–Kolokolova, Aaronson–Wigderson, affine and plain relativization frames; so, for stated ranges of security, "a uniform one-way function exists ⇒ NEXP ⊄ P/poly" is not provable from arithmetic checkability, has no relativizing or affinely relativizing proof, and fails at an Aaronson–Wigderson pair. | Main paper. Draft; automated review only, not peer reviewed. Several theorems are conditional on lemmas of the paper, and one claim is contested between reviews; see its Section 11. |
| [An oracle consistent with arithmetic checkability relative to which one-way functions exist](ikk_owf_oracle.md) | An unconditional ACT∗-consistent oracle with a one-way function, and one where it coexists with NP ⊆ P/poly. | Earlier draft, consolidated into the main paper (Theorems I₀ and I there). Automated review only, not peer reviewed. |
| [An oracle consistent with arithmetic checkability relative to which NEXP has polynomial-size circuits](ikk_nexp_oracle.md) | An ACT∗-consistent oracle with NEXP ⊆ P/poly for oracle queries of unrestricted length. | Earlier draft, consolidated into the main paper (Theorem N there). Automated review only, not peer reviewed. |
| [An oracle relative to which Hirahara's coNP/poly reduction conjecture for Gap-MINKT fails](hirahara_conj5_oracle.md) | With probability 1 over the injection oracle of Impagliazzo's CCC 2011 Theorem 3, with the restrictions that keep the holes hidden, DistNP ⊆ AvgP and coNP ⊄ i.o.-NP/poly hold together: for every c < 1/8, the language of holes is not decided by nondeterministic machines of time 2^{n^{1/4}/2} with 2^{n^c} bits of advice, nor by nondeterministic oracle circuits of size 2^{n^c}. So Hirahara's conjecture that Gap-MINKT is NP-hard under coNP/poly-Turing reductions (FOCS 2018, Conjecture I.5; ECCC Open Question 2.1) has no relativizing proof for parameters at least those his theorem yields at the oracle, and "NP ⊄ coNP/poly ⇒ DistNP ⊄ AvgP" (in the standard sampler conventions, which the paper states) has no relativizing proof. | Draft; automated review only, not peer reviewed, not machine-checked. The conjecture corollary rests on Hirahara's statement that his proofs relativize. The small-τ form of the conjecture and Ren–Santhanam's Open Problem 1.20 are not addressed. |
| [Pass complexity of one-way functions on two-tape machines](pass_complexity_two_tape.md) | Lower and upper bounds on the number of passes a two-tape machine needs to invert candidate one-way functions, with group-program (UT₅) constructions and a streaming lower bound via Beame–Jayram–Rudra. | Draft. Automated review only, not peer reviewed; several results are proof sketches (see its Status paragraph). |

Citations marked [verify] in the papers were not confirmed at source.
