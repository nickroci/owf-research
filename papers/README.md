# Research notes

Paper proofs on barriers to deriving circuit lower bounds from one-way functions. They are
separate from the Lean development in this repository: **nothing here is machine-checked, and
nothing here has been peer reviewed.** Each paper has been checked by automated review only, and
each states its own review status and scope limits. A read by an outside expert is needed before
any result is claimed. The results are barriers; they are not a route to one-way functions, to
circuit lower bounds or to P ≠ NP.

| paper | summary | status |
|---|---|---|
| [One-way functions and NEXP ⊆ P/poly in algebrizing worlds](owf_nexp_algebrization.md) | Oracle constructions at which a uniformly secure one-way function exists and NEXP ⊆ P/poly, in the Impagliazzo–Kabanets–Kolokolova, Aaronson–Wigderson, affine and plain relativization frames; so, for stated ranges of security, "a uniform one-way function exists ⇒ NEXP ⊄ P/poly" is not provable from arithmetic checkability, has no relativizing or affinely relativizing proof, and fails at an Aaronson–Wigderson pair. | Main paper. Draft; automated review only, not peer reviewed. Several theorems are conditional on lemmas of the paper, and one claim is contested between reviews; see its Section 11. |
| [An oracle consistent with arithmetic checkability relative to which one-way functions exist](ikk_owf_oracle.md) | An unconditional ACT∗-consistent oracle with a one-way function, and one where it coexists with NP ⊆ P/poly. | Earlier draft, consolidated into the main paper (Theorems I₀ and I there). Automated review only, not peer reviewed. |
| [An oracle consistent with arithmetic checkability relative to which NEXP has polynomial-size circuits](ikk_nexp_oracle.md) | An ACT∗-consistent oracle with NEXP ⊆ P/poly for oracle queries of unrestricted length. | Earlier draft, consolidated into the main paper (Theorem N there). Automated review only, not peer reviewed. |

Citations marked [verify] in the papers were not confirmed at source.
