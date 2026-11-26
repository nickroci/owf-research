# Prior art

Search date: 2026-11-25. The search was not exhaustive. "Not found", in either column, means not
found in the sources listed below; it does not certify novelty.

## Verdicts

| statement | published? | machine-checked? | label |
|---|---|---|---|
| Theorem A: io-OWF ⇒ `True₀` proves no `InvAvg(f)` | not found | not found | **NEW RESULT (known technique)** |
| Theorem B: under PRGs (EHard), not io-OWF ⇒ `True₀` proves some `InvAvg(f)` | not found | not found | **NEW RESULT (known technique)** |
| Main: under EHard, `True₀ ⊬ InvAvg(f)` ⟺ `f` io strongly one-way; OWF form via a universal `f` | not found | not found | **NEW RESULT (known technique)** |
| `True₀ ⊬` an upper-bound sentence ⇒ `P ≠ NP` | known observation (Oliveira 2025, §5.1.2) | not found | KNOWN RESULT |
| `True₀ ⊢ ∀∃∀φ` ⟺ a true KPT disjunction of PV terms exists | folklore (student–teacher reading of KPT) | (⇐), any number of rounds: **this repo** | KNOWN RESULT |

**Caveat for referees.** By KPT, "`True₀ ⊢ InvAvg(f)`" says that a constant-round polynomial-time
student can learn certified inverters. Read that way, the characterization is close to "one-way ⟺ no
constant-round student–teacher learner of inverters, which under EHard collapses to the standard
definition". A referee may call it a corollary of known techniques. The label says exactly that.

## Techniques and closest work

- **Krajíček–Pudlák–Takeuti 1991** (APAL 52). KPT witnessing for universal theories, used here as a
  named hypothesis. Restated for `T_PV = True₀` in Ježil 2026 (Thm 2.4) and Ilango–Li–Williams 2023
  (Thm 18). Full text not re-read.
- **Krajíček–Oliveira 2017** (LMCS 13(1:4); arXiv 1605.00263).
  - Unconditional `PV ⊬ P ⊆ SIZE(nᵏ)`, via KPT.
  - It notes the result survives adding true universal sentences.
  - No OWFs and no average case.
- **Bydžovský–Krajíček–Oliveira 2020** (LMCS 16(2:12); arXiv 1905.12935).
  - io versions, with the remark that "everything will also work for … True₀".
  - Footnote 12 is a direct precedent for the axiom step of Theorem B: the correctness of AKS
    is in `True₁`, so the theory proves that primality has circuits of size `nᶜ`.
  - No OWF theorem.
- **Carmosino–Kabanets–Kolokolova–Oliveira 2021** (FOCS 2021; ECCC TR21-095).
  - Learn-uniform witnessing theorems for VAPC₁ and V¹ + dWPHP.
  - §5 ("dream breakers"): almost-everywhere refuters would turn `VPV₁ ⊢ NP ⊆ io-P/poly` into
    `NP ⊆ io-P`. This is the template of Theorem A.
  - Remark 3.23: random examples replace equivalence queries.
  - No OWFs and no inverter sentences.
- **Oliveira 2025**, "Meta-Mathematics of Computational Complexity Theory" (SIGACT News Complexity
  Column 124; arXiv 2504.04416). §5.1.2: witnessing arguments extend to all true universal
  statements, so an unprovability proof that uses only witnessing would prove `P ≠ NP`.
- **Ježil 2026** (LMCS 22(2); arXiv 2505.14516). Average-case hardness of factoring ⇒
  `T_PV ⊬ PrimeFactor`, via KPT with a teacher simulated from samples. This is the closest technique
  precedent for Theorem A. Its sentence is different (prime factors, not inverters).
- **Ilango–Li–Williams 2023** (STOC; ECCC TR23-038). iO + coNP ⊄ io-AM ⇒ `T_PV ⊬ dWPHP(PV)`, via KPT
  for `T_PV`. Same "cryptography ⇒ `True₀`-unprovability" template, different sentence.
- **Krajíček** (JML 2011; LMCS 2020; LMCS 22(2:14) 2026; *Proof complexity generators*, LMS LN 497,
  2025). One-way permutations ⇒ independence of proof-complexity-generator sentences from `T_PV`, via
  student–teacher games. A different sentence. **The 2025 book and Krajíček's *Proof Complexity*
  (2019) were not read and are the most likely places for a folklore statement of Theorem A. This is
  a limitation of the search.**
- **Pich–Santhanam** (ECCC TR23-199; arXiv 2312.08163; ICALP 2022; STOC 2021). Lemma 2 of TR23-199
  builds an NW-derandomized refuter from an OWF and a hard function in E, in S¹₂ + dWPHP. It goes in
  the refuter direction, not Theorem B's.
- **Li–Oliveira 2023** (STOC; arXiv 2305.15235); **Chen–Li–Oliveira 2024** (ECCC TR24-060);
  **Ježil–Tsintsilidas** (arXiv 2602.19934, preprint); **Krajíček–Pudlák 1998** (Inf. Comput. 140;
  secondhand only); **Cook–Krajíček 2007** (JSL; abstract only). Related unprovability results under
  cryptographic or circuit assumptions. None states Theorem A, Theorem B or the characterization.
- **Impagliazzo–Wigderson 1997** (STOC). EHard ⇒ PRGs; used as a named hypothesis.
- **Jeřábek** (JSL 2007; APAL 2004). Approximate counting in bounded arithmetic. The injection
  certificate in `InvAvg` follows his circuit-witnessed counting, and is credited to him.

## Existing formalizations

| project | covers | relation to this repo |
|---|---|---|
| Mathlib (`ModelTheory`) | first-order syntax, semantics, compactness, `IsUniversal` | used here. No derivation calculus, no Herbrand/KPT. Polytime composition for TMs is only a `proof_wanted` |
| FormalizedFormalLogic/Foundation (Lean) | LK, completeness, cut elimination; Q, IΔ₀, IΣ₀ + Ω₁, IΣ₁, PA | no PV, S¹₂, Cobham, Herbrand or KPT |
| ruplet/formalization-of-bounded-arithmetic (Lean) | IOPEN, IΔ₀, V⁰, VTC⁰ | no PV or KPT; early stage |
| leanprover/cslib (Lean) | single-tape polytime with composition | no logic |
| cslib-community/cslib-frontier (Lean) | uniform-PPT OWFs, Yao amplification, Goldreich–Levin, NW PRGs, BPP = P from average-case-hard E, Kolmogorov `K^t` and Levin `Kt` (`levinKt`) | the most relevant complexity library; no bounded arithmetic, KPT or provability, and no Levin universal OWF (its own exercise inventory lists it as "Not located"; checked 2026-11-26, and the library changes often). Cited; not a dependency in v1 (toolchain `v4.36.0-rc2` on 2026-11-26, vs this repo's v4.33) |
| complexitylib-v1; geb-mathlib (Lean) | Cobham's class | alternative Cobham definitions |
| atlas-lean (Lean) | crypto framework; Herbrand and NW only as unproved "wanted" statements | — |
| VCV-io, CatCrypt (Lean); CryptHOL (Isabelle); FCF, SSProve, CertiCrypt (Coq); EasyCrypt | game-based cryptography | not about provability or complexity classes |
| Isabelle AFP `Cook_Levin`, `Resolution_FOL` | Cook–Levin; Herbrand's theorem | no bounded arithmetic |
| Coq: Heraud–Nowak (ITP 2011); Gäher–Kunze (ITP 2021) | Cobham ⇔ Bellantoni–Cook; Cook–Levin in L | no logic of PV |
| HOL4 (Catt–Norrish); Milovanov's Lean `kolmogorov_complexity` | Kolmogorov complexity | unrelated |

No machine-checked formalization was found of bounded arithmetic PV / S¹₂, KPT witnessing, IW97
worst-to-average-case hardness, Levin's universal OWF, or any link between provability and
one-way functions, in Lean, Coq, Isabelle, HOL4 or Agda.

## Search record

- 23 web searches and 3 page fetches.
- 13 papers downloaded and read in their relevant sections:
  - read in full: CKKO21 §5 and Remark 3.23; Oliveira 2025 §5.1; Ježil 2026 §§1–3; TR23-199
    Lemma 2; Krajíček LMCS 2026 introduction; BKO20 §§1–2;
  - abstracts or keyword search only: KO17, LO23, CLO24, ILW23, Pich–Santhanam 2021/2022,
    Ježil–Tsintsilidas.
- About 35 GitHub repository and code searches, covering bounded arithmetic, Cobham, polytime,
  one-way functions, KPT, Herbrand, Kolmogorov, Cook–Levin, PRG, Goldreich–Levin and
  Nisan–Wigderson.
- Not read: KPT91 and KP98 in full; Cook–Krajíček 2007 in full; Krajíček 2011 and 2020; Krajíček's
  2019 and 2025 books; Jeřábek's papers.
