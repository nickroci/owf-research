/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Sentence

/-!
# Named hypotheses: KPT witnessing and pseudorandom generators

Two published results enter as explicit hypotheses. Theorems in this repository take them as
arguments, so `#print axioms` stays clean and every dependence on them is visible in the theorem's
signature.

## `KPTWitnessing` (Krajíček–Pudlák–Takeuti 1991)
If the universal theory `True₀` proves `∀x ∃y ∀z, g(x,y,z) = 1`, then there are finitely many
polynomial-time functions `t₁, …, t_r`, the `i`-th depending on `x` and the earlier
counterexamples `z₁, …, z_{i-1}`, such that the disjunction
`g(x, t₁(x), z₁) = 1 ∨ g(x, t₂(x, z₁), z₂) = 1 ∨ … ∨ g(x, t_r(x, z₁, …, z_{r-1}), z_r) = 1`
holds for all `x, z₁, …, z_r`. KPT give a `True₀`-provable disjunction of `L_PV` terms; by
soundness it is true, and terms denote FP functions. So the statement below is implied by KPT
(it is a weakening, not a strengthening). KPT is a theorem of first-order logic (Herbrand's theorem
plus a counterexample-elimination argument); proving it from Mathlib's compactness theorem is a
planned later stage.

The converse direction (a true KPT disjunction gives `True₀`-provability) needs no hypothesis:
`trueZero_proves_aea_of_witness` is the one-round case and `trueZero_proves_aea_of_kpt`
(`OwfProvability.KPTConverse`) the general one.

## `PRGHypothesis` (consequence of Impagliazzo–Wigderson 1997)
For every `k` there is a polynomial-time generator `G(1ⁿ, s)` with seed length `O(log n)` whose
output on `n` bits fools every circuit of size `nᵏ` with error `n^{-k}`, at every large `n`.
Impagliazzo–Wigderson (STOC 1997) derive this from `E ⊄ io-SIZE[2^{εn}]` ("EHard"). The derivation
is cited, not formalized; theorems here assume the PRG statement directly, which is implied by
EHard.
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

/-- A true KPT disjunction with `r` rounds for `g`. Round `i < r` proposes `tᵢ(x, ⟨z₀, …, z_{i-1}⟩)`
(previous counterexamples packed by `encList`). -/
def KPTDisjunction (g : Word → Word → Word → Word) (r : ℕ) (t : ℕ → Word → Word → Word) : Prop :=
  (∀ i < r, FP₂ (t i)) ∧
    ∀ (x : Word) (zs : ℕ → Word),
      ∃ i < r, g x (t i x (encList ((List.range i).map zs))) (zs i) = oneW

/-- **KPT witnessing for `True₀`** (Krajíček–Pudlák–Takeuti 1991), for sentences with an atomic
matrix. A named hypothesis; see the module docstring. -/
def KPTWitnessing : Prop :=
  ∀ (g : Word → Word → Word → Word) (hg : FP₃ g), True₀ ⊨ᵇ aea g hg → ∃ r t, KPTDisjunction g r t

/-- Seed length `a · (⌊log₂ n⌋ + 1)`. -/
def seedLen (a n : ℕ) : ℕ := a * (Nat.log 2 n + 1)

/-- Acceptance probability of a circuit on uniform `n`-bit inputs. -/
noncomputable def acceptProb (C : Circuit) (n : ℕ) : ℝ := probW n (fun r => C.eval r = oneW)

/-- Acceptance probability of a circuit on `G(s)`, `s` uniform in `{0,1}^ℓ`. -/
noncomputable def genAcceptProb (C : Circuit) (G : Word → Word) (ℓ : ℕ) : ℝ :=
  probW ℓ (fun s => C.eval (G s) = oneW)

/-- `G` maps `ℓ`-bit seeds to `n`-bit strings and fools every circuit of size `≤ nᵏ` with error
`n^{-k}`. -/
def FoolsAt (G : Word → Word) (ℓ n k : ℕ) : Prop :=
  (∀ s ∈ words ℓ, (G s).length = n) ∧
    ∀ C : Circuit, C.size ≤ n ^ k → |genAcceptProb C G ℓ - acceptProb C n| ≤ 1 / (n : ℝ) ^ k

/-- **PRG hypothesis** (implied by EHard via Impagliazzo–Wigderson 1997). A named hypothesis. -/
def PRGHypothesis : Prop :=
  ∀ k : ℕ, ∃ (G : Word → Word → Word) (a : ℕ),
    FP₂ G ∧ ∀ᶠ n : ℕ in Filter.atTop, FoolsAt (G (unary n)) (seedLen a n) n k

end OwfProvability
