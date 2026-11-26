/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import OwfProvability.Circuit

/-!
# Uniform probability, adversaries, and one-way functions

All probabilities are finite counting ratios over uniform bit strings: no measure theory.

* `probW n P` is `Pr_{x ∈ {0,1}ⁿ}[P x]`.
* An `Adversary` is a probabilistic polynomial-time algorithm in the standard sense: a function
  `run (1ⁿ, y, r)` in FP (`FP₃`) that receives the input length in unary, the challenge `y`, and a
  uniformly random coin string `r` of length `n ^ coins`.
* `successProb f A n = Pr_{x ∈ {0,1}ⁿ, r}[f(A(1ⁿ, f(x), r)) = f(x)]`: any preimage counts.
* `IoStrongOWF f`: `f ∈ FP` and every adversary fails to invert with probability `≥ n^{-k}` at
  infinitely many lengths, for every `k`. This is the standard "infinitely-often (strong) one-way
  function" notion; `1/p(n)` for an arbitrary polynomial `p` is equivalent to `n^{-k}` because every
  polynomial is eventually bounded by some `n^k`.
* `IoOWFExists := ∃ f, IoStrongOWF f`.
-/

namespace OwfProvability

/-- `Pr_{x ∈ {0,1}ⁿ}[P x]`. -/
noncomputable def probW (n : ℕ) (P : Word → Prop) [DecidablePred P] : ℝ :=
  (((words n).filter P).card : ℝ) / 2 ^ n

/-- A probabilistic polynomial-time adversary: `run (1ⁿ) y r` with coins `r ∈ {0,1}^{n ^ coins}`. -/
structure Adversary where
  /-- The algorithm, on unary length, challenge and coins. -/
  run : Word → Word → Word → Word
  /-- Coin-length exponent: the coin string at length `n` has length `n ^ coins`. -/
  coins : ℕ
  /-- The algorithm runs in polynomial time. -/
  fp : FP₃ run

open Classical in
/-- Inversion probability of `A` against `f` at input length `n`. -/
noncomputable def successProb (f : Word → Word) (A : Adversary) (n : ℕ) : ℝ :=
  ((((words n) ×ˢ (words (n ^ A.coins))).filter
      (fun p => f (A.run (unary n) (f p.1) p.2) = f p.1)).card : ℝ) / 2 ^ (n + n ^ A.coins)

/-- `f` is an infinitely-often (strong) one-way function against uniform PPT adversaries. -/
def IoStrongOWF (f : Word → Word) : Prop :=
  FP₁ f ∧ ∀ (A : Adversary) (k : ℕ), ∃ᶠ n : ℕ in Filter.atTop, successProb f A n < 1 / (n : ℝ) ^ k

/-- An infinitely-often one-way function exists. -/
def IoOWFExists : Prop := ∃ f, IoStrongOWF f

/-- Average-case inversion density of a *deterministic* algorithm `D (1ⁿ) y`:
`Pr_{x ∈ {0,1}ⁿ}[f(D(1ⁿ, f x)) = f x]`. -/
noncomputable def detSuccess (f : Word → Word) (D : Word → Word → Word) (n : ℕ) : ℝ :=
  probW n (fun x => f (D (unary n) (f x)) = f x)

end OwfProvability
