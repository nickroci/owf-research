/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic.FinCases
import OwfProvability.FP

/-!
# The language `L_PV`, the theory `True₀ = Th_∀(L_PV)`, and provability

* `L_PV` has one `k`-ary function symbol for every `k`-ary function in `FP` (Cobham's class) and no
  relation symbols besides equality. This is the language of Cook's theory PV up to the naming of
  symbols (PV names each Cobham function by its derivation; here a symbol *is* the function).
* `std` is the standard model: the carrier is `Word`, each symbol denotes its function.
* `True₀` is the set of universal `L_PV` sentences true in `std`: the theory `Th_∀(L_PV)` that
  Bydžovský–Krajíček–Oliveira (LMCS 2020) call `True₀`. It contains Cook's PV₁ (all of whose axioms
  are true universal sentences).
* **Provability is semantic consequence**, Mathlib's `T ⊨ᵇ φ` (truth in every model of `T`). By
  Gödel's completeness theorem this coincides with derivability in any sound and complete
  first-order calculus. Completeness is cited, not formalized; nothing below uses a proof calculus.

Carrier: Cook's PV works over `ℕ` in binary. The dyadic bijection `ℕ ≃ {0,1}*` is polynomial-time in
both directions, so it carries FP functions to FP functions and the two standard models are
isomorphic as `L_PV`-structures; their universal theories correspond sentence by sentence. We work
over words because the objects of interest (inputs of one-way functions, circuits) are words.

Main results:
* `std_models_trueZero` (soundness: `std` is a model of `True₀`) and `trueZero_sound`.
* `aea` builds the `∀x ∃y ∀z, g(x,y,z) = 1` sentence of an FP function `g`.
* `trueZero_proves_aea_of_witness`: if some FP function `w` satisfies `∀x ∀z, g(x, w x, z) = 1`,
  then `True₀ ⊨ᵇ aea g` (the true universal sentence is an axiom of `True₀`). This is the
  one-round case of the KPT characterization, and the logical step of Theorem B.
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

/-- The `k`-ary function symbols of `L_PV`: the `k`-ary FP functions. -/
def PVFun (k : ℕ) : Type := {g : (Fin k → Word) → Word // FP k g}

/-- The language of polynomial-time functions. -/
def L_PV : Language.{0, 0} where
  Functions := PVFun
  Relations := fun _ => Empty

/-- The standard model: words, with each symbol interpreted as its function. -/
instance stdStructure : L_PV.Structure Word where
  funMap := fun {_} g xs => g.1 xs
  RelMap := fun {_} r => Empty.elim r

/-- `True₀ = Th_∀(L_PV)`: all universal sentences true in the standard model. -/
def trueZero : L_PV.Theory := {φ | φ.IsUniversal ∧ Word ⊨ φ}

@[inherit_doc] scoped notation "True₀" => trueZero

@[simp] theorem std_funMap {k : ℕ} (g : L_PV.Functions k) (xs : Fin k → Word) :
    Structure.funMap (M := Word) g xs = g.1 xs := rfl

instance std_models_trueZero : Word ⊨ True₀ := ⟨fun _ hφ => hφ.2⟩

/-- Soundness of `True₀` for the standard model. -/
theorem trueZero_sound {φ : L_PV.Sentence} (h : True₀ ⊨ᵇ φ) : Word ⊨ φ :=
  h.realize_sentence Word

/-- The word `1 = [true]`, the "true" value of characteristic functions. -/
def oneW : Word := [true]

/-- The constant symbol `1`. -/
def oneSym : L_PV.Functions 0 := ⟨fun _ => oneW, FP.const 0 oneW⟩

/-- A ternary FP function as an `L_PV` symbol. -/
def sym₃ (g : Word → Word → Word → Word) (hg : FP₃ g) : L_PV.Functions 3 :=
  ⟨fun v => g (v 0) (v 1) (v 2), hg⟩

/-- A unary FP function as an `L_PV` symbol. -/
def sym₁ (w : Word → Word) (hw : FP₁ w) : L_PV.Functions 1 := ⟨fun v => w (v 0), hw⟩

/-- The sentence `∀x ∃y ∀z, g(x, y, z) = 1`. Every `∀∃∀` sentence with an open matrix is
`True₀`-provably equivalent to one of this form (the characteristic function of an open `L_PV`
formula is an FP function). -/
def aea (g : Word → Word → Word → Word) (hg : FP₃ g) : L_PV.Sentence :=
  ∀' ∃' ∀' (Term.func (sym₃ g hg) ![&0, &1, &2] =' Term.func oneSym ![])

/-- The universal sentence `∀x ∀z, g(x, w x, z) = 1`. -/
def witnessAxiom (g : Word → Word → Word → Word) (hg : FP₃ g) (w : Word → Word) (hw : FP₁ w) :
    L_PV.Sentence :=
  ∀' ∀' (Term.func (sym₃ g hg) ![&0, Term.func (sym₁ w hw) ![&0], &1] =' Term.func oneSym ![])

theorem witnessAxiom_isUniversal (g : Word → Word → Word → Word) (hg : FP₃ g) (w : Word → Word)
    (hw : FP₁ w) : (witnessAxiom g hg w hw).IsUniversal :=
  ((BoundedFormula.IsAtomic.equal _ _).isUniversal.all).all

/-- Meaning of `aea` in the standard model. -/
theorem std_realize_aea (g : Word → Word → Word → Word) (hg : FP₃ g) :
    Word ⊨ aea g hg ↔ ∀ x, ∃ y, ∀ z, g x y z = oneW := by
  simp only [aea, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual]
  exact Iff.rfl

/-- Meaning of `witnessAxiom` in the standard model. -/
theorem std_realize_witnessAxiom (g : Word → Word → Word → Word) (hg : FP₃ g) (w : Word → Word)
    (hw : FP₁ w) : Word ⊨ witnessAxiom g hg w hw ↔ ∀ x z, g x (w x) z = oneW := by
  simp only [witnessAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual]
  exact Iff.rfl

/-- **One-round KPT characterization, (⇐) direction.** If an FP function `w` is a witness that
works against every counterexample, the `∀∃∀` sentence is provable in `True₀`: the universal
sentence `∀x ∀z, g(x, w x, z) = 1` is true, hence an axiom of `True₀`, and it implies the
`∀∃∀` sentence in every model. -/
theorem trueZero_proves_aea_of_witness (g : Word → Word → Word → Word) (hg : FP₃ g)
    (w : Word → Word) (hw : FP₁ w) (h : ∀ x z, g x (w x) z = oneW) : True₀ ⊨ᵇ aea g hg := by
  have hax : witnessAxiom g hg w hw ∈ True₀ :=
    ⟨witnessAxiom_isUniversal g hg w hw, (std_realize_witnessAxiom g hg w hw).2 h⟩
  rw [Theory.models_sentence_iff]
  intro M
  have hM : M ⊨ witnessAxiom g hg w hw := Theory.realize_sentence_of_mem True₀ hax
  simp only [witnessAxiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize_func] at hM
  simp only [aea, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Term.realize_func]
  intro x
  refine ⟨Structure.funMap (sym₁ w hw) ![x], fun z => ?_⟩
  refine Eq.trans ?_ ((hM x z).trans ?_)
  · congr 1
    funext i
    fin_cases i
    · rfl
    · exact congrArg (Structure.funMap (sym₁ w hw)) (funext fun j => by fin_cases j; rfl)
    · rfl
  · congr 1
    funext i
    exact Fin.elim0 i

end OwfProvability
