/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.Data.List.FinRange
import OwfProvability.Hypotheses
import OwfProvability.FPLib

/-!
# The KPT characterization, converse direction

If `t₀, …, t_{r-1}` form a true KPT disjunction for `g`, then `True₀ ⊢ ∀x ∃y ∀z, g(x,y,z) = 1`.

The disjunction, written as the universal sentence
`∀x ∀z₀ … ∀z_{r-1}, ⋁_{i<r} g(x, Tᵢ(x, z₀, …, z_{i-1}), zᵢ) = 1`, is true, hence an axiom of
`True₀`. In any model of `True₀`, a failure of the `∀∃∀` sentence at `x` gives a counterexample
function `F`. Playing `zᵢ := F(Tᵢ(x, z₀, …, z_{i-1}))` for `i < r` falsifies every disjunct.
This is the folklore student–teacher reading of KPT (one direction of the characterization).
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

/-- The round-`i` term `Tᵢ(x, z₀, …, z_{i-1}) = tᵢ(x, ⟨z₀, …, z_{i-1}⟩)`, as an `(i+1)`-ary
function. -/
def kptTerm (t : ℕ → Word → Word → Word) (i : ℕ) (v : Fin (i + 1) → Word) : Word :=
  t i (v 0) (encList (List.ofFn fun j : Fin i => v j.succ))

/-- (Was S1.11; proved from the closure library.) Each round term is polynomial-time. -/
theorem fp_kptTerm {t : ℕ → Word → Word → Word} {i : ℕ} (h : FP₂ (t i)) :
    FP (i + 1) (kptTerm t i) :=
  FP.comp₂ h (FP.proj 0) (FP.encList_ofFn i (fun j v => v j.succ) (fun j => FP.proj j.succ))

/-- The round-`i` term as an `L_PV` symbol. -/
def kptSym (t : ℕ → Word → Word → Word) {r : ℕ} (ht : ∀ i < r, FP₂ (t i)) (i : ℕ) (hi : i < r) :
    L_PV.Functions (i + 1) :=
  ⟨kptTerm t i, fp_kptTerm (ht i hi)⟩

/-- The `i`-th disjunct, a formula in the bound variables `x = &0`, `z_j = &(j+1)`. -/
def kptDisjunct (g : Word → Word → Word → Word) (hg : FP₃ g) (t : ℕ → Word → Word → Word)
    {r : ℕ} (ht : ∀ i < r, FP₂ (t i)) (i : Fin r) : L_PV.BoundedFormula Empty (r + 1) :=
  Term.func (sym₃ g hg) ![&0,
    Term.func (kptSym t ht i i.2) (fun j : Fin (i + 1) => &⟨j, by omega⟩),
    &⟨i + 1, by omega⟩] =' Term.func oneSym ![]

/-- The KPT disjunction as a universal sentence. -/
def kptSentence (g : Word → Word → Word → Word) (hg : FP₃ g) (t : ℕ → Word → Word → Word)
    {r : ℕ} (ht : ∀ i < r, FP₂ (t i)) : L_PV.Sentence :=
  (((List.finRange r).map (kptDisjunct g hg t ht)).foldr (· ⊔ ·) ⊥).alls

theorem isQF_foldr_sup {n : ℕ} : ∀ (l : List (L_PV.BoundedFormula Empty n)),
    (∀ φ ∈ l, φ.IsQF) → (l.foldr (· ⊔ ·) ⊥).IsQF
  | [], _ => BoundedFormula.isQF_bot
  | φ :: l, h => (h φ (List.mem_cons_self ..)).not.imp
      (isQF_foldr_sup l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem isUniversal_alls : ∀ {n : ℕ} {φ : L_PV.BoundedFormula Empty n}, φ.IsUniversal →
    (φ.alls).IsUniversal
  | 0, _, h => h
  | _ + 1, φ, h => isUniversal_alls (φ := φ.all) h.all

theorem kptSentence_isUniversal (g : Word → Word → Word → Word) (hg : FP₃ g)
    (t : ℕ → Word → Word → Word) {r : ℕ} (ht : ∀ i < r, FP₂ (t i)) :
    (kptSentence g hg t ht).IsUniversal := by
  apply isUniversal_alls
  apply BoundedFormula.IsQF.isUniversal
  apply isQF_foldr_sup
  intro φ hφ
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact (BoundedFormula.IsAtomic.equal _ _).isQF

/-- Meaning of the disjunct in any structure. -/
theorem realize_kptDisjunct {M : Type*} [L_PV.Structure M] (g : Word → Word → Word → Word)
    (hg : FP₃ g) (t : ℕ → Word → Word → Word) {r : ℕ} (ht : ∀ i < r, FP₂ (t i)) (i : Fin r)
    (xs : Fin (r + 1) → M) :
    (kptDisjunct g hg t ht i).Realize default xs ↔
      Structure.funMap (sym₃ g hg) ![xs 0,
        Structure.funMap (kptSym t ht i i.2) (fun j : Fin (i + 1) => xs ⟨j, by omega⟩),
          xs ⟨i + 1, by omega⟩] =
        Structure.funMap oneSym ![] := by
  simp only [kptDisjunct, BoundedFormula.realize_bdEqual, Term.realize_func]
  refine Iff.of_eq (congrArg₂ _ (congrArg _ ?_) (congrArg _ (funext fun j => Fin.elim0 j)))
  funext j
  fin_cases j <;> rfl

/-- Meaning of `aea` in any structure. -/
theorem realize_aea_iff {M : Type*} [L_PV.Structure M] (g : Word → Word → Word → Word)
    (hg : FP₃ g) :
    M ⊨ aea g hg ↔ ∀ a : M, ∃ b : M, ∀ c : M,
      Structure.funMap (sym₃ g hg) ![a, b, c] = Structure.funMap oneSym ![] := by
  simp only [aea, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Term.realize_func]
  refine forall_congr' fun a => exists_congr fun b => forall_congr' fun c => Iff.of_eq ?_
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ (funext fun j => Fin.elim0 j))
  funext j
  fin_cases j <;> rfl

/-- The counterexample play: `z_k = F(T_k(x, z₀, …, z_{k-1}))`, as a growing list. -/
noncomputable def kptPlay {M : Type*} [L_PV.Structure M] (t : ℕ → Word → Word → Word) {r : ℕ}
    (ht : ∀ i < r, FP₂ (t i)) (x : M) (F : M → M) : ℕ → List M
  | 0 => []
  | k + 1 => kptPlay t ht x F k ++
      [if hk : k < r then
        F (Structure.funMap (kptSym t ht k hk)
          (Fin.cons x fun j : Fin k => (kptPlay t ht x F k).getD j x)) else x]

theorem length_kptPlay {M : Type*} [L_PV.Structure M] (t : ℕ → Word → Word → Word) {r : ℕ}
    (ht : ∀ i < r, FP₂ (t i)) (x : M) (F : M → M) : ∀ k, (kptPlay t ht x F k).length = k
  | 0 => rfl
  | k + 1 => by simp [kptPlay, length_kptPlay t ht x F k]

theorem take_kptPlay {M : Type*} [L_PV.Structure M] (t : ℕ → Word → Word → Word) {r : ℕ}
    (ht : ∀ i < r, FP₂ (t i)) (x : M) (F : M → M) (k : ℕ) : ∀ m, k ≤ m →
      (kptPlay t ht x F m).take k = kptPlay t ht x F k
  | 0, h => by rw [Nat.le_zero.1 h]; rfl
  | m + 1, h => by
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · rw [kptPlay, List.take_append_of_le_length (by rw [length_kptPlay]; omega),
        take_kptPlay t ht x F k m (by omega)]
    · rw [show k = m + 1 by omega, List.take_of_length_le (by rw [length_kptPlay])]

theorem getD_kptPlay {M : Type*} [L_PV.Structure M] (t : ℕ → Word → Word → Word) {r : ℕ}
    (ht : ∀ i < r, FP₂ (t i)) (x : M) (F : M → M) {j k m : ℕ} (hj : j < k) (hk : k ≤ m) :
    (kptPlay t ht x F m).getD j x = (kptPlay t ht x F k).getD j x := by
  rw [← take_kptPlay t ht x F k m hk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hj]

/-- **KPT characterization, (⇐) direction, any number of rounds.** -/
theorem trueZero_proves_aea_of_kpt (g : Word → Word → Word → Word) (hg : FP₃ g) {r : ℕ}
    {t : ℕ → Word → Word → Word} (h : KPTDisjunction g r t) : True₀ ⊨ᵇ aea g hg := by
  classical
  have hax : kptSentence g hg t h.1 ∈ True₀ := by
    refine ⟨kptSentence_isUniversal g hg t h.1, ?_⟩
    simp only [kptSentence, Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    rw [BoundedFormula.realize_foldr_sup]
    obtain ⟨i, hi, hgood⟩ :=
      h.2 (xs 0) (fun m => if hm : m < r then xs ⟨m + 1, by omega⟩ else [])
    refine ⟨kptDisjunct g hg t h.1 ⟨i, hi⟩, List.mem_map.2 ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩, ?_⟩
    rw [realize_kptDisjunct]
    change g (xs 0) (t i (xs 0) (encList (List.ofFn fun j : Fin i =>
      xs ⟨((Fin.succ j : Fin (i + 1)) : ℕ), by omega⟩))) (xs ⟨i + 1, by omega⟩) = oneW
    have e1 : (List.range i).map (fun m => if hm : m < r then xs ⟨m + 1, by omega⟩ else []) =
        List.ofFn fun j : Fin i => xs ⟨((Fin.succ j : Fin (i + 1)) : ℕ), by omega⟩ := by
      apply List.ext_getElem (by simp)
      intro m h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [List.getElem_ofFn, show m < r by omega]
    rw [e1, dif_pos hi] at hgood
    exact hgood
  rw [Theory.models_sentence_iff]
  intro M
  have hM : (M : Type) ⊨ kptSentence g hg t h.1 := Theory.realize_sentence_of_mem True₀ hax
  simp only [kptSentence, Sentence.Realize, BoundedFormula.realize_alls] at hM
  rw [realize_aea_iff]
  intro x
  by_contra hcon
  push Not at hcon
  choose F hF using hcon
  set zl := kptPlay t h.1 x F with hzl
  obtain ⟨φ, hφ, hreal⟩ := (BoundedFormula.realize_foldr_sup _ _ _).1
    (hM (Fin.cons x fun j : Fin r => (zl r).getD j x))
  obtain ⟨⟨i, hi⟩, -, rfl⟩ := List.mem_map.1 hφ
  rw [realize_kptDisjunct] at hreal
  have hT : (fun j : Fin (i + 1) =>
      (Fin.cons x fun j : Fin r => (zl r).getD j x : Fin (r + 1) → M) ⟨j, by omega⟩) =
      Fin.cons x fun j : Fin i => (zl i).getD j x := by
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · rfl
    · simp only [Fin.val_succ, Fin.cons_succ]
      rw [show (⟨j' + 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨j', by omega⟩ from rfl, Fin.cons_succ]
      exact getD_kptPlay t h.1 x F j'.2 (by omega)
  have hz : (Fin.cons x fun j : Fin r => (zl r).getD j x : Fin (r + 1) → M) ⟨i + 1, by omega⟩ =
      F (Structure.funMap (kptSym t h.1 i hi) (Fin.cons x fun j : Fin i => (zl i).getD j x)) := by
    rw [show (⟨i + 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨i, hi⟩ from rfl, Fin.cons_succ]
    simp only
    rw [getD_kptPlay t h.1 x F (Nat.lt_succ_self i) (by omega : i + 1 ≤ r), hzl, kptPlay,
      List.getD_append_right _ _ _ _ (by rw [length_kptPlay]), length_kptPlay, Nat.sub_self,
      List.getD_cons_zero, dif_pos hi]
  rw [hT, hz] at hreal
  exact hF _ hreal

end OwfProvability
