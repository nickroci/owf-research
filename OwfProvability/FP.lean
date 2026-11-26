/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Word
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Polynomial-time functions: Cobham's function algebra on words

`FP k g` says that the `k`-ary word function `g` belongs to the least class that contains the
empty word, the two successors `x ↦ b :: x`, the projections and the smash function
`x # y = 0^{|x|·|y|}`, and is closed under composition and **limited recursion on notation**
(recursion on the first argument, one bit at a time, with the result length bounded by the
length of a function already in the class).

This is Cobham's characterization of the polynomial-time computable functions (Cobham 1965),
transcribed from binary numerals to words; the word form is standard (see e.g. Clote, *Computation
models and function algebras*, Handbook of Computability Theory, 1999). **Modelling choice:** we
*define* FP to be this class. Cobham's theorem (this class = functions computable in polynomial time
by Turing machines) is cited, not formalized. The class is also the function-symbol set of Cook's
theory PV, which is why it is the natural choice for the language `L_PV` (`OwfProvability.PV`).

The recursion clause takes the recursively defined function `f` as a parameter together with its
defining equations; the equations determine `f` uniquely (induction on the first argument), so this
is equivalent to the usual clause that constructs `f`.
-/

namespace OwfProvability

/-- Cobham's class of polynomial-time word functions, `k`-ary form. -/
inductive FP : (k : ℕ) → ((Fin k → Word) → Word) → Prop
  /-- The empty word (a 0-ary function). -/
  | nil : FP 0 (fun _ => [])
  /-- The successor `x ↦ b :: x`. -/
  | cons (b : Bool) : FP 1 (fun v => b :: v 0)
  /-- Projections. -/
  | proj {k : ℕ} (i : Fin k) : FP k (fun v => v i)
  /-- Smash: `0^{|x|·|y|}`; it supplies polynomial length bounds. -/
  | smash : FP 2 (fun v => List.replicate ((v 0).length * (v 1).length) false)
  /-- Composition. -/
  | comp {k m : ℕ} {g : (Fin m → Word) → Word} {hs : Fin m → (Fin k → Word) → Word} :
      FP m g → (∀ i, FP k (hs i)) → FP k (fun v => g (fun i => hs i v))
  /-- Limited recursion on notation. -/
  | lrn {k : ℕ} {g : (Fin k → Word) → Word} {h : Bool → (Fin (k + 2) → Word) → Word}
      {bnd : (Fin (k + 1) → Word) → Word} (f : (Fin (k + 1) → Word) → Word) :
      FP k g → FP (k + 2) (h false) → FP (k + 2) (h true) → FP (k + 1) bnd →
      (∀ v : Fin k → Word, f (Fin.cons [] v) = g v) →
      (∀ (b : Bool) (x : Word) (v : Fin k → Word),
        f (Fin.cons (b :: x) v) = h b (Fin.cons x (Fin.cons (f (Fin.cons x v)) v))) →
      (∀ v, (f v).length ≤ (bnd v).length) →
      FP (k + 1) f

/-- Unary polynomial-time functions. -/
def FP₁ (f : Word → Word) : Prop := FP 1 (fun v => f (v 0))

/-- Binary polynomial-time functions. -/
def FP₂ (f : Word → Word → Word) : Prop := FP 2 (fun v => f (v 0) (v 1))

/-- Ternary polynomial-time functions. -/
def FP₃ (f : Word → Word → Word → Word) : Prop := FP 3 (fun v => f (v 0) (v 1) (v 2))

namespace FP

/-- The empty word as a `k`-ary function. -/
theorem nil' (k : ℕ) : FP k (fun _ => []) :=
  FP.comp (g := fun _ => []) (hs := Fin.elim0) FP.nil (fun i => Fin.elim0 i)

/-- Constant words are polynomial-time, at every arity. -/
theorem const (k : ℕ) : ∀ w : Word, FP k (fun _ => w)
  | [] => nil' k
  | b :: w => FP.comp (g := fun v => b :: v 0) (hs := fun _ _ => w) (FP.cons b) (fun _ => const k w)

theorem id₁ : FP₁ id := FP.proj 0

/-- **Polynomial length bound.** Every FP function has output length polynomial in the total input
length. (For limited recursion on notation this is the bounding clause itself.) -/
theorem length_le {k : ℕ} {g : (Fin k → Word) → Word} (h : FP k g) :
    ∃ p : ℕ, ∀ v, (g v).length ≤ (∑ i, (v i).length + 2) ^ p := by
  induction h with
  | nil => exact ⟨0, fun v => by simp⟩
  | cons b =>
    refine ⟨1, fun v => ?_⟩
    have := Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
    simp only [List.length_cons, pow_one]
    omega
  | proj i =>
    refine ⟨1, fun v => ?_⟩
    have := Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    simp only [pow_one]
    omega
  | smash =>
    refine ⟨2, fun v => ?_⟩
    have h0 := Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
    have h1 := Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 1)
    simp only [List.length_replicate]
    nlinarith
  | @comp k m g hs _ _ ihg ihs =>
    obtain ⟨pg, hpg⟩ := ihg
    choose ps hps using ihs
    set P := ∑ i, ps i
    refine ⟨(P + m + 1) * pg, fun v => ?_⟩
    set S := ∑ i, (v i).length
    have hS2 : 2 ≤ S + 2 := by omega
    have hX : 1 ≤ (S + 2) ^ P := Nat.one_le_pow _ _ (by omega)
    have hpow : ∀ i, (hs i v).length ≤ (S + 2) ^ P := fun i =>
      le_trans (hps i v) (Nat.pow_le_pow_right (by omega)
        (Finset.single_le_sum (f := ps) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    have hm2 : m + 2 ≤ (S + 2) ^ (m + 1) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ (m + 1) ≤ (S + 2) ^ (m + 1) := Nat.pow_le_pow_left hS2 _
      rw [pow_succ] at h2
      omega
    have hsum : ∑ i, (hs i v).length + 2 ≤ (S + 2) ^ (P + m + 1) := by
      calc ∑ i, (hs i v).length + 2 ≤ ∑ _i : Fin m, (S + 2) ^ P + 2 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hpow i) 2
        _ = m * (S + 2) ^ P + 2 := by simp
        _ ≤ (m + 2) * (S + 2) ^ P := by nlinarith
        _ ≤ (S + 2) ^ (m + 1) * (S + 2) ^ P := Nat.mul_le_mul_right _ hm2
        _ = (S + 2) ^ (P + m + 1) := by ring
    calc (g fun i => hs i v).length ≤ (∑ i, (hs i v).length + 2) ^ pg := hpg _
      _ ≤ ((S + 2) ^ (P + m + 1)) ^ pg := Nat.pow_le_pow_left hsum pg
      _ = (S + 2) ^ ((P + m + 1) * pg) := by rw [← pow_mul]
  | lrn f _ _ _ _ _ _ hb _ _ _ ihb =>
    obtain ⟨p, hp⟩ := ihb
    exact ⟨p, fun v => le_trans (hb v) (hp v)⟩

/-- `x ↦ 1^{|x|}` is polynomial-time (limited recursion on notation, bounded by `x` itself). -/
theorem unaryLength : FP 1 (fun v => List.replicate (v 0).length true) := by
  refine FP.lrn (k := 0) (g := fun _ => []) (h := fun _ v => true :: v 1) (bnd := fun v => v 0)
    (fun v => List.replicate (v 0).length true) (nil' 0)
    (FP.comp (g := fun w => true :: w 0) (hs := fun _ v => v 1) (FP.cons true) (fun _ => FP.proj 1))
    (FP.comp (g := fun w => true :: w 0) (hs := fun _ v => v 1) (FP.cons true) (fun _ => FP.proj 1))
    (FP.proj 0) (fun v => by simp) (fun b x v => by simp [List.replicate_succ]) (fun v => by simp)

/-- Precomposing the first argument of a binary FP function with `1^{|·|}`. -/
theorem comp_unaryLength {D : Word → Word → Word} (hD : FP₂ D) :
    FP₂ (fun u y => D (List.replicate u.length true) y) :=
  FP.comp (g := fun v => D (v 0) (v 1))
    (hs := fun i v => if (i : ℕ) = 0 then List.replicate (v 0).length true else v 1) hD
    (fun i => by
      fin_cases i
      · exact FP.comp (g := fun v => List.replicate (v 0).length true) (hs := fun _ v => v 0)
          unaryLength (fun _ => FP.proj 0)
      · exact FP.proj 1)

theorem length_le₁ {f : Word → Word} (h : FP₁ f) :
    ∃ p : ℕ, ∀ x, (f x).length ≤ (x.length + 2) ^ p := by
  obtain ⟨p, hp⟩ := length_le h
  exact ⟨p, fun x => by simpa using hp (fun _ => x)⟩

end FP

end OwfProvability
