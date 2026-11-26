/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.FP
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation

/-!
# A closure library for Cobham's class

Generic tools (extensionality, composition at arities 1–3, recursion on notation with zero or one
parameter) and basic polynomial-time word functions: `tail`, concatenation, `drop`/`take` by a
unary count, emptiness and bit tests, Boolean connectives on characteristic words, word equality,
the self-delimiting code, and unary powers.

Then a binary-arithmetic and bounded-iteration layer: conditionals and a predicate algebra
(`ite`, `Pred`), bitwise xor, bounded loops whose iteration count is given **in unary**
(`loop`, `findN`, `countN`), fixed-width and minimal binary numerals of unary counts
(`fixBinU`, `natBinU`), comparisons (`leU` between unary values, `ltBin` between binary values,
and `binU`, which converts a binary value to unary *capped* by a unary bound), truncated powers of
two, `⌊log₂⌋`, unary division, left folds over the bits of a word (`foldB`), and a parser for the
self-delimiting code with folds over its items (`field₁`, `foldItems`). A binary value read from an
input is never iterated over: it is only compared, or capped before conversion.

Truth values are words: `[true]` (written `oneW` elsewhere) for true and `[]` for false;
`chi P = if P then [true] else []`.
-/

namespace OwfProvability

theorem length_xorW' (x y : Word) : (xorW x y).length = min x.length y.length :=
  List.length_zipWith

namespace FP

theorem congr {k : ℕ} {g g' : (Fin k → Word) → Word} (h : FP k g) (e : ∀ v, g v = g' v) :
    FP k g' :=
  (funext e : g = g') ▸ h

theorem comp₁ {k : ℕ} {f : Word → Word} (hf : FP₁ f) {a : (Fin k → Word) → Word} (ha : FP k a) :
    FP k (fun v => f (a v)) :=
  FP.comp (g := fun w => f (w 0)) (hs := fun _ => a) hf (fun _ => ha)

theorem comp₂ {k : ℕ} {f : Word → Word → Word} (hf : FP₂ f) {a b : (Fin k → Word) → Word}
    (ha : FP k a) (hb : FP k b) : FP k (fun v => f (a v) (b v)) :=
  FP.comp (g := fun w => f (w 0) (w 1)) (hs := fun i => if (i : ℕ) = 0 then a else b) hf
    (fun i => by fin_cases i <;> simpa)

theorem comp₃ {k : ℕ} {f : Word → Word → Word → Word} (hf : FP₃ f)
    {a b c : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) (hc : FP k c) :
    FP k (fun v => f (a v) (b v) (c v)) :=
  FP.comp (g := fun w => f (w 0) (w 1) (w 2))
    (hs := fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c) hf
    (fun i => by fin_cases i <;> simpa)

/-- Composition with a vector-form function of two arguments. -/
theorem compV₂ {k : ℕ} {F : (Fin 2 → Word) → Word} (hF : FP 2 F) {a b : (Fin k → Word) → Word}
    (ha : FP k a) (hb : FP k b) : FP k (fun v => F ![a v, b v]) :=
  FP.comp (hs := fun i v => ![a v, b v] i) hF (fun i => by fin_cases i <;> simpa)

/-- Composition with a vector-form function of three arguments. -/
theorem compV₃ {k : ℕ} {F : (Fin 3 → Word) → Word} (hF : FP 3 F) {a b c : (Fin k → Word) → Word}
    (ha : FP k a) (hb : FP k b) (hc : FP k c) : FP k (fun v => F ![a v, b v, c v]) :=
  FP.comp (hs := fun i v => ![a v, b v, c v] i) hF (fun i => by fin_cases i <;> simpa)

/-- Composition with a vector-form function of four arguments. -/
theorem compV₄ {k : ℕ} {F : (Fin 4 → Word) → Word} (hF : FP 4 F)
    {a b c e : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) (hc : FP k c) (he : FP k e) :
    FP k (fun v => F ![a v, b v, c v, e v]) :=
  FP.comp (hs := fun i v => ![a v, b v, c v, e v] i) hF (fun i => by fin_cases i <;> simpa)

/-- Unary functions built from FP functions of one variable. -/
theorem of₁ {f : Word → Word} (h : FP 1 (fun v => f (v 0))) : FP₁ f := h

theorem fp₁_comp {f g : Word → Word} (hf : FP₁ f) (hg : FP₁ g) : FP₁ (fun x => f (g x)) :=
  comp₁ hf hg

theorem fp₂_comp {f : Word → Word → Word} {a b : Word → Word → Word} (hf : FP₂ f) (ha : FP₂ a)
    (hb : FP₂ b) : FP₂ (fun x y => f (a x y) (b x y)) :=
  comp₂ hf ha hb

theorem proj₂₀ : FP₂ (fun x _ => x) := FP.proj 0
theorem proj₂₁ : FP₂ (fun _ y => y) := FP.proj 1

theorem const₁ (w : Word) : FP₁ (fun _ => w) := FP.const 1 w
theorem const₂ (w : Word) : FP₂ (fun _ _ => w) := FP.const 2 w

/-- Recursion on notation, no parameter. -/
theorem rec₁ {F : Word → Word} {c : Word} {H : Bool → Word → Word → Word} {B : Word → Word}
    (hH : ∀ b, FP₂ (H b)) (hB : FP₁ B) (e0 : F [] = c) (e1 : ∀ b x, F (b :: x) = H b x (F x))
    (hbd : ∀ x, (F x).length ≤ (B x).length) : FP₁ F :=
  FP.lrn (k := 0) (g := fun _ => c) (h := fun b w => H b (w 0) (w 1)) (bnd := fun v => B (v 0))
    (fun v => F (v 0)) (FP.const 0 c) (hH false) (hH true) hB
    (fun v => by simpa using e0) (fun b x v => by simpa using e1 b x) (fun v => hbd _)

/-- Recursion on notation in the first argument, one parameter. The step `H b x y prev`. -/
theorem rec₂ {F : Word → Word → Word} {G : Word → Word} {H : Bool → Word → Word → Word → Word}
    {B : Word → Word → Word} (hG : FP₁ G) (hH : ∀ b, FP₃ (H b)) (hB : FP₂ B)
    (e0 : ∀ y, F [] y = G y) (e1 : ∀ b x y, F (b :: x) y = H b x y (F x y))
    (hbd : ∀ x y, (F x y).length ≤ (B x y).length) : FP₂ F :=
  FP.lrn (k := 1) (g := fun v => G (v 0)) (h := fun b w => H b (w 0) (w 2) (w 1))
    (bnd := fun v => B (v 0) (v 1)) (fun v => F (v 0) (v 1)) hG
    (comp₃ (hH false) (FP.proj 0) (FP.proj 2) (FP.proj 1))
    (comp₃ (hH true) (FP.proj 0) (FP.proj 2) (FP.proj 1)) hB
    (fun v => e0 (v 0)) (fun b x v => e1 b x (v 0)) (fun _ => hbd _ _)

/-! ## Basic word functions -/

theorem unary₁ : FP₁ (fun x : Word => unary x.length) := FP.unaryLength

theorem cons₁ (b : Bool) : FP₁ (fun x => b :: x) := FP.cons b

theorem smash₂ : FP₂ (fun x y => List.replicate (x.length * y.length) false) := FP.smash

theorem tail₁ : FP₁ List.tail :=
  rec₁ (c := []) (H := fun _ x _ => x) (B := id) (fun _ => proj₂₀) FP.id₁ rfl (fun _ _ => rfl)
    (fun x => by simp)

/-- A polynomial length bound for two arguments: `(|x|+1)(|y|+1)`. -/
theorem bound₂ : FP₂ (fun x y => List.replicate ((true :: x).length * (true :: y).length) false) :=
  comp₂ smash₂ (comp₁ (cons₁ true) proj₂₀) (comp₁ (cons₁ true) proj₂₁)

theorem append₂ : FP₂ (fun x y : Word => x ++ y) :=
  rec₂ (G := id) (H := fun b _ _ p => b :: p)
    (B := fun x y => List.replicate ((true :: x).length * (true :: y).length) false)
    FP.id₁ (fun b => comp₁ (cons₁ b) (FP.proj 2)) bound₂ (fun _ => rfl) (fun _ _ _ => rfl)
    (fun x y => by
      simp only [List.length_append, List.length_replicate, List.length_cons]; nlinarith)

/-- `drop` by a unary count: `(c, y) ↦ drop |c| y`. -/
theorem dropU : FP₂ (fun c y : Word => y.drop c.length) :=
  rec₂ (G := id) (H := fun _ _ _ p => p.tail) (B := fun _ y => y) FP.id₁
    (fun _ => comp₁ tail₁ (FP.proj 2)) proj₂₁ (fun _ => rfl)
    (fun b c y => by rw [List.length_cons, ← List.tail_drop])
    (fun c y => by simp)

/-- The head as a word: `[b]` or `[]`. -/
theorem hd₁ : FP₁ (fun x : Word => x.take 1) :=
  rec₁ (c := []) (H := fun b _ _ => [b]) (B := fun _ => [true]) (fun b => const₂ [b]) (const₁ _)
    rfl (fun _ _ => rfl) (fun x => by simp)

/-- `take` by a unary count: `(c, y) ↦ take |c| y`. -/
theorem takeU : FP₂ (fun c y : Word => y.take c.length) :=
  rec₂ (G := fun _ => []) (H := fun _ c y p => p ++ (y.drop c.length).take 1)
    (B := fun _ y => y) (const₁ _)
    (fun _ => comp₂ append₂ (FP.proj 2) (comp₁ hd₁ (comp₂ dropU (FP.proj 0) (FP.proj 1))))
    proj₂₁ (fun _ => by simp) (fun b c y => by
      simp only [List.length_cons]
      rw [List.take_add]) (fun c y => by simp)

/-! ## Truth values -/

/-- Characteristic word of a proposition. -/
def chi (P : Prop) [Decidable P] : Word := if P then [true] else []

theorem isNil₁ : FP₁ (fun x : Word => chi (x = [])) :=
  rec₁ (c := [true]) (H := fun _ _ _ => []) (B := fun _ => [true]) (fun _ => const₂ [])
    (const₁ _) (by simp [chi]) (fun _ _ => by simp [chi]) (fun x => by cases x <;> simp [chi])

/-- Conjunction on characteristic words (true = nonempty). -/
theorem and₂ : FP₂ (fun p q : Word => chi (p ≠ [] ∧ q ≠ [])) :=
  FP.congr (comp₁ isNil₁ (comp₂ append₂ (comp₁ isNil₁ (FP.proj 0)) (comp₁ isNil₁ (FP.proj 1))))
    (fun v => by
      by_cases h0 : v 0 = [] <;> by_cases h1 : v 1 = [] <;> simp [chi, h0, h1])

theorem not₁ : FP₁ (fun p : Word => chi (p = [])) := isNil₁

theorem chi_ne_nil {P : Prop} [Decidable P] : chi P ≠ [] ↔ P := by
  unfold chi; split_ifs with h <;> simp [h]

theorem chi_eq_nil {P : Prop} [Decidable P] : chi P = [] ↔ ¬ P := by
  unfold chi; split_ifs with h <;> simp [h]

/-- Disjunction on characteristic words. -/
theorem or₂ : FP₂ (fun p q : Word => chi (p ≠ [] ∨ q ≠ [])) :=
  FP.congr (comp₁ not₁ (comp₂ and₂ (comp₁ not₁ (FP.proj 0)) (comp₁ not₁ (FP.proj 1))))
    (fun v => by
      by_cases h0 : v 0 = [] <;> by_cases h1 : v 1 = [] <;> simp [chi, h0, h1])

/-- Biconditional on characteristic words. -/
theorem iff₂ : FP₂ (fun p q : Word => chi (p ≠ [] ↔ q ≠ [])) :=
  FP.congr (comp₂ or₂ (comp₂ and₂ (FP.proj 0) (FP.proj 1))
      (comp₂ and₂ (comp₁ not₁ (FP.proj 0)) (comp₁ not₁ (FP.proj 1))))
    (fun v => by
      by_cases h0 : v 0 = [] <;> by_cases h1 : v 1 = [] <;> simp [chi, h0, h1])

/-- First bit is `1`. -/
theorem isTrue₁ : FP₁ (fun x : Word => chi (x.take 1 = [true])) :=
  rec₁ (c := []) (H := fun b _ _ => if b then [true] else []) (B := fun _ => [true])
    (fun b => const₂ _) (const₁ _) (by simp [chi]) (fun b x => by cases b <;> simp [chi])
    (fun x => by cases x with | nil => simp [chi] | cons b x => cases b <;> simp [chi])

/-- Equality of words of length `≤ 1`. -/
theorem bitEq₂ : FP₂ (fun u v : Word => chi (u.take 1 = v.take 1)) :=
  FP.congr (comp₂ and₂ (comp₂ iff₂ (comp₁ isNil₁ (comp₁ hd₁ (FP.proj 0)))
      (comp₁ isNil₁ (comp₁ hd₁ (FP.proj 1))))
      (comp₂ iff₂ (comp₁ isTrue₁ (FP.proj 0)) (comp₁ isTrue₁ (FP.proj 1))))
    (fun v => by
      rcases h0 : v 0 with _ | ⟨a, x⟩ <;> rcases h1 : v 1 with _ | ⟨b, y⟩ <;>
        (try cases a) <;> (try cases b) <;> simp [chi])

/-- Recursion on notation in the first argument, two parameters. The step is given in the
vector order `(x, prev, y, z)`. -/
theorem rec₃ {F : Word → Word → Word → Word} {G : Word → Word → Word}
    {H : Bool → Word → Word → Word → Word → Word} {B : Word → Word → Word → Word}
    (hG : FP₂ G) (hH : ∀ b, FP 4 (fun w => H b (w 0) (w 2) (w 3) (w 1))) (hB : FP₃ B)
    (e0 : ∀ y z, F [] y z = G y z) (e1 : ∀ b x y z, F (b :: x) y z = H b x y z (F x y z))
    (hbd : ∀ x y z, (F x y z).length ≤ (B x y z).length) : FP₃ F :=
  FP.lrn (k := 2) (g := fun v => G (v 0) (v 1)) (h := fun b w => H b (w 0) (w 2) (w 3) (w 1))
    (bnd := fun v => B (v 0) (v 1) (v 2)) (fun v => F (v 0) (v 1) (v 2)) hG (hH false) (hH true)
    hB (fun v => e0 (v 0) (v 1)) (fun b x v => e1 b x (v 0) (v 1)) (fun _ => hbd _ _ _)

/-- Agreement of `x` and `y` at all positions below `|c|`. -/
theorem agree₃ : FP₃ (fun c x y : Word =>
    chi (∀ i < c.length, (x.drop i).take 1 = (y.drop i).take 1)) := by
  refine rec₃ (G := fun _ _ => [true])
    (H := fun _ c x y p => chi (p ≠ [] ∧ chi ((x.drop c.length).take 1 =
      (y.drop c.length).take 1) ≠ []))
    (B := fun _ _ _ => [true]) (const₂ _) (fun _ => ?_) (FP.const 3 _) (fun _ _ => by simp [chi])
    (fun b c x y => ?_) (fun c x y => by unfold chi; split_ifs <;> simp)
  · exact comp₂ and₂ (FP.proj 1) (comp₂ bitEq₂ (comp₂ dropU (FP.proj 0) (FP.proj 2))
      (comp₂ dropU (FP.proj 0) (FP.proj 3)))
  · simp only [List.length_cons, chi_ne_nil]
    unfold chi
    congr 1
    apply propext
    constructor
    · intro h; exact ⟨fun i hi => h i (by omega), h _ (by omega)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2

theorem eq_of_agree {x y : Word} (hl : x.length = y.length)
    (h : ∀ i < x.length, (x.drop i).take 1 = (y.drop i).take 1) : x = y := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2] at this
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at this
  exact this

/-- **Word equality** is polynomial-time. -/
theorem eqW₂ : FP₂ (fun x y : Word => chi (x = y)) := by
  refine FP.congr (comp₂ and₂ (comp₂ and₂ (comp₁ isNil₁ (comp₂ dropU (FP.proj 0) (FP.proj 1)))
      (comp₁ isNil₁ (comp₂ dropU (FP.proj 1) (FP.proj 0))))
      (comp₃ agree₃ (FP.proj 0) (FP.proj 0) (FP.proj 1))) (fun v => ?_)
  simp only [chi_ne_nil, List.drop_eq_nil_iff]
  unfold chi
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact eq_of_agree (by omega) h3
  · intro h; rw [h]; exact ⟨⟨le_rfl, le_rfl⟩, fun _ _ => rfl⟩

/-! ## Codes and powers -/

theorem encWord₁ : FP₁ encWord :=
  rec₁ (c := [false, false]) (H := fun b _ p => true :: b :: p)
    (B := fun x => List.replicate ((true :: true :: x).length * [true, true].length) false)
    (fun b => comp₁ (cons₁ true) (comp₁ (cons₁ b) proj₂₁))
    (comp₂ smash₂ (comp₁ (cons₁ true) (comp₁ (cons₁ true) FP.id₁)) (const₁ _))
    rfl (fun b x => by simp [encWord, bitPair]) (fun x => by
      induction x with
      | nil => simp [encWord]
      | cons b x ih => simp [encWord, bitPair] at ih ⊢; omega)

/-- `encList` of finitely many FP functions is FP. -/
theorem encList_ofFn {k : ℕ} : ∀ (i : ℕ) (a : Fin i → (Fin k → Word) → Word),
    (∀ j, FP k (a j)) → FP k (fun v => encList (List.ofFn fun j => a j v))
  | 0, _, _ => FP.congr (FP.const k []) (fun v => by simp [encList])
  | i + 1, a, ha => FP.congr (comp₂ append₂ (comp₁ encWord₁ (ha 0))
      (encList_ofFn i (fun j => a j.succ) (fun j => ha j.succ)))
      (fun v => by simp [List.ofFn_succ, encList])

/-- A word of length `|u|^c`. -/
def powW (c : ℕ) (u : Word) : Word :=
  match c with
  | 0 => [true]
  | c + 1 => List.replicate ((powW c u).length * u.length) false

theorem length_powW (c : ℕ) (u : Word) : (powW c u).length = u.length ^ c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [powW, ih, pow_succ]

theorem powW₁ : ∀ c : ℕ, FP₁ (powW c)
  | 0 => const₁ _
  | c + 1 => comp₂ smash₂ (powW₁ c) FP.id₁


/-! ## Conditionals -/

/-- `if p ≠ ε then a else b`. -/
theorem ite₃ : FP₃ (fun p a b : Word => if p ≠ [] then a else b) :=
  rec₃ (G := fun _ b => b) (H := fun _ _ a _ _ => a) (B := fun _ a b => a ++ b) proj₂₁
    (fun _ => FP.proj 2) (comp₂ append₂ (FP.proj 1) (FP.proj 2)) (fun _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun p a b => by cases p <;> simp)

/-- **Definition by cases** on a polynomial-time predicate. -/
theorem ite {k : ℕ} {P : (Fin k → Word) → Prop} [DecidablePred P] {a b : (Fin k → Word) → Word}
    (hp : FP k (fun v => chi (P v))) (ha : FP k a) (hb : FP k b) :
    FP k (fun v => if P v then a v else b v) :=
  FP.congr (comp₃ ite₃ hp ha hb) (fun v => by by_cases h : P v <;> simp [h, chi])

/-- A predicate is polynomial-time when its characteristic word is. -/
def Pred (k : ℕ) (P : (Fin k → Word) → Prop) [DecidablePred P] : Prop := FP k (fun v => chi (P v))

theorem Pred.and {k : ℕ} {P Q : (Fin k → Word) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Pred k P) (hQ : Pred k Q) : Pred k (fun v => P v ∧ Q v) :=
  FP.congr (comp₂ and₂ hP hQ) (fun v => by simp only [chi_ne_nil])

theorem Pred.or {k : ℕ} {P Q : (Fin k → Word) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Pred k P) (hQ : Pred k Q) : Pred k (fun v => P v ∨ Q v) :=
  FP.congr (comp₂ or₂ hP hQ) (fun v => by simp only [chi_ne_nil])

theorem Pred.not {k : ℕ} {P : (Fin k → Word) → Prop} [DecidablePred P] (hP : Pred k P) :
    Pred k (fun v => ¬ P v) :=
  FP.congr (comp₁ not₁ hP) (fun v => by simp only [chi_eq_nil])

theorem Pred.imp {k : ℕ} {P Q : (Fin k → Word) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Pred k P) (hQ : Pred k Q) : Pred k (fun v => P v → Q v) :=
  FP.congr (hP.not.or hQ) (fun v => by unfold chi; congr 1; exact propext imp_iff_not_or.symm)

theorem Pred.congr {k : ℕ} {P Q : (Fin k → Word) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Pred k P) (e : ∀ v, P v ↔ Q v) : Pred k Q :=
  FP.congr hP (fun v => by unfold chi; congr 1; exact propext (e v))

theorem Pred.eq {k : ℕ} {a b : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) :
    Pred k (fun v => a v = b v) := comp₂ eqW₂ ha hb

theorem Pred.ne_nil {k : ℕ} {a : (Fin k → Word) → Word} (ha : FP k a) :
    Pred k (fun v => a v ≠ []) :=
  (Pred.eq ha (FP.const k [])).not

theorem Pred.top {k : ℕ} : Pred k (fun _ => True) := FP.congr (FP.const k [true]) (by simp [chi])

theorem Pred.bot {k : ℕ} : Pred k (fun _ => False) := FP.congr (FP.const k []) (by simp [chi])

theorem Pred.comp₁ {k : ℕ} {P : Word → Prop} [DecidablePred P] (h : Pred 1 (fun v => P (v 0)))
    {a : (Fin k → Word) → Word} (ha : FP k a) : Pred k (fun v => P (a v)) :=
  FP.comp (g := fun v => chi (P (v 0))) (hs := fun _ => a) h (fun _ => ha)

/-- `if P then a else b` with a predicate. -/
theorem ite' {k : ℕ} {P : (Fin k → Word) → Prop} [DecidablePred P] {a b : (Fin k → Word) → Word}
    (hp : Pred k P) (ha : FP k a) (hb : FP k b) : FP k (fun v => if P v then a v else b v) :=
  ite hp ha hb

/-! ## Exclusive or -/

/-- xor of words of length `≤ 1`. -/
theorem xor1₂ : FP₂ (fun u v : Word => xorW (u.take 1) (v.take 1)) := by
  refine FP.congr (ite' ((Pred.ne_nil (comp₁ hd₁ (FP.proj 0))).and
      (Pred.ne_nil (comp₁ hd₁ (FP.proj 1))))
    (ite' (Pred.eq (comp₁ hd₁ (FP.proj 0)) (comp₁ hd₁ (FP.proj 1))) (FP.const 2 [false])
      (FP.const 2 [true])) (FP.const 2 [])) (fun v => ?_)
  rcases v 0 with _ | ⟨a, x⟩ <;> rcases v 1 with _ | ⟨b, y⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [xorW]

/-- **Bitwise xor** is polynomial-time. -/
theorem xorW₂ : FP₂ xorW := by
  have h : FP₃ (fun c x y : Word => (xorW x y).take c.length) := by
    refine rec₃ (G := fun _ _ => []) (H := fun _ c x y p => p ++
        xorW ((x.drop c.length).take 1) ((y.drop c.length).take 1))
      (B := fun _ x _ => x) (FP.const 2 _) (fun _ => ?_) (FP.proj 1) (fun _ _ => by simp)
      (fun b c x y => ?_) (fun c x y => by simp [length_xorW'])
    · exact comp₂ append₂ (FP.proj 1) (comp₂ xor1₂ (comp₂ dropU (FP.proj 0) (FP.proj 2))
        (comp₂ dropU (FP.proj 0) (FP.proj 3)))
    · simp only [List.length_cons, xorW]
      rw [List.take_add, List.drop_zipWith, List.take_zipWith, List.take_zipWith]
  exact FP.congr (comp₃ h (FP.proj 0) (FP.proj 0) (FP.proj 1)) (fun v => by
    simp [List.take_of_length_le, length_xorW'])


/-! ## Bounded loops

A loop runs a step a number of times given **in unary** (the length of the first argument), so
the number of iterations is at most the input length. Binary values are never iterated over. -/

/-- `n` rounds of `S` from `I v`; round `i` is `S i v`. -/
def loopN {k : ℕ} (S : ℕ → (Fin k → Word) → Word → Word) (I : (Fin k → Word) → Word) :
    ℕ → (Fin k → Word) → Word
  | 0, v => I v
  | n + 1, v => S n v (loopN S I n v)

/-- **Bounded loop.** The iteration count is the length of the first argument; the state length
must stay below an FP bound. -/
theorem loop {k : ℕ} {S : ℕ → (Fin k → Word) → Word → Word} {I : (Fin k → Word) → Word}
    {B : (Fin (k + 1) → Word) → Word} (hI : FP k I)
    (hS : FP (k + 2) (fun w => S (w 0).length (fun i => w i.succ.succ) (w 1))) (hB : FP (k + 1) B)
    (hbd : ∀ v, (loopN S I (v 0).length (fun i => v i.succ)).length ≤ (B v).length) :
    FP (k + 1) (fun v => loopN S I (v 0).length (fun i => v i.succ)) :=
  FP.lrn (g := I) (h := fun _ w => S (w 0).length (fun i => w i.succ.succ) (w 1)) (bnd := B) _
    hI hS hS hB (fun v => by simp [loopN]) (fun b x v => by simp [loopN]) hbd

/-- The word code of an optional index: `none ↦ ε`, `some i ↦ 1^{i+1}`. -/
def optU : Option ℕ → Word
  | none => []
  | some i => true :: unary i

theorem find?_range_succ (p : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).find? p = ((List.range n).find? p).or (if p n then some n else none) := by
  rw [List.range_succ, List.find?_append]
  congr 1
  simp only [List.find?_cons, List.find?_nil]
  split <;> simp_all

/-- **Bounded search** for the least `i < |c|` with `P i`. -/
theorem findN {k : ℕ} {P : ℕ → (Fin k → Word) → Prop} [∀ i v, Decidable (P i v)]
    (hP : FP (k + 1) (fun w => chi (P (w 0).length (fun i => w i.succ)))) :
    FP (k + 1) (fun w => optU ((List.range (w 0).length).find?
      (fun i => decide (P i (fun j => w j.succ))))) := by
  have key : ∀ n v, optU ((List.range n).find? (fun i => decide (P i v))) =
      loopN (fun i v p => if p ≠ [] then p else if P i v then true :: unary i else []) (fun _ => [])
        n v := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [find?_range_succ, loopN, ← ih]
      cases h : (List.range n).find? (fun i => decide (P i v)) <;> by_cases hp : P n v <;>
        simp [optU, hp]
  refine FP.congr (loop (B := fun w => true :: w 0) (FP.const k []) ?_ (comp₁ (cons₁ true)
    (FP.proj 0)) (fun v => ?_)) (fun w => (key _ _).symm)
  · refine ite' (Pred.ne_nil (FP.proj 1)) (FP.proj 1) (ite' ?_ (comp₁ (cons₁ true)
      (comp₁ unary₁ (FP.proj 0))) (FP.const _ []))
    exact FP.comp (g := fun w => chi (P (w 0).length (fun i => w i.succ)))
      (hs := fun i w => if (i : ℕ) = 0 then w 0 else w i.succ) hP
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using FP.proj 0
        · simpa using FP.proj j.succ.succ) |>.congr (fun w => by
          congr 2)
  · rw [← key]
    have : ∀ n, ((List.range n).find? (fun i => decide (P i fun j => v j.succ))).elim True
        (fun i => i < n) := by
      intro n
      cases h : (List.range n).find? (fun i => decide (P i fun j => v j.succ)) with
      | none => trivial
      | some i => exact List.mem_range.1 (List.mem_of_find?_eq_some h)
    have h := this (v 0).length
    cases e : (List.range (v 0).length).find? (fun i => decide (P i fun j => v j.succ)) with
    | none => simp [optU]
    | some i => rw [e] at h; simp only [Option.elim] at h; simp [optU]; omega

/-- **Bounded count**: `1^{#{i < |c| : P i}}`. -/
theorem countN {k : ℕ} {P : ℕ → (Fin k → Word) → Prop} [∀ i v, Decidable (P i v)]
    (hP : FP (k + 1) (fun w => chi (P (w 0).length (fun i => w i.succ)))) :
    FP (k + 1) (fun w => unary ((List.range (w 0).length).filter
      (fun i => decide (P i (fun j => w j.succ)))).length) := by
  have key : ∀ n v, unary ((List.range n).filter (fun i => decide (P i v))).length =
      loopN (fun i v p => if P i v then true :: p else p) (fun _ => []) n v := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filter_append, loopN, ← ih]
      by_cases hp : P n v <;> simp [hp, unary, List.replicate_succ]
  refine FP.congr (loop (B := fun w => w 0) (FP.const k []) ?_ (FP.proj 0) (fun v => ?_))
    (fun w => (key _ _).symm)
  · refine ite' ?_ (comp₁ (cons₁ true) (FP.proj 1)) (FP.proj 1)
    exact FP.comp (g := fun w => chi (P (w 0).length (fun i => w i.succ)))
      (hs := fun i w => if (i : ℕ) = 0 then w 0 else w i.succ) hP
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using FP.proj 0
        · simpa using FP.proj j.succ.succ) |>.congr (fun w => by
          congr 2)
  · rw [← key, length_unary]
    exact le_trans (List.length_filter_le _ _) (by simp)

end FP

/-! ## Binary numerals -/

theorem ofBin_lt : ∀ w : Word, ofBin w < 2 ^ w.length
  | [] => by simp [ofBin]
  | b :: w => by
    have := ofBin_lt w
    simp only [ofBin, List.length_cons, pow_succ]
    split_ifs <;> omega


/-- Increment modulo `2^{|w|}` (fixed width, little-endian). -/
def incF : Word → Word
  | [] => []
  | b :: w => if b then false :: incF w else true :: w

theorem fixBin_succ : ∀ (L m : ℕ), fixBin L (m + 1) = incF (fixBin L m)
  | 0, _ => rfl
  | L + 1, m => by
    simp only [fixBin, incF]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h1 : (m + 1) % 2 = 1 := by omega
      have h2 : (m + 1) / 2 = m / 2 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 2 = 0 := by omega
      have h2 : (m + 1) / 2 = m / 2 + 1 := by omega
      simp [h, h1, h2, fixBin_succ L (m / 2)]

/-- Remove the trailing zeros (the most significant end) of a numeral. -/
def strip : Word → Word
  | [] => []
  | b :: w => if b = false ∧ strip w = [] then [] else b :: strip w

theorem natBin_cons (b : Bool) (m : ℕ) :
    natBin ((if b then 1 else 0) + 2 * m) = if b = false ∧ m = 0 then [] else b :: natBin m := by
  by_cases h : b = false ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · rw [if_neg h]
    have hbit : (if b then 1 else 0) + 2 * m = Nat.bit b m := by
      cases b <;> simp [Nat.bit]; ring
    have hne : Nat.bit b m ≠ 0 := by
      rw [← hbit]; cases b <;> simp_all
    rw [natBin, hbit, Nat.size_bit hne, natBin, Nat.succ_eq_add_one, fixBin, ← hbit]
    have h2 : ((if b then 1 else 0) + 2 * m) / 2 = m := by cases b <;> simp; omega
    rw [h2]
    cases b <;> simp

theorem natBin_ofBin : ∀ w : Word, natBin (ofBin w) = strip w
  | [] => rfl
  | b :: w => by
    rw [ofBin, natBin_cons, natBin_ofBin w, strip]
    have : ofBin w = 0 ↔ strip w = [] := by
      rw [← natBin_ofBin w]
      constructor
      · intro h; rw [h]; rfl
      · intro h
        have := ofBin_natBin (ofBin w)
        rw [h] at this
        exact this.symm
    simp only [this]

theorem size_ofBin (w : Word) : Nat.size (ofBin w) = (strip w).length := by
  rw [← natBin_ofBin, natBin, length_fixBin]

theorem ofBin_take_succ : ∀ (k : ℕ) (x : Word), ofBin (x.take (k + 1)) =
    ofBin (x.take k) + if (x.drop k).take 1 = [true] then 2 ^ k else 0
  | 0, [] => rfl
  | 0, b :: x => by cases b <;> simp [ofBin]
  | k + 1, [] => rfl
  | k + 1, b :: x => by
    rw [List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ofBin, ofBin,
      ofBin_take_succ k x]
    split_ifs <;> ring

theorem ofBin_take_lt (k : ℕ) (x : Word) : ofBin (x.take k) < 2 ^ k :=
  lt_of_lt_of_le (ofBin_lt _) (Nat.pow_le_pow_right (by norm_num) (by simp))

/-- `fixBin L` of a value given in binary: pad with zeros, then truncate. -/
theorem fixBin_ofBin_eq : ∀ (L : ℕ) (x : Word),
    fixBin L (ofBin x) = (x ++ List.replicate L false).take L
  | 0, _ => rfl
  | L + 1, [] => by
    have : fixBin L 0 = List.replicate L false := by
      induction L with
      | zero => rfl
      | succ L ih => simp [fixBin, ih, List.replicate_succ]
    simp [fixBin, ofBin, this, List.replicate_succ]
  | L + 1, b :: x => by
    rw [fixBin, ofBin]
    have h1 : ((if b then 1 else 0) + 2 * ofBin x) / 2 = ofBin x := by cases b <;> simp; omega
    have h2 : (x ++ List.replicate (L + 1) false).take L =
        (x ++ List.replicate L false).take L := by
      rw [List.replicate_succ', ← List.append_assoc,
        List.take_append_of_le_length (l₁ := x ++ List.replicate L false) (by simp)]
    rw [h1, fixBin_ofBin_eq L x, List.cons_append, List.take_succ_cons, h2]
    cases b <;> simp

namespace FP

theorem incF₁ : FP₁ incF :=
  rec₁ (c := []) (H := fun b x p => if b then false :: p else true :: x) (B := id)
    (fun b => by cases b
                 · exact comp₁ (cons₁ true) proj₂₀
                 · exact comp₁ (cons₁ false) proj₂₁) FP.id₁ rfl (fun _ _ => rfl)
    (fun x => by
      induction x with
      | nil => simp [incF]
      | cons b x ih => cases b <;> simp_all [incF])

/-- The fixed-width numeral of a unary count: `(c, l) ↦ fixBin |l| |c|`. -/
theorem fixBinU : FP₂ (fun c l : Word => fixBin l.length c.length) := by
  have key : ∀ n (v : Fin 1 → Word), fixBin (v 0).length n =
      loopN (fun _ _ p => incF p) (fun v => List.replicate ((v 0).length * [true].length) false)
        n v := by
    intro n v
    induction n with
    | zero =>
      simp only [loopN, List.length_singleton, mul_one]
      induction (v 0).length with
      | zero => rfl
      | succ L ih => simp [fixBin, ih, List.replicate_succ]
    | succ n ih => rw [fixBin_succ, ih, loopN]
  refine FP.congr (loop (B := fun w => w 1) (comp₂ smash₂ (FP.proj 0) (FP.const 1 _))
    (comp₁ incF₁ (FP.proj 1)) (FP.proj 1) (fun v => ?_)) (fun w => (key _ _).symm)
  rw [← key]; simp

theorem strip₁ : FP₁ strip :=
  rec₁ (c := []) (H := fun b _ p => if b = false ∧ p = [] then [] else b :: p) (B := id)
    (fun b => by
      cases b
      · exact FP.congr (ite' (Pred.eq (FP.proj 1) (FP.const 2 [])) (FP.const 2 [])
          (comp₁ (cons₁ false) (FP.proj 1))) (fun v => by simp)
      · exact FP.congr (comp₁ (cons₁ true) proj₂₁) (fun v => by simp))
    FP.id₁ rfl (fun _ _ => rfl)
    (fun x => by
      change _ ≤ x.length
      induction x with
      | nil => simp [strip]
      | cons b x ih => simp only [strip]; split_ifs <;> simp [ih])

/-- The binary numeral (no leading zeros) of a unary count. -/
theorem natBinU : FP₁ (fun c : Word => natBin c.length) := by
  refine FP.congr (comp₁ strip₁ (comp₂ fixBinU (FP.proj 0) (FP.proj 0))) (fun v => ?_)
  rw [← natBin_ofBin, ofBin_fixBin, Nat.mod_eq_of_lt]
  exact Nat.lt_two_pow_self

/-- Unary comparison: `[|a| ≤ |b|]`. -/
theorem leU : FP₂ (fun a b : Word => chi (a.length ≤ b.length)) :=
  FP.congr (comp₁ isNil₁ (comp₂ dropU (FP.proj 1) (FP.proj 0)))
    (fun v => by simp [List.drop_eq_nil_iff])

theorem Pred.leU {k : ℕ} {a b : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) :
    Pred k (fun v => (a v).length ≤ (b v).length) := comp₂ FP.leU ha hb

theorem Pred.eqU {k : ℕ} {a b : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) :
    Pred k (fun v => (a v).length = (b v).length) :=
  ((Pred.leU ha hb).and (Pred.leU hb ha)).congr (fun v => by omega)

theorem Pred.ltU {k : ℕ} {a b : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) :
    Pred k (fun v => (a v).length < (b v).length) :=
  (Pred.leU hb ha).not.congr (fun v => by omega)

/-- **Binary to unary, capped**: `(x, c) ↦ 1^{min(bin x, |c|)}`. The cap keeps the output
polynomial; this is how a binary value read from the input is compared with a unary one. -/
theorem binU : FP₂ (fun x c : Word => unary (min (ofBin x) c.length)) := by
  refine rec₂ (G := fun _ => []) (H := fun b _ c p =>
      (List.replicate (if b then 1 else 0) true ++ p ++ p).take c.length) (B := fun _ c => c)
    (const₁ _) (fun b => ?_) proj₂₁ (fun c => by simp [ofBin, unary]) (fun b x c => ?_)
    (fun x c => by simp)
  · cases b
    · exact FP.congr (comp₂ takeU (FP.proj 1) (comp₂ append₂ (FP.proj 2) (FP.proj 2)))
        (fun v => by simp)
    · exact FP.congr (comp₂ takeU (FP.proj 1) (comp₁ (cons₁ true)
        (comp₂ append₂ (FP.proj 2) (FP.proj 2)))) (fun v => by simp)
  · simp only [unary, ← List.replicate_add, List.take_replicate, ofBin]
    congr 1
    cases b <;> simp <;> omega

/-- Binary comparison: `[bin x < bin y]`. -/
theorem ltBin : FP₂ (fun x y : Word => chi (ofBin x < ofBin y)) := by
  have h : FP₃ (fun c x y : Word => chi (ofBin (x.take c.length) < ofBin (y.take c.length))) := by
    refine rec₃ (G := fun _ _ => [])
      (H := fun _ c x y p => chi ((¬ (x.drop c.length).take 1 = [true] ∧
        (y.drop c.length).take 1 = [true]) ∨
        (((x.drop c.length).take 1 = [true] ↔ (y.drop c.length).take 1 = [true]) ∧ p ≠ [])))
      (B := fun _ _ _ => [true]) (FP.const 2 _) (fun _ => ?_) (FP.const 3 _)
      (fun _ _ => by simp [chi, ofBin]) (fun b c x y => ?_) (fun c x y => by
        unfold chi; split_ifs <;> simp)
    · have hx : Pred 4 (fun w => ((w 2).drop (w 0).length).take 1 = [true]) :=
        comp₁ isTrue₁ (comp₂ dropU (FP.proj 0) (FP.proj 2)) |>.congr (fun w => by
          simp)
      have hy : Pred 4 (fun w => ((w 3).drop (w 0).length).take 1 = [true]) :=
        comp₁ isTrue₁ (comp₂ dropU (FP.proj 0) (FP.proj 3)) |>.congr (fun w => by
          simp)
      have hx' : Pred 4 (fun w => (((w 2).drop (w 0).length).take 1 = [true] ↔
          ((w 3).drop (w 0).length).take 1 = [true])) :=
        FP.congr (comp₂ iff₂ hx hy) (fun w => by simp only [chi_ne_nil])
      exact (hx.not.and hy).or (hx'.and (Pred.ne_nil (FP.proj 1)))
    · simp only [List.length_cons, ofBin_take_succ, chi_ne_nil]
      have := ofBin_take_lt c.length x
      have := ofBin_take_lt c.length y
      unfold chi
      congr 1
      apply propext
      split_ifs <;> simp_all <;> omega
  exact FP.congr (comp₃ h (comp₂ append₂ (FP.proj 0) (FP.proj 1)) (FP.proj 0) (FP.proj 1))
    (fun v => by simp [List.take_of_length_le])

theorem Pred.ltBin {k : ℕ} {a b : (Fin k → Word) → Word} (ha : FP k a) (hb : FP k b) :
    Pred k (fun v => ofBin (a v) < ofBin (b v)) := comp₂ FP.ltBin ha hb

/-- Truncated powers of two: `(s, c) ↦ 1^{min(2^{|s|}, |c|)}`. -/
theorem pow2U : FP₂ (fun s c : Word => unary (min (2 ^ s.length) c.length)) := by
  refine rec₂ (G := fun c => [true].take c.length) (H := fun _ _ c p => (p ++ p).take c.length)
    (B := fun _ c => c) (comp₂ takeU FP.id₁ (const₁ _))
    (fun b => comp₂ takeU (FP.proj 1) (comp₂ append₂ (FP.proj 2) (FP.proj 2))) proj₂₁
    (fun c => ?_) (fun b x c => ?_) (fun x c => by simp)
  · cases c <;> simp [unary]
  · simp only [unary, ← List.replicate_add, List.take_replicate, List.length_cons, pow_succ]
    congr 1; omega

/-- `1^{⌊log₂ m⌋ + 1}` from `1^m` (with `log₂ 0 = 0`). -/
theorem logU : FP₁ (fun c : Word => unary (Nat.log 2 c.length + 1)) := by
  refine FP.congr (ite' (Pred.eq (FP.proj 0) (FP.const 1 [])) (FP.const 1 [true])
    (comp₁ unary₁ (comp₁ natBinU (FP.proj 0)))) (fun v => ?_)
  by_cases h : v 0 = []
  · simp [h, unary]
  · rw [if_neg h, natBin, length_fixBin]
    congr 1
    have hn : (v 0).length ≠ 0 := by simpa using h
    apply le_antisymm
    · exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)
    · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 hn)

/-- `#{q < A : q < k} = min A k`. -/
theorem length_filter_range_lt (k : ℕ) : ∀ A : ℕ,
    ((List.range A).filter (fun q => decide (q < k))).length = min A k
  | 0 => by simp
  | A + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range_lt k A]
    by_cases h : A < k
    · simp [h]; omega
    · simp [h]; omega

/-- Unary division: `(a, m) ↦ 1^{|a| / |m|}`. -/
theorem divU : FP₂ (fun a m : Word => unary (a.length / m.length)) := by
  have hc := countN (k := 2) (P := fun q v => (q + 1) * (v 1).length ≤ (v 0).length)
    (FP.congr (Pred.leU (comp₂ smash₂ (comp₁ (cons₁ true) (FP.proj 0)) (FP.proj 2)) (FP.proj 1))
      (fun w => by simp))
  refine FP.congr (ite' (Pred.eq (FP.proj 1) (FP.const 2 [])) (FP.const 2 [])
    (compV₃ hc (FP.proj 0) (FP.proj 0) (FP.proj 1))) (fun v => ?_)
  by_cases h : v 1 = []
  · simp [h, unary]
  · rw [if_neg h]
    have hM : 0 < (v 1).length := List.length_pos_iff.2 h
    have e : (fun q => decide ((q + 1) * (![v 0, v 0, v 1] (Fin.succ 1)).length ≤
        (![v 0, v 0, v 1] (Fin.succ 0)).length)) =
        (fun q => decide (q < (v 0).length / (v 1).length)) := by
      funext q
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_two,
        Matrix.tail_cons]
      congr 1
      apply propext
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hM]
    simp only [Matrix.cons_val_zero] at e ⊢
    rw [e, length_filter_range_lt, min_eq_right (Nat.div_le_self _ _)]

/-! ## Reversal and left folds over the bits of a word -/

theorem rev₁ : FP₁ List.reverse :=
  rec₁ (c := []) (H := fun b _ p => p ++ [b]) (B := id)
    (fun b => comp₂ append₂ proj₂₁ (const₂ [b])) FP.id₁ rfl (fun _ _ => by simp)
    (fun x => by simp)

/-- **Left fold over the bits** of the second argument, with a parameter. The state length must
stay below an FP bound. -/
theorem foldB {S : Bool → Word → Word → Word} {I : Word → Word} {B : Word → Word → Word}
    (hS : ∀ b, FP₂ (S b)) (hI : FP₁ I) (hB : FP₂ B)
    (hbd : ∀ u p, (p.foldl (fun s b => S b u s) (I u)).length ≤ (B u p).length) :
    FP₂ (fun u p => p.foldl (fun s b => S b u s) (I u)) := by
  have key : ∀ (x u : Word), x.reverse.foldl (fun s b => S b u s) (I u) =
      (fun x u => x.reverse.foldl (fun s b => S b u s) (I u)) x u := fun _ _ => rfl
  have hR : FP₂ (fun x u => x.reverse.foldl (fun s b => S b u s) (I u)) :=
    rec₂ (G := I) (H := fun b _ u p => S b u p) (B := fun x u => B u x.reverse) hI
      (fun b => comp₂ (hS b) (FP.proj 1) (FP.proj 2)) (comp₂ hB proj₂₁ (comp₁ rev₁ proj₂₀))
      (fun _ => rfl) (fun b x u => by simp [List.foldl_append])
      (fun x u => hbd u x.reverse)
  exact FP.congr (comp₂ hR (comp₁ rev₁ (FP.proj 1)) (FP.proj 0)) (fun v => by simp)

end FP

/-! ## Parsing the self-delimiting code -/

/-- The first complete item of a code and the rest after it (`none` if there is none). -/
def firstItem : Word → Option (Word × Word)
  | true :: b :: rest => (firstItem rest).map (fun p => (b :: p.1, p.2))
  | false :: _ :: rest => some ([], rest)
  | _ => none

theorem decListAux_eq : ∀ (acc p : Word), decListAux acc p =
    match firstItem p with
    | some (a, r) => (acc.reverse ++ a) :: decListAux [] r
    | none => []
  | acc, true :: b :: rest => by
    rw [decListAux, decListAux_eq (b :: acc) rest, firstItem]
    cases firstItem rest <;> simp
  | acc, false :: _ :: rest => by simp [decListAux, firstItem]
  | _, [] => by simp [decListAux, firstItem]
  | _, [true] => by simp [decListAux, firstItem]
  | _, [false] => by simp [decListAux, firstItem]

theorem decList_eq (p : Word) : decList p =
    match firstItem p with
    | some (a, r) => a :: decList r
    | none => [] := by
  rw [decList, decListAux_eq]
  cases firstItem p <;> simp [decList]

theorem firstItem_some : ∀ {p a r : Word}, firstItem p = some (a, r) →
    r = p.drop (2 * a.length + 2) ∧ 2 * a.length + 2 ≤ p.length
  | true :: b :: rest, a, r, h => by
    rw [firstItem] at h
    cases e : firstItem rest with
    | none => rw [e] at h; simp at h
    | some q =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := firstItem_some (p := rest) (a := q.1) (r := q.2) e
      refine ⟨?_, ?_⟩
      · rw [h1]; simp only [List.length_cons]
        rw [show 2 * (q.1.length + 1) + 2 = (2 * q.1.length + 2) + 2 by ring]
        simp
      · simp only [List.length_cons]; omega
  | false :: _ :: rest, a, r, h => by
    simp only [firstItem, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | [], _, _, h => by simp [firstItem] at h
  | [true], _, _, h => by simp [firstItem] at h
  | [false], _, _, h => by simp [firstItem] at h

theorem length_decList_le (p : Word) : (decList p).length ≤ p.length := by
  induction h : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rw [decList_eq]
    cases e : firstItem p with
    | none => simp
    | some q =>
      obtain ⟨h1, h2⟩ := firstItem_some (r := q.2) (a := q.1) e
      have hc : q.2.length + (2 * q.1.length + 2) = n := by rw [h1]; simp; omega
      have := ih q.2.length (by omega) q.2 rfl
      simp only [List.length_cons]
      omega

/-- One step of the item scanner. The state is a 2-bit header (`00` expect a tag, `10` expect a
data bit, `01` skip the terminator's second bit, `11` done) followed by the item read so far. -/
def itemStep (b : Bool) (s : Word) : Word :=
  if s.take 2 = [false, false] then (if b then [true, false] else [false, true]) ++ s.drop 2
  else if s.take 2 = [true, false] then [false, false] ++ (s.drop 2 ++ [b])
  else if s.take 2 = [false, true] then [true, true] ++ s.drop 2
  else s

theorem itemStep_done (b : Bool) (acc : Word) :
    itemStep b (true :: true :: acc) = true :: true :: acc := by
  simp [itemStep]

theorem foldl_itemStep_done (acc : Word) : ∀ q : Word,
    q.foldl (fun s b => itemStep b s) (true :: true :: acc) = true :: true :: acc
  | [] => rfl
  | b :: q => by rw [List.foldl_cons, itemStep_done, foldl_itemStep_done acc q]

theorem foldl_itemStep_some : ∀ {p a r : Word} (acc : Word), firstItem p = some (a, r) →
    p.foldl (fun s b => itemStep b s) (false :: false :: acc) = true :: true :: (acc ++ a)
  | true :: b :: rest, a, r, acc, h => by
    rw [firstItem] at h
    cases e : firstItem rest with
    | none => rw [e] at h; simp at h
    | some q =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : itemStep true (false :: false :: acc) = true :: false :: acc := by
        simp [itemStep]
      have h2 : itemStep b (true :: false :: acc) = false :: false :: (acc ++ [b]) := by
        simp [itemStep]
      rw [List.foldl_cons, List.foldl_cons, h1, h2,
        foldl_itemStep_some (p := rest) (a := q.1) (r := q.2) _ e]
      simp
  | false :: c :: rest, a, r, acc, h => by
    simp only [firstItem, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : itemStep false (false :: false :: acc) = false :: true :: acc := by simp [itemStep]
    have h2 : itemStep c (false :: true :: acc) = true :: true :: acc := by simp [itemStep]
    rw [List.foldl_cons, List.foldl_cons, h1, h2, foldl_itemStep_done]
    simp
  | [], _, _, _, h => by simp [firstItem] at h
  | [true], _, _, _, h => by simp [firstItem] at h
  | [false], _, _, _, h => by simp [firstItem] at h

theorem foldl_itemStep_none : ∀ {p : Word} (acc : Word), firstItem p = none →
    (p.foldl (fun s b => itemStep b s) (false :: false :: acc)).take 2 ≠ [true, true]
  | true :: b :: rest, acc, h => by
    have h1 : itemStep true (false :: false :: acc) = true :: false :: acc := by simp [itemStep]
    have h2 : itemStep b (true :: false :: acc) = false :: false :: (acc ++ [b]) := by
      simp [itemStep]
    rw [List.foldl_cons, List.foldl_cons, h1, h2]
    apply foldl_itemStep_none
    rw [firstItem] at h
    cases e : firstItem rest with
    | none => rfl
    | some q => rw [e] at h; simp at h
  | false :: c :: rest, _, h => by simp [firstItem] at h
  | [], _, _ => by simp
  | [true], _, _ => by simp [itemStep]
  | [false], _, _ => by simp [itemStep]

theorem length_itemStep (b : Bool) (s : Word) : (itemStep b s).length ≤ s.length + 1 := by
  unfold itemStep
  have h2 : ∀ x y : Bool, s.take 2 = [x, y] → (s.drop 2).length + 2 = s.length := by
    intro x y h
    have := congrArg List.length h
    simp only [List.length_take, List.length_cons, List.length_nil] at this
    simp only [List.length_drop]; omega
  by_cases ha : s.take 2 = [false, false]
  · rw [if_pos ha]; have := h2 _ _ ha; cases b <;> simp <;> omega
  rw [if_neg ha]
  by_cases hb : s.take 2 = [true, false]
  · rw [if_pos hb]; have := h2 _ _ hb; simp; omega
  rw [if_neg hb]
  by_cases hc : s.take 2 = [false, true]
  · rw [if_pos hc]; have := h2 _ _ hc; simp; omega
  rw [if_neg hc]; omega

theorem length_foldl_itemStep : ∀ (p s : Word),
    (p.foldl (fun s b => itemStep b s) s).length ≤ s.length + p.length
  | [], s => by simp
  | b :: p, s => by
    rw [List.foldl_cons]
    have := length_foldl_itemStep p (itemStep b s)
    have := length_itemStep b s
    simp only [List.length_cons]; omega

/-- The first item of a code (`ε` if none). -/
def itemHd (p : Word) : Word := ((firstItem p).map Prod.fst).getD []

/-- The code after the first item (`ε` if none). -/
def itemTl (p : Word) : Word := ((firstItem p).map Prod.snd).getD []

theorem field_zero (p : Word) : field p 0 = itemHd p := by
  rw [field, decList_eq, itemHd]
  cases firstItem p <;> simp

theorem field_succ (p : Word) (i : ℕ) : field p (i + 1) = field (itemTl p) i := by
  rw [field, decList_eq, itemTl]
  cases firstItem p <;> simp [field, decList, decListAux]

namespace FP

theorem itemStep₂ (b : Bool) : FP₂ (fun _ s => itemStep b s) := by
  have hh : FP 2 (fun v => (v 1).take 2) := comp₂ takeU (FP.const 2 [true, true]) (FP.proj 1)
  have hd : FP 2 (fun v => (v 1).drop 2) := comp₂ dropU (FP.const 2 [true, true]) (FP.proj 1)
  exact ite' (Pred.eq hh (FP.const 2 _)) (comp₂ append₂ (FP.const 2 _) hd)
    (ite' (Pred.eq hh (FP.const 2 _)) (comp₂ append₂ (FP.const 2 _)
      (comp₂ append₂ hd (FP.const 2 _)))
      (ite' (Pred.eq hh (FP.const 2 _)) (comp₂ append₂ (FP.const 2 _) hd) (FP.proj 1)))

/-- The item scanner. -/
theorem itemScan₁ : FP₁ (fun p : Word => p.foldl (fun s b => itemStep b s) [false, false]) := by
  have h := foldB (S := fun b _ s => itemStep b s) (I := fun _ => [false, false])
    (B := fun _ p => true :: true :: p) itemStep₂ (const₁ _) (comp₁ (cons₁ true)
      (comp₁ (cons₁ true) proj₂₁))
    (fun u p => by have := length_foldl_itemStep p [false, false]; simp at this ⊢; omega)
  exact comp₂ h (FP.proj 0) (FP.proj 0)

theorem itemOk₁ : Pred 1 (fun v => firstItem (v 0) ≠ none) := by
  refine (Pred.eq (comp₂ takeU (FP.const 1 [true, true]) itemScan₁) (FP.const 1 [true, true])).congr
    (fun v => ?_)
  simp only [List.length_cons, List.length_nil]
  cases e : firstItem (v 0) with
  | none => simpa using foldl_itemStep_none [] e
  | some q =>
    rw [foldl_itemStep_some (r := q.2) (a := q.1) [] e]
    simp

theorem itemHd₁ : FP₁ itemHd := by
  refine FP.congr (ite' itemOk₁ (comp₂ dropU (FP.const 1 [true, true]) itemScan₁) (FP.const 1 []))
    (fun v => ?_)
  rw [itemHd]
  cases e : firstItem (v 0) with
  | none => simp
  | some q =>
    rw [if_pos (by simp)]
    beta_reduce
    rw [foldl_itemStep_some (r := q.2) (a := q.1) [] e]
    simp

theorem itemTl₁ : FP₁ itemTl := by
  refine FP.congr (ite' itemOk₁ (comp₂ dropU (comp₁ (cons₁ true) (comp₁ (cons₁ true)
      (comp₂ append₂ itemHd₁ itemHd₁))) (FP.proj 0)) (FP.const 1 [])) (fun v => ?_)
  rw [itemTl, itemHd]
  cases e : firstItem (v 0) with
  | none => simp
  | some q =>
    obtain ⟨h1, -⟩ := firstItem_some (r := q.2) (a := q.1) e
    simp only [Option.map_some, Option.getD_some, List.length_cons, List.length_append, h1]
    rw [if_pos (by simp)]
    congr 1; ring

/-- Components of a packed tuple. -/
theorem field₁ : ∀ i : ℕ, FP₁ (fun p => field p i)
  | 0 => FP.congr itemHd₁ (fun _ => (field_zero _).symm)
  | i + 1 => FP.congr (comp₁ (field₁ i) itemTl₁) (fun _ => (field_succ _ _).symm)

end FP

/-! ## Folding over the items of a code -/

/-- One item step on `(position, state)`: read the item at the position, if any. -/
def itemT (S : Word → Word → Word) (w : Word) : ℕ × Word → ℕ × Word
  | (pos, st) => match firstItem (w.drop pos) with
    | some (a, _) => (pos + (2 * a.length + 2), S st a)
    | none => (pos, st)

theorem itemT_none {S : Word → Word → Word} {w : Word} {pos : ℕ} {st : Word}
    (h : firstItem (w.drop pos) = none) : ∀ k, (itemT S w)^[k] (pos, st) = (pos, st)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show itemT S w (pos, st) = (pos, st) by simp [itemT, h]]
    exact itemT_none h k

theorem itemT_iter (S : Word → Word → Word) (w : Word) : ∀ (k pos : ℕ) (st : Word),
    ((itemT S w)^[k] (pos, st)).2 = ((decList (w.drop pos)).take k).foldl S st ∧
      (pos ≤ w.length → ((itemT S w)^[k] (pos, st)).1 ≤ w.length)
  | 0, pos, st => by simp
  | k + 1, pos, st => by
    rw [Function.iterate_succ_apply]
    cases e : firstItem (w.drop pos) with
    | none =>
      rw [show itemT S w (pos, st) = (pos, st) by simp [itemT, e], itemT_none e, decList_eq, e]
      simp
    | some q =>
      obtain ⟨h1, h2⟩ := firstItem_some (r := q.2) (a := q.1) e
      rw [show itemT S w (pos, st) = (pos + (2 * q.1.length + 2), S st q.1) by simp [itemT, e]]
      obtain ⟨ih1, ih2⟩ := itemT_iter S w k (pos + (2 * q.1.length + 2)) (S st q.1)
      refine ⟨?_, fun _ => ih2 (by simp at h2; omega)⟩
      rw [ih1, decList_eq (w.drop pos), e]
      simp only [List.take_succ_cons, List.foldl_cons]
      rw [h1, List.drop_drop]

theorem itemT_len {S : Word → Word → Word} (hS : ∀ s a, (S s a).length ≤ s.length + 1)
    (w : Word) : ∀ (k pos : ℕ) (st : Word),
    ((itemT S w)^[k] (pos, st)).2.length ≤ st.length + k
  | 0, _, _ => by simp
  | k + 1, pos, st => by
    rw [Function.iterate_succ_apply]
    cases e : firstItem (w.drop pos) with
    | none => rw [show itemT S w (pos, st) = (pos, st) by simp [itemT, e], itemT_none e]; simp
    | some q =>
      rw [show itemT S w (pos, st) = (pos + (2 * q.1.length + 2), S st q.1) by simp [itemT, e]]
      have := itemT_len hS w k (pos + (2 * q.1.length + 2)) (S st q.1)
      have := hS st q.1
      omega

/-- Leading ones: `1^{pos}` of `1^{pos} 0 st`. -/
def leadOnes : Word → Word
  | true :: x => true :: leadOnes x
  | _ => []

theorem leadOnes_enc (pos : ℕ) (st : Word) : leadOnes (unary pos ++ false :: st) = unary pos := by
  induction pos with
  | zero => rfl
  | succ n ih =>
    have : unary (n + 1) ++ false :: st = true :: (unary n ++ false :: st) := by
      simp [unary, List.replicate_succ]
    rw [this, leadOnes, ih]; simp [unary, List.replicate_succ]

/-- The encoded step of the item fold. -/
def itemStepW (S : Word → Word → Word → Word) (u w s : Word) : Word :=
  let pos := (leadOnes s).length
  let st := s.drop (pos + 1)
  if firstItem (w.drop pos) ≠ none then
    unary (pos + (2 * (itemHd (w.drop pos)).length + 2)) ++ false :: S u st (itemHd (w.drop pos))
  else s

theorem itemStepW_enc (S : Word → Word → Word → Word) (u w : Word) (pos : ℕ) (st : Word) :
    itemStepW S u w (unary pos ++ false :: st) =
      (fun p : ℕ × Word => unary p.1 ++ false :: p.2) (itemT (S u) w (pos, st)) := by
  simp only [itemStepW, leadOnes_enc, length_unary]
  have hd : (unary pos ++ false :: st).drop (pos + 1) = st := by
    rw [show pos + 1 = (unary pos).length + 1 by simp, ← List.drop_drop,
      List.drop_left]; rfl
  rw [hd]
  cases e : firstItem (w.drop pos) with
  | none => simp [itemT, e]
  | some q => simp [itemT, e, itemHd]

namespace FP

theorem leadOnes₁ : FP₁ leadOnes :=
  rec₁ (c := []) (H := fun b _ p => if b then true :: p else []) (B := id)
    (fun b => by
      cases b
      · exact const₂ []
      · exact comp₁ (cons₁ true) proj₂₁) FP.id₁ rfl (fun b x => by cases b <;> rfl)
    (fun x => by
      change _ ≤ x.length
      induction x with
      | nil => simp [leadOnes]
      | cons b x ih => cases b <;> simp [leadOnes, ih])

theorem itemStepW₃ {S : Word → Word → Word → Word} (hS : FP₃ S) : FP₃ (itemStepW S) := by
  have hpos : FP 3 (fun v => leadOnes (v 2)) := comp₁ leadOnes₁ (FP.proj 2)
  have hrem : FP 3 (fun v => (v 1).drop (leadOnes (v 2)).length) := comp₂ dropU hpos (FP.proj 1)
  have hst : FP 3 (fun v => (v 2).drop ((leadOnes (v 2)).length + 1)) :=
    comp₂ dropU (comp₁ (cons₁ true) hpos) (FP.proj 2)
  have hhd := comp₁ itemHd₁ hrem
  refine FP.congr (ite' (Pred.comp₁ (P := fun p => firstItem p ≠ none) itemOk₁ hrem)
    (comp₂ append₂ (comp₁ unary₁ (comp₂ append₂ hpos
    (comp₁ (cons₁ true) (comp₁ (cons₁ true) (comp₂ append₂ hhd hhd)))))
    (comp₁ (cons₁ false) (comp₃ hS (FP.proj 0) hst hhd))) (FP.proj 2)) (fun v => ?_)
  simp only [itemStepW]
  congr 2
  simp [unary]; ring_nf

/-- **Fold over the items** of a code: `(u, w) ↦ foldl (S u) (I u) (decList w)`, for a step that
adds at most one bit per item. -/
theorem foldItems {S : Word → Word → Word → Word} {I : Word → Word} (hS : FP₃ S) (hI : FP₁ I)
    (hlen : ∀ u s a, (S u s a).length ≤ s.length + 1) :
    FP₂ (fun u w => (decList w).foldl (S u) (I u)) := by
  have key : ∀ n (v : Fin 2 → Word),
      loopN (fun _ v p => itemStepW S (v 0) (v 1) p) (fun v => false :: I (v 0)) n v =
        (fun p : ℕ × Word => unary p.1 ++ false :: p.2)
          ((itemT (S (v 0)) (v 1))^[n] (0, I (v 0))) := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [loopN, ih, Function.iterate_succ_apply']
      exact itemStepW_enc S _ _ _ _
  have hL := loop (k := 2) (S := fun _ v p => itemStepW S (v 0) (v 1) p)
    (I := fun v => false :: I (v 0)) (B := fun v => v 0 ++ v 2 ++ false :: I (v 1))
    (comp₁ (cons₁ false) (comp₁ hI (FP.proj 0))) (comp₃ (itemStepW₃ hS) (FP.proj 2) (FP.proj 3)
      (FP.proj 1)) (comp₂ append₂ (comp₂ append₂ (FP.proj 0) (FP.proj 2))
        (comp₁ (cons₁ false) (comp₁ hI (FP.proj 1))))
    (fun v => by
      rw [key]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h1 := (itemT_iter (S (v (1 : Fin 3))) (v 2) (v 0).length 0 (I (v 1))).2 (Nat.zero_le _)
      have h2 := itemT_len (hlen (v 1)) (v 2) (v 0).length 0 (I (v 1))
      simp only [List.length_append, length_unary, List.length_cons] at h1 h2 ⊢
      change _ ≤ _ at h1
      omega)
  refine FP.congr (comp₂ dropU (comp₁ (cons₁ true) (comp₁ leadOnes₁
    (compV₃ hL (FP.proj 1) (FP.proj 0) (FP.proj 1))))
    (compV₃ hL (FP.proj 1) (FP.proj 0) (FP.proj 1))) (fun v => ?_)
  have e : (fun i : Fin 2 => ![v 1, v 0, v 1] i.succ) = ![v 0, v 1] := by
    funext j; fin_cases j <;> rfl
  simp only [e, key, leadOnes_enc, length_unary, List.length_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show ((itemT (S (v 0)) (v 1))^[(v 1).length] (0, I (v 0))).1 + 1 =
    (unary ((itemT (S (v 0)) (v 1))^[(v 1).length] (0, I (v 0))).1).length + 1 by simp,
    ← List.drop_drop, List.drop_left]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [(itemT_iter _ _ _ _ _).1, List.drop_zero, List.take_of_length_le (length_decList_le _)]

end FP

end OwfProvability
