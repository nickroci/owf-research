/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.CircuitComb
import Mathlib.Algebra.BigOperators.Fin

/-!
# Compiling Cobham derivations to circuits

Every FP function has a family of polynomial-size circuits (P ⊆ P/poly). The compiler works by
induction on the Cobham derivation. At *width* `W` the arguments are given as padded pair codes
`padCode W (v i)` laid side by side (`inCode W v`), and the compiled circuit outputs
`padCode (oW W) (g v)` for an output width `oW W`.

The building blocks, all with bit semantics and size bounds:
* `sel`: each output bit is an input bit or a constant (re-wiring, padding, constants);
* `repad A B`: from `padCode A y` to `padCode B y`;
* `parN F m`: `m` circuits side by side; `iterSeq I S t`: `t` stages after an initial circuit;
* `parL`: a fixed list of circuits side by side;
* the multiplexer of `CircuitComb`.

Limited recursion on notation is unrolled over the suffixes of the recursion argument: stage `j`
replaces `f(x_{>j})` by `f(x_{≥j}) = h_{x_j}(x_{>j}, f(x_{>j}), v)` if position `j` holds a bit,
and keeps it otherwise; the state passes the whole input along.
-/

namespace OwfProvability

namespace Circuit

/-! ## Selection circuits -/

/-- A source for one output bit of a selection circuit. -/
inductive Src
  | inp (i : ℕ)
  | lit (b : Bool)

/-- The gate reading a source. -/
def Src.gate : Src → Gate
  | .inp i => .inp i
  | .lit b => .const b

/-- The value of a source on input `x`. -/
def Src.val (x : Word) : Src → Bool
  | .inp i => x.getD i false
  | .lit b => b

theorem wires_srcs (x : Word) : ∀ (ins : List Src) (acc : List Bool),
    (ins.map Src.gate).foldl (fun vals g => vals ++ [g.eval x vals]) acc =
      acc ++ ins.map (Src.val x)
  | [], acc => by simp
  | s :: ins, acc => by
    rw [List.map_cons, List.foldl_cons, wires_srcs x ins]
    cases s <;> simp [Src.gate, Src.val, Gate.eval]

/-- **Selection circuit**: output bit `i` is the source `ins[i]`. -/
def sel (ins : List Src) : Circuit := ⟨ins.map Src.gate, List.range ins.length⟩

theorem eval_sel (ins : List Src) (x : Word) : (sel ins).eval x = ins.map (Src.val x) := by
  have hw : (sel ins).wires x = ins.map (Src.val x) := by
    simpa [wires, sel] using wires_srcs x ins []
  simp only [eval]
  rw [hw]
  have := map_getD_range (ins.map (Src.val x))
  rw [List.length_map] at this
  exact this

@[simp] theorem size_sel (ins : List Src) : (sel ins).size = 2 * ins.length := by
  simp [sel, size]; omega

@[simp] theorem gates_sel (ins : List Src) : (sel ins).gates.length = ins.length := by
  simp [sel]

/-! ## Padded codes, bit by bit -/

theorem map_getD_range_of_length {l : List Bool} {n : ℕ} (h : l.length = n) :
    (List.range n).map (fun i => l.getD i false) = l := by
  subst h; exact map_getD_range l

theorem getD_padCode (L : ℕ) (y : Word) (i : ℕ) :
    (padCode L y).getD i false = (encodeIn y).getD i false :=
  getD_append_replicate_false _ _ _

theorem encodeIn_cons (b : Bool) (y : Word) : encodeIn (b :: y) = true :: b :: encodeIn y := rfl

theorem getD_encodeIn_even : ∀ (y : Word) (i : ℕ),
    (encodeIn y).getD (2 * i) false = decide (i < y.length)
  | [], i => by simp [encodeIn]
  | b :: y, 0 => by simp [encodeIn_cons]
  | b :: y, i + 1 => by
    rw [encodeIn_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ,
      List.getD_cons_succ, getD_encodeIn_even y i]
    simp

theorem getD_encodeIn_odd : ∀ (y : Word) (i : ℕ),
    (encodeIn y).getD (2 * i + 1) false = y.getD i false
  | [], i => by simp [encodeIn]
  | b :: y, 0 => by simp [encodeIn_cons]
  | b :: y, i + 1 => by
    rw [encodeIn_cons, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring, List.getD_cons_succ,
      List.getD_cons_succ, getD_encodeIn_odd y i]
    simp

theorem getD_encodeIn_of_le {y : Word} {i : ℕ} (h : 2 * y.length ≤ i) :
    (encodeIn y).getD i false = false := by
  rw [List.getD_eq_default _ _ (by rw [length_encodeIn]; exact h)]

theorem encodeIn_drop : ∀ (n : ℕ) (y : Word), encodeIn (y.drop n) = (encodeIn y).drop (2 * n)
  | 0, y => by simp
  | n + 1, [] => by simp [encodeIn]
  | n + 1, b :: y => by
    rw [List.drop_succ_cons, encodeIn_drop n y, encodeIn_cons,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    rfl

theorem getD_encodeIn_drop (n : ℕ) (y : Word) (r : ℕ) :
    (encodeIn (y.drop n)).getD r false = (encodeIn y).getD (2 * n + r) false := by
  rw [encodeIn_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- A list of the right length that agrees bitwise with the pair code is the padded code. -/
theorem eq_padCode {l : List Bool} {L : ℕ} {y : Word} (hl : l.length = 2 * L) (hy : y.length ≤ L)
    (h : ∀ i < 2 * L, l.getD i false = (encodeIn y).getD i false) : l = padCode L y := by
  apply List.ext_getElem (by rw [hl, length_padCode hy])
  intro i h1 h2
  have := h i (hl ▸ h1)
  rw [List.getD_eq_getElem _ _ h1] at this
  rw [this, ← getD_padCode L y i, List.getD_eq_getElem _ _ h2]

/-- Bit `i` of a flattened list of blocks of equal length `n`. -/
theorem getD_flatten_ofFn {k n : ℕ} (f : Fin k → List Bool) (hf : ∀ i, (f i).length = n)
    (i : Fin k) {r : ℕ} (hr : r < n) :
    (List.ofFn f).flatten.getD (n * i + r) false = (f i).getD r false := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, mul_zero, zero_add]
      rw [List.getD_append _ _ _ _ (by rw [hf]; exact hr)]
    · rw [List.getD_append_right _ _ _ _ (by rw [hf, Fin.val_succ]; nlinarith)]
      rw [hf, Fin.val_succ, show n * (i + 1) + r - n = n * i + r by
        rw [Nat.mul_add, Nat.mul_one]; omega]
      exact ih (fun j => f j.succ) (fun j => hf j.succ) i

theorem length_flatten_ofFn {k n : ℕ} (f : Fin k → List Bool) (hf : ∀ i, (f i).length = n) :
    (List.ofFn f).flatten.length = k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun j => hf j.succ)]
    ring

/-- The input code at width `W`: the padded codes of the arguments, side by side. -/
def inCode {k : ℕ} (W : ℕ) (v : Fin k → Word) : Word :=
  (List.ofFn fun i => padCode W (v i)).flatten

theorem length_inCode {k : ℕ} {W : ℕ} {v : Fin k → Word} (h : ∀ i, (v i).length ≤ W) :
    (inCode W v).length = k * (2 * W) :=
  length_flatten_ofFn _ (fun i => length_padCode (h i))

theorem getD_inCode {k : ℕ} {W : ℕ} {v : Fin k → Word} (h : ∀ i, (v i).length ≤ W) (i : Fin k)
    {r : ℕ} (hr : r < 2 * W) :
    (inCode W v).getD (2 * W * i + r) false = (encodeIn (v i)).getD r false := by
  rw [inCode, getD_flatten_ofFn _ (fun i => length_padCode (h i)) i hr, getD_padCode]

theorem inCode_cons {k : ℕ} (W : ℕ) (x : Word) (v : Fin k → Word) :
    inCode W (Fin.cons x v : Fin (k + 1) → Word) = padCode W x ++ inCode W v := by
  simp [inCode, List.ofFn_succ]

/-! ## Polynomial bounds -/

/-- `f` is bounded by a polynomial in `W`. -/
def PolyB (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ W, f W ≤ (W + 2) ^ e

namespace PolyB

theorem le_pow_add_two (W e : ℕ) : 1 ≤ (W + 2) ^ e := Nat.one_le_pow _ _ (by omega)

theorem of_le {f g : ℕ → ℕ} (hg : PolyB g) (h : ∀ W, f W ≤ g W) : PolyB f := by
  obtain ⟨e, he⟩ := hg; exact ⟨e, fun W => le_trans (h W) (he W)⟩

theorem const (c : ℕ) : PolyB (fun _ => c) :=
  ⟨c, fun W => le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) c)⟩

theorem id : PolyB (fun W => W) := ⟨1, fun W => by simp⟩

theorem add {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun W => f W + g W) := by
  obtain ⟨e₁, h₁⟩ := hf; obtain ⟨e₂, h₂⟩ := hg
  refine ⟨e₁ + e₂ + 1, fun W => ?_⟩
  have a := le_pow_add_two W e₁; have b := le_pow_add_two W e₂
  calc f W + g W ≤ (W + 2) ^ e₁ * (W + 2) ^ e₂ + (W + 2) ^ e₁ * (W + 2) ^ e₂ := by
        have := h₁ W; have := h₂ W; nlinarith
    _ = (W + 2) ^ e₁ * (W + 2) ^ e₂ * 2 := by ring
    _ ≤ (W + 2) ^ e₁ * (W + 2) ^ e₂ * (W + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (W + 2) ^ (e₁ + e₂ + 1) := by ring

theorem mul {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun W => f W * g W) := by
  obtain ⟨e₁, h₁⟩ := hf; obtain ⟨e₂, h₂⟩ := hg
  exact ⟨e₁ + e₂, fun W => by rw [pow_add]; exact Nat.mul_le_mul (h₁ W) (h₂ W)⟩

theorem comp {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun W => f (g W)) := by
  obtain ⟨e₁, h₁⟩ := hf; obtain ⟨e₂, h₂⟩ := hg
  refine ⟨(e₂ + 2) * e₁, fun W => ?_⟩
  have hX := le_pow_add_two W e₂
  have h4 : g W + 2 ≤ (W + 2) ^ (e₂ + 2) := by
    have := h₂ W
    have e : (W + 2) ^ (e₂ + 2) = (W + 2) ^ e₂ * ((W + 2) * (W + 2)) := by ring
    have h4 : (W + 2) ^ e₂ * 4 ≤ (W + 2) ^ e₂ * ((W + 2) * (W + 2)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    omega
  calc f (g W) ≤ (g W + 2) ^ e₁ := h₁ _
    _ ≤ ((W + 2) ^ (e₂ + 2)) ^ e₁ := Nat.pow_le_pow_left h4 _
    _ = (W + 2) ^ ((e₂ + 2) * e₁) := by rw [← pow_mul]

theorem sum {m : ℕ} {f : Fin m → ℕ → ℕ} (hf : ∀ i, PolyB (f i)) :
    PolyB (fun W => ∑ i, f i W) := by
  induction m with
  | zero => exact of_le (const 0) (fun W => by simp)
  | succ m ih =>
    exact of_le (add (hf 0) (ih (fun i => hf i.succ))) (fun W => by rw [Fin.sum_univ_succ])

end PolyB

/-! ## Repadding -/

/-- From `padCode A y` to `padCode B y`: copy the first `2A` bits, pad with zeros to `2B`. -/
def repad (A B : ℕ) : Circuit :=
  sel ((List.range (2 * B)).map fun i => if i < 2 * A then .inp i else .lit false)

theorem eval_repad {A B : ℕ} {y : Word} (hA : y.length ≤ A) (hB : y.length ≤ B) :
    (repad A B).eval (padCode A y) = padCode B y := by
  rw [repad, eval_sel, List.map_map]
  apply eq_padCode (by simp) hB
  intro i hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  split_ifs with h
  · simp only [Src.val, getD_padCode]
  · simp only [Src.val]; rw [getD_encodeIn_of_le (by omega)]

@[simp] theorem length_eval (C : Circuit) (x : Word) : (C.eval x).length = C.outputs.length := by
  simp [eval]

@[simp] theorem outputs_sel (ins : List Src) : (sel ins).outputs.length = ins.length := by
  simp [sel]

@[simp] theorem size_repad (A B : ℕ) : (repad A B).size = 4 * B := by
  simp [repad]; ring

@[simp] theorem outputs_repad (A B : ℕ) : (repad A B).outputs.length = 2 * B := by
  simp [repad]

/-! ## Iterated parallel and sequential composition -/

/-- `m` circuits side by side, all reading the same input. -/
def parN (F : ℕ → Circuit) : ℕ → Circuit
  | 0 => ⟨[], []⟩
  | m + 1 => par (parN F m) (F m)

theorem eval_parN (F : ℕ → Circuit) (x : Word) : ∀ m,
    (parN F m).eval x = ((List.range m).map fun q => (F q).eval x).flatten
  | 0 => by simp [parN, eval]
  | m + 1 => by rw [parN, eval_par, eval_parN F x m, List.range_succ]; simp

theorem size_parN (F : ℕ → Circuit) : ∀ m, (parN F m).size = ∑ q ∈ Finset.range m, (F q).size
  | 0 => rfl
  | m + 1 => by rw [parN, size_par, size_parN F m, Finset.sum_range_succ]

theorem mux_eq_parN (n : ℕ) : ∀ i, mux n i = parN (mux1 n) i
  | 0 => rfl
  | i + 1 => by rw [mux, parN, mux_eq_parN n i]

/-- `t` stages after an initial circuit; stage `s` reads the outputs of the previous one. -/
def iterSeq (I : Circuit) (S : ℕ → Circuit) : ℕ → Circuit
  | 0 => I
  | t + 1 => seq (iterSeq I S t) (S t)

theorem eval_iterSeq_succ (I : Circuit) (S : ℕ → Circuit) (t : ℕ) (x : Word) :
    (iterSeq I S (t + 1)).eval x = (S t).eval ((iterSeq I S t).eval x) := eval_seq _ _ _

theorem size_seq_le (C₁ C₂ : Circuit) : (seq C₁ C₂).size ≤ C₁.size + C₂.size := by
  have := size_seq C₁ C₂
  simp only [size] at this ⊢; omega

theorem size_iterSeq_le (I : Circuit) (S : ℕ → Circuit) : ∀ t,
    (iterSeq I S t).size ≤ I.size + ∑ s ∈ Finset.range t, (S s).size
  | 0 => by simp [iterSeq]
  | t + 1 => by
    rw [iterSeq, Finset.sum_range_succ]
    have := size_iterSeq_le I S t
    have := size_seq_le (iterSeq I S t) (S t)
    omega

/-- A fixed list of circuits side by side. -/
def parL : List Circuit → Circuit
  | [] => ⟨[], []⟩
  | C :: Cs => par C (parL Cs)

theorem eval_parL (x : Word) : ∀ Cs : List Circuit,
    (parL Cs).eval x = (Cs.map fun C => C.eval x).flatten
  | [] => by simp [parL, eval]
  | C :: Cs => by rw [parL, eval_par, eval_parL x Cs]; simp

theorem size_parL : ∀ Cs : List Circuit, (parL Cs).size = (Cs.map size).sum
  | [] => rfl
  | C :: Cs => by rw [parL, size_par, size_parL Cs]; simp

/-! ## Generic facts about lists of bits -/

theorem getD_map_range {f : ℕ → Bool} {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

theorem eq_of_getD {l l' : List Bool} (hl : l.length = l'.length)
    (h : ∀ i < l.length, l.getD i false = l'.getD i false) : l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem eval_sel_range (n : ℕ) (φ : ℕ → Src) (x : Word) :
    (sel ((List.range n).map φ)).eval x = (List.range n).map fun r => Src.val x (φ r) := by
  rw [eval_sel, List.map_map]; rfl

theorem map_getD_append_left {l₁ l₂ : List Bool} {n : ℕ} (h : l₁.length = n) :
    (List.range n).map (fun i => (l₁ ++ l₂).getD i false) = l₁ := by
  apply eq_of_getD (by simp [h])
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [getD_map_range hi, List.getD_append _ _ _ _ (by omega)]

/-- Bit `n·q + r` of a flattened list of `m` blocks of length `n`. -/
theorem getD_flatten_map_range {n : ℕ} (f : ℕ → List Bool) (hf : ∀ q, (f q).length = n) :
    ∀ (m : ℕ) {q r : ℕ}, q < m → r < n →
      ((List.range m).map f).flatten.getD (n * q + r) false = (f q).getD r false
  | 0, _, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | m + 1, q, r, hq, hr => by
    have hlen : ((List.range m).map f).flatten.length = m * n := by
      rw [List.length_flatten, List.map_map]
      simp [Function.comp_def, hf, List.sum_replicate]
    rw [List.range_succ, List.map_append, List.flatten_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact getD_flatten_map_range f hf m hq hr
    · subst hq
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [show n * q + r - q * n = r by rw [Nat.mul_comm]; omega]

theorem length_flatten_map_range {n : ℕ} (f : ℕ → List Bool) (hf : ∀ q, (f q).length = n)
    (m : ℕ) : ((List.range m).map f).flatten.length = m * n := by
  rw [List.length_flatten, List.map_map]
  simp [Function.comp_def, hf, List.sum_replicate]

/-! ## The compiler invariant -/

/-- `C` compiles the `k`-ary function `g` with output width `oW`: at width `W`, on arguments of
length at most `W` given as padded codes, the circuit outputs the padded code of the value. -/
def Compiles {k : ℕ} (g : (Fin k → Word) → Word) (C : ℕ → Circuit) (oW : ℕ → ℕ) : Prop :=
  ∀ (W : ℕ) (v : Fin k → Word), (∀ i, (v i).length ≤ W) →
    (g v).length ≤ oW W ∧ (C W).eval (inCode W v) = padCode (oW W) (g v)

theorem Compiles.oW_le {k : ℕ} {g : (Fin k → Word) → Word} {C : ℕ → Circuit} {oW : ℕ → ℕ}
    (h : Compiles g C oW) (W : ℕ) : 2 * oW W ≤ (C W).size := by
  obtain ⟨h1, h2⟩ := h W (fun _ => []) (by simp)
  have := congrArg List.length h2
  rw [length_eval, length_padCode h1] at this
  simp only [size]; omega

/-! ## Base functions -/

theorem compiles_nil :
    Compiles (k := 0) (fun _ => []) (fun _ => ⟨[], []⟩) (fun _ => 0) := by
  intro W v _
  simp [eval, padCode, encodeIn]

/-- Circuit for `x ↦ b :: x`. -/
def consC (b : Bool) (W : ℕ) : Circuit :=
  sel ([.lit true, .lit b] ++ (List.range (2 * W)).map .inp)

theorem compiles_cons (b : Bool) :
    Compiles (k := 1) (fun v => b :: v 0) (consC b) (fun W => W + 1) := by
  intro W v hv
  refine ⟨by simpa using hv 0, ?_⟩
  have hin : inCode W v = padCode W (v 0) := by simp [inCode]
  have hm : ((List.range (2 * W)).map Src.inp).map (Src.val (padCode W (v 0))) =
      padCode W (v 0) := by
    rw [List.map_map]
    exact map_getD_range_of_length (length_padCode (hv 0))
  rw [consC, eval_sel, hin, List.map_append, hm]
  have h0 := hv 0
  simp only [List.map_cons, List.map_nil, Src.val, padCode, encodeIn_cons, List.length_cons,
    List.cons_append, List.nil_append]
  congr 4
  omega

@[simp] theorem size_consC (b : Bool) (W : ℕ) : (consC b W).size = 2 * (2 + 2 * W) := by
  simp [consC]; ring

/-- Circuit for the projection on argument `i` of `k`. -/
def projC (k : ℕ) (i : Fin k) (W : ℕ) : Circuit :=
  sel ((List.range (2 * W)).map fun r => .inp (2 * W * i + r))

theorem compiles_proj {k : ℕ} (i : Fin k) : Compiles (fun v => v i) (projC k i) (fun W => W) := by
  intro W v hv
  refine ⟨hv i, ?_⟩
  rw [projC, eval_sel_range]
  apply eq_padCode (by simp) (hv i)
  intro r hr
  rw [getD_map_range hr]
  exact getD_inCode hv i hr

@[simp] theorem size_projC (k : ℕ) (i : Fin k) (W : ℕ) : (projC k i W).size = 2 * (2 * W) := by
  simp [projC]

/-! ## Smash -/

/-- `[x₂ ∨ (x₀ ∧ x₁)]`. -/
def andOr : Circuit := ⟨[.inp 0, .inp 1, .inp 2, .and 0 1, .or 2 3], [4]⟩

theorem eval_andOr (x : Word) :
    andOr.eval x = [x.getD 2 false || (x.getD 0 false && x.getD 1 false)] := by
  simp [andOr, eval, wires, Gate.eval]

/-- Stage `a` of the or-of-ands chain on `2n` input bits plus an accumulator. -/
def orStage (n a : ℕ) : Circuit :=
  par (sel ((List.range (2 * n)).map .inp))
    (seq (sel [.inp (2 * a), .inp (2 * a + 1), .inp (2 * n)]) andOr)

/-- `[⋁_{a<n} (x_{2a} ∧ x_{2a+1}), 0]` on `2n` input bits. -/
def orAnd (n : ℕ) : Circuit :=
  seq (iterSeq (sel ((List.range (2 * n)).map .inp ++ [.lit false])) (orStage n) n)
    (sel [.inp (2 * n), .lit false])

/-- The or of the first `t` pairs. -/
def anyAnd (X : Word) (t : ℕ) : Bool :=
  (List.range t).any fun a => X.getD (2 * a) false && X.getD (2 * a + 1) false

theorem eval_orAnd_iter {n : ℕ} {X : Word} (hX : X.length = 2 * n) : ∀ t, t ≤ n →
    (iterSeq (sel ((List.range (2 * n)).map .inp ++ [.lit false])) (orStage n) t).eval X =
      X ++ [anyAnd X t]
  | 0, _ => by
    rw [iterSeq, eval_sel, List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, Src.val]
    rw [show (Src.val X ∘ Src.inp) = fun i => X.getD i false from rfl,
      map_getD_range_of_length hX]
    simp [anyAnd]
  | t + 1, ht => by
    rw [eval_iterSeq_succ, eval_orAnd_iter hX t (by omega), orStage, eval_par, eval_seq,
      eval_sel_range, eval_sel, eval_andOr]
    simp only [Src.val]
    rw [map_getD_append_left hX]
    simp only [List.map_cons, List.map_nil, Src.val, List.getD_cons_zero, List.getD_cons_succ]
    rw [List.getD_append _ _ _ (2 * t) (by omega), List.getD_append _ _ _ (2 * t + 1) (by omega),
      List.getD_append_right _ _ _ (2 * n) (by omega), hX, Nat.sub_self]
    simp [anyAnd, List.range_succ, List.any_append, Bool.or_comm]

theorem eval_orAnd {n : ℕ} {X : Word} (hX : X.length = 2 * n) :
    (orAnd n).eval X = [anyAnd X n, false] := by
  rw [orAnd, eval_seq, eval_orAnd_iter hX n le_rfl, eval_sel]
  simp only [List.map_cons, List.map_nil, Src.val]
  rw [List.getD_append_right _ _ _ _ (by omega), hX, Nat.sub_self]
  rfl

theorem size_orAnd_le (n : ℕ) : (orAnd n).size ≤ 2 * (2 * n + 1) + n * (2 * (2 * n) + 9) + 4 := by
  have h1 := size_iterSeq_le (sel ((List.range (2 * n)).map .inp ++ [.lit false])) (orStage n) n
  have h2 := size_seq_le (iterSeq (sel ((List.range (2 * n)).map .inp ++ [.lit false]))
    (orStage n) n) (sel [.inp (2 * n), .lit false])
  have h3 : ∀ a, (orStage n a).size = 2 * (2 * n) + 9 := by
    intro a
    rw [orStage, size_par, size_seq]
    simp [andOr, size]; ring
  rw [orAnd]
  simp only [h3, Finset.sum_const, Finset.card_range, smul_eq_mul, size_sel, List.length_append,
    List.length_map, List.length_range, List.length_cons, List.length_nil] at h1 h2 ⊢
  omega

/-- The selection feeding copy `q` of the smash circuit: pairs `(|x| > a, |y| ≥ ⌈(q+1)/(a+1)⌉)`. -/
def smashSel (W q : ℕ) : List Src :=
  (List.range (2 * W)).map fun r =>
    if r % 2 = 0 then .inp r
    else if (q + r / 2 + 1) / (r / 2 + 1) ≤ W then
      .inp (2 * W + 2 * ((q + r / 2 + 1) / (r / 2 + 1) - 1))
    else .lit false

/-- Circuit for smash at width `W`: output pair `q` is `(q < |x|·|y|, 0)`. -/
def smashC (W : ℕ) : Circuit := parN (fun q => seq (sel (smashSel W q)) (orAnd W)) (W * W)

theorem smash_cond {x y W q : ℕ} (hx : x ≤ W) :
    (∃ a < W, a < x ∧ q < y * (a + 1)) ↔ q < x * y := by
  constructor
  · rintro ⟨a, -, hax, hq⟩
    exact lt_of_lt_of_le hq (by rw [Nat.mul_comm x]; exact Nat.mul_le_mul_left _ (by omega))
  · intro hq
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    exact ⟨x - 1, by omega, by omega, by rw [Nat.sub_add_cancel hx0, Nat.mul_comm]; exact hq⟩

theorem anyAnd_smashSel {W : ℕ} {x y : Word} (hx : x.length ≤ W) (hy : y.length ≤ W) (q : ℕ) :
    anyAnd ((smashSel W q).map (Src.val (padCode W x ++ padCode W y))) W =
      decide (q < x.length * y.length) := by
  have hpx := length_padCode hx
  set S := padCode W x ++ padCode W y with hSdef
  have hS1 : ∀ i < 2 * W, S.getD i false = (encodeIn x).getD i false := fun i hi => by
    rw [hSdef, List.getD_append _ _ _ _ (by omega), getD_padCode]
  have hS2 : ∀ i, S.getD (2 * W + i) false = (encodeIn y).getD i false := fun i => by
    rw [hSdef, List.getD_append_right _ _ _ _ (by omega), hpx, Nat.add_sub_cancel_left,
      getD_padCode]
  have hterm : ∀ a < W,
      (((smashSel W q).map (Src.val S)).getD (2 * a) false &&
        ((smashSel W q).map (Src.val S)).getD (2 * a + 1) false) =
        decide (a < x.length ∧ q < y.length * (a + 1)) := by
    intro a ha
    rw [smashSel, List.map_map, getD_map_range (by omega), getD_map_range (by omega)]
    have e1 : (2 * a + 1) % 2 = 1 := by omega
    have e2 : (2 * a + 1) / 2 = a := by omega
    simp only [Function.comp_apply, Nat.mul_mod_right, if_true, e1, e2, one_ne_zero, if_false]
    rw [show Src.val S (Src.inp (2 * a)) = S.getD (2 * a) false from rfl, hS1 _ (by omega),
      getD_encodeIn_even]
    have hc1 : 1 ≤ (q + a + 1) / (a + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hcy : (q + a + 1) / (a + 1) ≤ y.length ↔ q < y.length * (a + 1) := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      constructor <;> intro h <;> nlinarith
    split_ifs with hc
    · rw [show Src.val S (Src.inp (2 * W + 2 * ((q + a + 1) / (a + 1) - 1))) =
        S.getD (2 * W + 2 * ((q + a + 1) / (a + 1) - 1)) false from rfl, hS2, getD_encodeIn_even]
      by_cases h : (q + a + 1) / (a + 1) ≤ y.length
      · have := hcy.1 h; simp [this]; omega
      · have : ¬ q < y.length * (a + 1) := fun h' => h (hcy.2 h')
        simp [this]; omega
    · have : ¬ q < y.length * (a + 1) := fun h' => hc (le_trans (hcy.2 h') hy)
      simp [this, Src.val]
  rw [anyAnd, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff,
    ← smash_cond (y := y.length) hx]
  constructor
  · rintro ⟨a, ha, h⟩
    have ha' := List.mem_range.1 ha
    rw [hterm a ha', decide_eq_true_iff] at h
    exact ⟨a, ha', h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, List.mem_range.2 ha, by rw [hterm a ha, decide_eq_true_iff]; exact h⟩

theorem compiles_smash :
    Compiles (k := 2) (fun v => List.replicate ((v 0).length * (v 1).length) false) smashC
      (fun W => W * W) := by
  intro W v hv
  have hx := hv 0
  have hy := hv 1
  have hm : (v 0).length * (v 1).length ≤ W * W := Nat.mul_le_mul hx hy
  refine ⟨by simpa using hm, ?_⟩
  have hin : inCode W v = padCode W (v 0) ++ padCode W (v 1) := by simp [inCode, List.ofFn_succ]
  rw [smashC, eval_parN, hin]
  have hcopy : ∀ q, (seq (sel (smashSel W q)) (orAnd W)).eval (padCode W (v 0) ++ padCode W (v 1))
      = [decide (q < (v 0).length * (v 1).length), false] := by
    intro q
    rw [eval_seq, eval_sel, eval_orAnd (by simp [smashSel]), anyAnd_smashSel hx hy]
  simp only [hcopy]
  apply eq_padCode (by rw [length_flatten_map_range (n := 2) _ (fun q => rfl)]; ring)
    (by simpa using hm)
  intro i hi
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ i = 2 * j + c :=
    ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 2).symm⟩
  rw [getD_flatten_map_range (n := 2) _ (fun q => rfl) _ (by omega) hc]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rw [Nat.add_zero, getD_encodeIn_even]; simp
  · rw [getD_encodeIn_odd]; simp

theorem size_smashC_le (W : ℕ) :
    (smashC W).size ≤ W * W * (2 * (2 * W) + (2 * (2 * W + 1) + W * (2 * (2 * W) + 9) + 4)) := by
  rw [smashC, size_parN]
  calc ∑ q ∈ Finset.range (W * W), (seq (sel (smashSel W q)) (orAnd W)).size
      ≤ ∑ _q ∈ Finset.range (W * W),
          (2 * (2 * W) + (2 * (2 * W + 1) + W * (2 * (2 * W) + 9) + 4)) := by
        apply Finset.sum_le_sum
        intro q _
        have h1 := size_seq_le (sel (smashSel W q)) (orAnd W)
        have h2 := size_orAnd_le W
        have h3 : (sel (smashSel W q)).size = 2 * (2 * W) := by simp [smashSel]
        omega
    _ = _ := by simp

/-! ## Composition -/

/-- Circuit for `g ∘ (h_i)_i`: the `h_i` side by side, repadded to the common width `∑ oW_i`. -/
def compC {m : ℕ} (Cg : ℕ → Circuit) (Cs : Fin m → ℕ → Circuit) (oWs : Fin m → ℕ → ℕ)
    (W : ℕ) : Circuit :=
  seq (parL (List.ofFn fun i => seq (Cs i W) (repad (oWs i W) (∑ j, oWs j W))))
    (Cg (∑ j, oWs j W))

theorem compiles_comp {k m : ℕ} {g : (Fin m → Word) → Word}
    {hs : Fin m → (Fin k → Word) → Word} {Cg : ℕ → Circuit} {oWg : ℕ → ℕ}
    {Cs : Fin m → ℕ → Circuit} {oWs : Fin m → ℕ → ℕ}
    (hg : Compiles g Cg oWg) (hh : ∀ i, Compiles (hs i) (Cs i) (oWs i)) :
    Compiles (fun v => g (fun i => hs i v)) (compC Cg Cs oWs) (fun W => oWg (∑ j, oWs j W)) := by
  intro W v hv
  have hle : ∀ i, (hs i v).length ≤ ∑ j, oWs j W := fun i =>
    le_trans (hh i W v hv).1 (Finset.single_le_sum (f := fun j => oWs j W)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨h1, h2⟩ := hg _ (fun i => hs i v) hle
  refine ⟨h1, ?_⟩
  rw [compC, eval_seq, eval_parL, List.map_ofFn]
  have : (fun C : Circuit => C.eval (inCode W v)) ∘
      (fun i => seq (Cs i W) (repad (oWs i W) (∑ j, oWs j W))) =
        fun i => padCode (∑ j, oWs j W) (hs i v) := by
    funext i
    simp only [Function.comp_apply, eval_seq]
    rw [(hh i W v hv).2, eval_repad (hh i W v hv).1 (hle i)]
  rw [this]
  exact h2

theorem size_compC_le {m : ℕ} (Cg : ℕ → Circuit) (Cs : Fin m → ℕ → Circuit)
    (oWs : Fin m → ℕ → ℕ) (W : ℕ) :
    (compC Cg Cs oWs W).size ≤
      ∑ i, ((Cs i W).size + 4 * ∑ j, oWs j W) + (Cg (∑ j, oWs j W)).size := by
  rw [compC]
  refine le_trans (size_seq_le _ _) (Nat.add_le_add_right ?_ _)
  rw [size_parL, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  have := size_seq_le (Cs i W) (repad (oWs i W) (∑ j, oWs j W))
  simp only [Function.comp_apply, size_repad] at this ⊢
  exact this

/-! ## Limited recursion on notation -/

/-- `n` consecutive input bits from position `o`. -/
def offS (o n : ℕ) : List Src := (List.range n).map fun r => .inp (o + r)

theorem eval_offS (o n : ℕ) (x : Word) :
    (sel (offS o n)).eval x = (List.range n).map fun r => x.getD (o + r) false :=
  eval_sel_range _ _ _

@[simp] theorem length_offS (o n : ℕ) : (offS o n).length = n := by simp [offS]

/-- Inputs of `h` at stage `j`, at width `W + A`: `x_{>j}`, the current value, the parameters.
The state is `padCode W x ++ inCode W v ++ padCode A F`. -/
def hinS (k W A j : ℕ) : List Src :=
  (List.range (2 * (W + A))).map (fun r =>
      if 2 * (j + 1) + r < 2 * W then .inp (2 * (j + 1) + r) else .lit false) ++
    (List.range (2 * (W + A))).map (fun r =>
      if r < 2 * A then .inp (2 * W * (k + 1) + r) else .lit false) ++
    (List.range (k * (2 * (W + A)))).map (fun r =>
      if r % (2 * (W + A)) < 2 * W then .inp (2 * W * (r / (2 * (W + A)) + 1) + r % (2 * (W + A)))
      else .lit false)

@[simp] theorem length_hinS (k W A j : ℕ) :
    (hinS k W A j).length = (k + 2) * (2 * (W + A)) := by
  simp [hinS]; ring

/-- The step at stage `j`: the new value, selected by the tag and the bit at position `j`. -/
def stepC (k : ℕ) (Ct Cf : Circuit) (oT oF W A j : ℕ) : Circuit :=
  seq (par (sel [.inp (2 * j)])
      (par (seq (par (sel [.inp (2 * j + 1)])
          (par (seq (sel (hinS k W A j)) (seq Ct (repad oT A)))
            (seq (sel (hinS k W A j)) (seq Cf (repad oF A)))))
        (mux (2 * A) (2 * A)))
      (sel (offS (2 * W * (k + 1)) (2 * A)))))
    (mux (2 * A) (2 * A))

/-- Stage `j`: pass the input along and update the value. -/
def stageC (k : ℕ) (Ct Cf : Circuit) (oT oF W A j : ℕ) : Circuit :=
  par (sel (offS 0 (2 * W * (k + 1)))) (stepC k Ct Cf oT oF W A j)

/-- The initial state: the input and `g(v)`. -/
def initC (k : ℕ) (Cg : Circuit) (oG W A : ℕ) : Circuit :=
  par (sel (offS 0 (2 * W * (k + 1))))
    (seq (sel (offS (2 * W) (k * (2 * W)))) (seq Cg (repad oG A)))

/-- Circuit for `f` defined by limited recursion on notation, at width `W`. -/
def lrnC (k : ℕ) (Cg Ct Cf : ℕ → Circuit) (oG oT oF oB : ℕ → ℕ) (W : ℕ) : Circuit :=
  seq (iterSeq (initC k (Cg W) (oG W) W (oB W))
      (fun t => stageC k (Ct (W + oB W)) (Cf (W + oB W)) (oT (W + oB W)) (oF (W + oB W)) W (oB W)
        (W - 1 - t)) W)
    (sel (offS (2 * W * (k + 1)) (2 * oB W)))

@[simp] theorem outputs_seq (C₁ C₂ : Circuit) :
    (seq C₁ C₂).outputs.length = C₂.outputs.length := by simp [seq]

theorem eval_mux_len {n : ℕ} (s : Bool) {a b : Word} (ha : a.length = n) (hb : b.length = n) :
    (mux n n).eval (s :: (a ++ b)) = if s then a else b := by
  subst ha; exact eval_mux_words s hb.symm

theorem compiles_lrn {k : ℕ} {g : (Fin k → Word) → Word} {h : Bool → (Fin (k + 2) → Word) → Word}
    {bnd : (Fin (k + 1) → Word) → Word} {f : (Fin (k + 1) → Word) → Word}
    {Cg Ct Cf Cb : ℕ → Circuit} {oG oT oF oB : ℕ → ℕ}
    (hg : Compiles g Cg oG) (hcf : Compiles (h false) Cf oF) (hct : Compiles (h true) Ct oT)
    (hcb : Compiles bnd Cb oB) (e0 : ∀ v, f (Fin.cons [] v) = g v)
    (e1 : ∀ (b : Bool) (x : Word) (v : Fin k → Word),
      f (Fin.cons (b :: x) v) = h b (Fin.cons x (Fin.cons (f (Fin.cons x v)) v)))
    (hbd : ∀ v, (f v).length ≤ (bnd v).length) :
    Compiles f (lrnC k Cg Ct Cf oG oT oF oB) oB := by
  intro W v hv
  obtain ⟨x, w, rfl⟩ : ∃ x w, v = (Fin.cons x w : Fin (k + 1) → Word) :=
    ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
  have hx : x.length ≤ W := by simpa using hv 0
  have hw : ∀ i, (w i).length ≤ W := fun i => by simpa using hv i.succ
  set A := oB W with hAdef
  have hfA : ∀ y : Word, y.length ≤ W → (f (Fin.cons y w)).length ≤ A := fun y hy =>
    le_trans (hbd _) (hcb W _ (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [hy, hw])).1
  refine ⟨hfA x hx, ?_⟩
  set X := inCode W (Fin.cons x w : Fin (k + 1) → Word) with hXdef
  have hX : X = padCode W x ++ inCode W w := inCode_cons W x w
  have hpx : (padCode W x).length = 2 * W := length_padCode hx
  have hiw : (inCode W w).length = k * (2 * W) := length_inCode hw
  have hXlen : X.length = 2 * W * (k + 1) := by rw [hX, List.length_append, hpx, hiw]; ring
  have hXlen2 : X.length = 2 * W + k * (2 * W) := by rw [hX, List.length_append, hpx, hiw]
  -- reading the state `X ++ G`
  have hS0 : ∀ (G : Word) i, i < 2 * W → (X ++ G).getD i false = (encodeIn x).getD i false :=
    fun G i hi => by
      rw [List.getD_append _ _ _ _ (by omega), hX, List.getD_append _ _ _ _ (by omega),
        getD_padCode]
  have hS1 : ∀ (G : Word) i, i < k * (2 * W) →
      (X ++ G).getD (2 * W + i) false = (inCode W w).getD i false := fun G i hi => by
    rw [List.getD_append _ _ _ _ (by omega), hX, List.getD_append_right _ _ _ _ (by omega), hpx,
      Nat.add_sub_cancel_left]
  have hS2 : ∀ (F : Word) r, (X ++ padCode A F).getD (2 * W * (k + 1) + r) false =
      (encodeIn F).getD r false := fun F r => by
    rw [List.getD_append_right _ _ _ _ (by omega), hXlen, Nat.add_sub_cancel_left, getD_padCode]
  have L1 : ∀ G : Word, (sel (offS 0 (2 * W * (k + 1)))).eval (X ++ G) = X := fun G => by
    rw [eval_offS]
    simp only [Nat.zero_add]
    exact map_getD_append_left hXlen
  have L2 : ∀ F : Word, F.length ≤ A →
      (sel (offS (2 * W * (k + 1)) (2 * A))).eval (X ++ padCode A F) = padCode A F :=
    fun F hF => by
      rw [eval_offS]
      apply eq_padCode (by simp) hF
      intro r hr
      rw [getD_map_range hr, hS2]
  have L3 : ∀ (j : ℕ) (F : Word), F.length ≤ A →
      (sel (hinS k W A j)).eval (X ++ padCode A F) =
        inCode (W + A) (Fin.cons (x.drop (j + 1)) (Fin.cons F w) : Fin (k + 2) → Word) := by
    intro j F hF
    rw [inCode_cons, inCode_cons, hinS, eval_sel, List.map_append, List.map_append,
      List.append_assoc, List.map_map, List.map_map, List.map_map]
    have hdx : (x.drop (j + 1)).length ≤ (W + A) := le_trans (by simp) (le_trans hx (by omega))
    congr 1
    · apply eq_padCode (by simp) hdx
      intro r hr
      rw [getD_map_range hr, getD_encodeIn_drop]
      simp only [Function.comp_apply]
      split_ifs with h1
      · exact hS0 _ _ h1
      · simp only [Src.val]; rw [getD_encodeIn_of_le (by omega)]
    congr 1
    · apply eq_padCode (by simp) (by omega)
      intro r hr
      rw [getD_map_range hr]
      simp only [Function.comp_apply]
      split_ifs with h1
      · exact hS2 _ _
      · simp only [Src.val]; rw [getD_encodeIn_of_le (by omega)]
    · have hwh : ∀ i, (w i).length ≤ (W + A) := fun i => le_trans (hw i) (by omega)
      apply eq_of_getD (by rw [length_inCode hwh]; simp)
      intro r' hr'
      simp only [List.length_map, List.length_range] at hr'
      have hWA0 : 0 < 2 * (W + A) := by
        rcases Nat.eq_zero_or_pos (2 * (W + A)) with h0 | h0
        · rw [h0, Nat.mul_zero] at hr'; omega
        · exact h0
      set b := r' / (2 * (W + A))
      set r := r' % (2 * (W + A))
      have hr : r < 2 * (W + A) := Nat.mod_lt _ hWA0
      have hb : b < k := by
        rw [Nat.div_lt_iff_lt_mul hWA0]; exact hr'
      have hdecomp : r' = 2 * (W + A) * b + r := (Nat.div_add_mod r' (2 * (W + A))).symm
      rw [getD_map_range hr', hdecomp, getD_inCode hwh ⟨b, hb⟩ hr, ← hdecomp]
      simp only [Function.comp_apply]
      split_ifs with h1
      · simp only [Src.val]
        have hkb : 2 * W * (b + 1) ≤ k * (2 * W) := by
          rw [Nat.mul_comm k]; exact Nat.mul_le_mul_left _ hb
        rw [show 2 * W * (b + 1) + r = 2 * W + (2 * W * b + r) by ring,
          hS1 _ _ (by rw [Nat.mul_add] at hkb; omega), getD_inCode hw ⟨b, hb⟩ h1]
      · simp only [Src.val]
        rw [getD_encodeIn_of_le (by have := hw ⟨b, hb⟩; omega)]
  -- one stage
  have hstage : ∀ j, j < W →
      (stageC k (Ct (W + A)) (Cf (W + A)) (oT (W + A)) (oF (W + A)) W A j).eval
      (X ++ padCode A (f (Fin.cons (x.drop (j + 1)) w))) =
        X ++ padCode A (f (Fin.cons (x.drop j) w)) := by
    intro j hj
    set F := f (Fin.cons (x.drop (j + 1)) w) with hFdef
    have hF : F.length ≤ A := hfA _ (le_trans (by simp) hx)
    have hin : ∀ i, ((Fin.cons (x.drop (j + 1)) (Fin.cons F w) : Fin (k + 2) → Word) i).length
        ≤ (W + A) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, List.length_drop]; omega
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_succ, Fin.cons_zero]; omega
        · simp only [Fin.cons_succ]; have := hw i; omega
    have hHT : ∀ (Cb' : Circuit) (o : ℕ),
        ((seq (sel (hinS k W A j)) (seq Cb' (repad o A))).eval (X ++ padCode A F)).length
          = 2 * A := fun _ _ => by simp
    rw [stageC, eval_par, L1, stepC, eval_seq, eval_par, eval_par, eval_seq, eval_par, eval_par,
      L2 F hF, eval_sel, eval_sel]
    simp only [List.map_cons, List.map_nil, Src.val, List.singleton_append]
    rw [eval_mux_len _ (hHT _ _) (hHT _ _), eval_mux_len _ (by split_ifs <;> simp)
      (length_padCode hF)]
    rw [hS0 _ _ (by omega), hS0 _ _ (by omega), getD_encodeIn_even, getD_encodeIn_odd]
    congr 1
    by_cases hjx : j < x.length
    · have hdrop : x.drop j = x[j] :: x.drop (j + 1) := List.drop_eq_getElem_cons hjx
      rw [hdrop, e1, List.getD_eq_getElem _ _ hjx]
      simp only [hjx, decide_true, if_true]
      cases hb : x[j]
      · simp only [Bool.false_eq_true, if_false, eval_seq]
        rw [L3 j F hF, (hcf (W + A) _ hin).2, eval_repad (hcf (W + A) _ hin).1]
        rw [← hb, ← e1, ← hdrop]; exact hfA _ (le_trans (by simp) hx)
      · simp only [if_true, eval_seq]
        rw [L3 j F hF, (hct (W + A) _ hin).2, eval_repad (hct (W + A) _ hin).1]
        rw [← hb, ← e1, ← hdrop]; exact hfA _ (le_trans (by simp) hx)
    · simp only [hjx, decide_false, Bool.false_eq_true, if_false]
      rw [hFdef]
      simp only [List.drop_eq_nil_of_le (show x.length ≤ j + 1 by omega),
        List.drop_eq_nil_of_le (show x.length ≤ j by omega)]
  -- the chain
  have hchain : ∀ t, t ≤ W →
      (iterSeq (initC k (Cg W) (oG W) W A)
        (fun t => stageC k (Ct (W + A)) (Cf (W + A)) (oT (W + A)) (oF (W + A)) W A (W - 1 - t))
          t).eval X =
        X ++ padCode A (f (Fin.cons (x.drop (W - t)) w)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero, List.drop_eq_nil_of_le hx, e0, iterSeq, initC, eval_par,
        ← List.append_nil X, L1, List.append_nil, eval_seq, eval_seq]
      have hv' : (sel (offS (2 * W) (k * (2 * W)))).eval X = inCode W w := by
        rw [eval_offS]
        apply eq_of_getD (by simp [hiw])
        intro r hr
        simp only [List.length_map, List.length_range] at hr
        rw [getD_map_range hr, ← List.append_nil X, hS1 _ _ hr]
      have hgA : (g w).length ≤ A := by rw [← e0]; exact hfA [] (by simp)
      rw [hv', (hg W w hw).2, eval_repad (hg W w hw).1 hgA]
    | succ t ih =>
      intro ht
      rw [eval_iterSeq_succ, ih (by omega)]
      have e2 : W - t = (W - 1 - t) + 1 := by omega
      have e3 : W - (t + 1) = W - 1 - t := by omega
      rw [e2, e3]
      exact hstage _ (by omega)
  rw [lrnC, eval_seq, hchain W le_rfl, Nat.sub_self, List.drop_zero]
  exact L2 _ (hfA x hx)

theorem size_stepC_le (k : ℕ) (Ct Cf : Circuit) (oT oF W A j : ℕ) :
    (stepC k Ct Cf oT oF W A j).size ≤
      4 + 8 * ((k + 2) * (W + A)) + Ct.size + Cf.size + 44 * A := by
  have hH : ∀ (C : Circuit) (o : ℕ), (seq (sel (hinS k W A j)) (seq C (repad o A))).size ≤
      2 * ((k + 2) * (2 * (W + A))) + (C.size + 4 * A) := by
    intro C o
    have h1 := size_seq_le (sel (hinS k W A j)) (seq C (repad o A))
    have h2 := size_seq_le C (repad o A)
    simp only [size_sel, length_hinS, size_repad] at h1 h2
    omega
  have hR := size_seq_le (par (sel [.inp (2 * j + 1)])
      (par (seq (sel (hinS k W A j)) (seq Ct (repad oT A)))
        (seq (sel (hinS k W A j)) (seq Cf (repad oF A))))) (mux (2 * A) (2 * A))
  have hS := size_seq_le (par (sel [.inp (2 * j)])
      (par (seq (par (sel [.inp (2 * j + 1)])
          (par (seq (sel (hinS k W A j)) (seq Ct (repad oT A)))
            (seq (sel (hinS k W A j)) (seq Cf (repad oF A)))))
        (mux (2 * A) (2 * A)))
      (sel (offS (2 * W * (k + 1)) (2 * A))))) (mux (2 * A) (2 * A))
  have h1 := hH Ct oT
  have h2 := hH Cf oF
  rw [stepC]
  simp only [size_par, size_sel, size_mux, length_offS, List.length_cons, List.length_nil]
    at hR hS ⊢
  nlinarith

theorem size_lrnC_le (k : ℕ) (Cg Ct Cf : ℕ → Circuit) (oG oT oF oB : ℕ → ℕ) (W : ℕ) :
    (lrnC k Cg Ct Cf oG oT oF oB W).size ≤
      4 * (W * (k + 1)) + 4 * (k * W) + (Cg W).size + 4 * oB W +
        W * (4 * (W * (k + 1)) + 4 + 8 * ((k + 2) * (W + oB W)) + (Ct (W + oB W)).size +
          (Cf (W + oB W)).size + 44 * oB W) + 4 * oB W := by
  rw [lrnC]
  refine le_trans (size_seq_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (size_iterSeq_le _ _ _) _) ?_
  have hI : (initC k (Cg W) (oG W) W (oB W)).size ≤
      4 * (W * (k + 1)) + 4 * (k * W) + (Cg W).size + 4 * oB W := by
    rw [initC, size_par]
    have h1 := size_seq_le (sel (offS (2 * W) (k * (2 * W)))) (seq (Cg W) (repad (oG W) (oB W)))
    have h2 := size_seq_le (Cg W) (repad (oG W) (oB W))
    simp only [size_sel, length_offS, size_repad] at h1 h2 ⊢
    nlinarith
  have hSt : ∀ t ∈ Finset.range W, (stageC k (Ct (W + oB W)) (Cf (W + oB W)) (oT (W + oB W))
      (oF (W + oB W)) W (oB W) (W - 1 - t)).size ≤
      4 * (W * (k + 1)) + 4 + 8 * ((k + 2) * (W + oB W)) + (Ct (W + oB W)).size +
          (Cf (W + oB W)).size + 44 * oB W := by
    intro t _
    rw [stageC, size_par, size_sel, length_offS]
    have := size_stepC_le k (Ct (W + oB W)) (Cf (W + oB W)) (oT (W + oB W)) (oF (W + oB W)) W
      (oB W) (W - 1 - t)
    nlinarith
  have hsum := Finset.sum_le_sum hSt
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  simp only [size_sel, length_offS]
  omega

/-! ## The compiler -/

/-- **The compiler.** Every FP function has a family of circuits of polynomial size that compute
it on padded codes of any width. -/
theorem compile {k : ℕ} {g : (Fin k → Word) → Word} (hg : FP k g) :
    ∃ (C : ℕ → Circuit) (oW : ℕ → ℕ), Compiles g C oW ∧ PolyB (fun W => (C W).size) := by
  induction hg with
  | nil => exact ⟨_, _, compiles_nil, PolyB.of_le (PolyB.const 0) (fun W => by simp [size])⟩
  | cons b =>
    exact ⟨_, _, compiles_cons b, PolyB.of_le (PolyB.mul (PolyB.const 2)
      (PolyB.add (PolyB.const 2) (PolyB.mul (PolyB.const 2) PolyB.id))) (fun W => by simp)⟩
  | proj i =>
    exact ⟨_, _, compiles_proj i, PolyB.of_le (PolyB.mul (PolyB.const 2)
      (PolyB.mul (PolyB.const 2) PolyB.id)) (fun W => by simp)⟩
  | smash =>
    refine ⟨_, _, compiles_smash, PolyB.of_le ?_ size_smashC_le⟩
    have h2 := PolyB.mul (PolyB.const 2) (PolyB.mul (PolyB.const 2) PolyB.id)
    exact PolyB.mul (PolyB.mul PolyB.id PolyB.id) (PolyB.add h2 (PolyB.add (PolyB.add
      (PolyB.mul (PolyB.const 2) (PolyB.add (PolyB.mul (PolyB.const 2) PolyB.id) (PolyB.const 1)))
      (PolyB.mul PolyB.id (PolyB.add h2 (PolyB.const 9)))) (PolyB.const 4)))
  | comp _ _ ihg ihs =>
    obtain ⟨Cg, oWg, hcg, hsg⟩ := ihg
    choose Cs oWs hcs hss using ihs
    refine ⟨compC Cg Cs oWs, _, compiles_comp hcg hcs, PolyB.of_le ?_ (size_compC_le Cg Cs oWs)⟩
    have hoW : ∀ i, PolyB (oWs i) := fun i =>
      PolyB.of_le (hss i) (fun W => by have := (hcs i).oW_le W; omega)
    have hW' : PolyB (fun W => ∑ j, oWs j W) := PolyB.sum hoW
    exact PolyB.add (PolyB.sum fun i => PolyB.add (hss i) (PolyB.mul (PolyB.const 4) hW'))
      (PolyB.comp hsg hW')
  | @lrn kk _ _ _ f _ _ _ _ e0 e1 hbd ihg ih0 ih1 ihb =>
    obtain ⟨Cg, oG, hcg, hsg⟩ := ihg
    obtain ⟨Cf, oF, hcf, hsf⟩ := ih0
    obtain ⟨Ct, oT, hct, hst⟩ := ih1
    obtain ⟨Cb, oB, hcb, hsb⟩ := ihb
    refine ⟨_, _, compiles_lrn hcg hcf hct hcb e0 e1 hbd,
      PolyB.of_le ?_ (size_lrnC_le _ _ _ _ _ _ _ _)⟩
    have hB : PolyB oB := PolyB.of_le hsb (fun W => by have := hcb.oW_le W; omega)
    have hWB : PolyB (fun W => W + oB W) := PolyB.add PolyB.id hB
    have hk1 : PolyB (fun W => 4 * (W * (kk + 1))) :=
      PolyB.mul (PolyB.const 4) (PolyB.mul PolyB.id (PolyB.const (kk + 1)))
    have hX := PolyB.mul PolyB.id (PolyB.add (PolyB.add (PolyB.add (PolyB.add (PolyB.add hk1
        (PolyB.const 4)) (PolyB.mul (PolyB.const 8) (PolyB.mul (PolyB.const (kk + 2)) hWB)))
        (PolyB.comp hst hWB)) (PolyB.comp hsf hWB)) (PolyB.mul (PolyB.const 44) hB))
    exact PolyB.add (PolyB.add (PolyB.add (PolyB.add (PolyB.add hk1
      (PolyB.mul (PolyB.const 4) (PolyB.mul (PolyB.const kk) PolyB.id))) hsg)
      (PolyB.mul (PolyB.const 4) hB)) hX) (PolyB.mul (PolyB.const 4) hB)

/-! ## Predicates at fixed input lengths -/

/-- Lay out `x ++ r` (with `|x| = N`, `|r| = M`) as `padCode W x ++ padCode W r`, `W = N + M`. -/
def pairSel (N M : ℕ) : List Src :=
  (List.range (2 * (N + M))).map (fun r =>
      if r % 2 = 0 then .lit (decide (r / 2 < N))
      else if r / 2 < N then .inp (r / 2) else .lit false) ++
    (List.range (2 * (N + M))).map (fun r =>
      if r % 2 = 0 then .lit (decide (r / 2 < M))
      else if r / 2 < M then .inp (N + r / 2) else .lit false)

theorem eval_pairSel {x r : Word} :
    (sel (pairSel x.length r.length)).eval (x ++ r) =
      padCode (x.length + r.length) x ++ padCode (x.length + r.length) r := by
  rw [pairSel, eval_sel, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply eq_padCode (by simp) (by omega)
    intro i hi
    rw [getD_map_range hi]
    obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ i = 2 * j + c :=
      ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 2).symm⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [Nat.add_zero, Nat.mul_mod_right, if_true, Function.comp_apply,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), getD_encodeIn_even, Src.val]
    · have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      simp only [Function.comp_apply, e1, e2, one_ne_zero, if_false, getD_encodeIn_odd]
      split_ifs with h
      · simp only [Src.val]; rw [List.getD_append _ _ _ _ h]
      · simp only [Src.val]; rw [List.getD_eq_default _ _ (by omega)]
  · apply eq_padCode (by simp) (by omega)
    intro i hi
    rw [getD_map_range hi]
    obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ i = 2 * j + c :=
      ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 2).symm⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [Nat.add_zero, Nat.mul_mod_right, if_true, Function.comp_apply,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), getD_encodeIn_even, Src.val]
    · have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      simp only [Function.comp_apply, e1, e2, one_ne_zero, if_false, getD_encodeIn_odd]
      split_ifs with h
      · simp only [Src.val]
        rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      · simp only [Src.val]; rw [List.getD_eq_default _ _ (by omega)]

@[simp] theorem length_pairSel (N M : ℕ) : (pairSel N M).length = 4 * (N + M) := by
  simp [pairSel]; ring

/-- `[x₀ ∧ x₁ ∧ ¬x₂]`: on a padded code of `z`, it outputs `[true]` iff `z = [true]`. -/
def isOneC : Circuit := ⟨[.inp 0, .inp 1, .inp 2, .not 2, .and 0 1, .and 4 3], [5]⟩

theorem eval_isOneC (A : ℕ) (z : Word) :
    isOneC.eval (padCode A z) = [true] ↔ z = [true] := by
  have : isOneC.eval (padCode A z) = [(encodeIn z).getD 0 false && (encodeIn z).getD 1 false &&
      !(encodeIn z).getD 2 false] := by
    simp only [isOneC, eval, wires, List.foldl_cons, List.foldl_nil, Gate.eval, List.map_cons,
      List.map_nil, getD_padCode]
    simp [Bool.and_assoc]
  rw [this]
  rcases z with _ | ⟨b, _ | ⟨c, z⟩⟩ <;> simp [encodeIn]

theorem size_isOneC : isOneC.size = 7 := rfl

end Circuit

end OwfProvability
