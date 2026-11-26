/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Circuit
import Mathlib.Data.List.GetD

/-!
# Circuit combinators

Sequential composition (`Circuit.seq`: the second circuit reads the outputs of the first),
parallel composition (`Circuit.par`: both read the same input, outputs are concatenated), input
wiring, constants, and a multiplexer, with their bit semantics and sizes. These are the first
layer of the compiler from Cobham derivations to circuits (`OwfProvability.CircuitCompile`).
-/

namespace OwfProvability

namespace Circuit

theorem length_foldl_wires (x : Word) : ∀ (gs : List Gate) (acc : List Bool),
    (gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
    rw [List.foldl_cons, length_foldl_wires x gs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

@[simp] theorem length_wires (C : Circuit) (x : Word) : (C.wires x).length = C.gates.length := by
  simp [wires, length_foldl_wires]

/-! ## Sequential composition -/

/-- A gate of the second circuit, rewired to read the first circuit's outputs as its input and to
refer to its own wires after the first circuit's gates. -/
def relabel (C₁ : Circuit) : Gate → Gate
  | .inp i => match C₁.outputs[i]? with
    | some o => if o < C₁.gates.length then .or o o else .const false
    | none => .const false
  | .const b => .const b
  | .not a => .not (a + C₁.gates.length)
  | .and a b => .and (a + C₁.gates.length) (b + C₁.gates.length)
  | .or a b => .or (a + C₁.gates.length) (b + C₁.gates.length)

theorem getD_wires_append (C₁ : Circuit) (x : Word) (vals : List Bool) (a : ℕ) :
    (C₁.wires x ++ vals).getD (a + C₁.gates.length) false = vals.getD a false := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem eval_relabel (C₁ : Circuit) (x : Word) (vals : List Bool) (g : Gate) :
    (relabel C₁ g).eval x (C₁.wires x ++ vals) = g.eval (C₁.eval x) vals := by
  cases g with
  | inp i =>
    simp only [relabel, Gate.eval, eval]
    cases h : C₁.outputs[i]? with
    | none =>
      have hi : C₁.outputs.length ≤ i := by simpa using h
      simp [h]
    | some o =>
      have hi : i < C₁.outputs.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h
      have ho : C₁.outputs[i] = o := by simpa [List.getElem?_eq_getElem hi] using h
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.getD_some, ho]
      split_ifs with hlt
      · simp only [Bool.or_self]
        rw [List.getD_append _ _ _ _ (by simpa using hlt)]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
  | const b => rfl
  | «not» a => simp only [relabel, Gate.eval, getD_wires_append]
  | and a b => simp only [relabel, Gate.eval, getD_wires_append]
  | or a b => simp only [relabel, Gate.eval, getD_wires_append]

theorem foldl_relabel (C₁ : Circuit) (x : Word) : ∀ (gs : List Gate) (acc : List Bool),
    (gs.map (relabel C₁)).foldl (fun vals g => vals ++ [g.eval x vals]) (C₁.wires x ++ acc) =
      C₁.wires x ++ gs.foldl (fun vals g => vals ++ [g.eval (C₁.eval x) vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
    simp only [List.map_cons, List.foldl_cons, eval_relabel, List.append_assoc]
    exact foldl_relabel C₁ x gs _

/-- **Sequential composition**: `C₂` reads the outputs of `C₁`. -/
def seq (C₁ C₂ : Circuit) : Circuit :=
  ⟨C₁.gates ++ C₂.gates.map (relabel C₁), C₂.outputs.map (· + C₁.gates.length)⟩

theorem wires_seq (C₁ C₂ : Circuit) (x : Word) :
    (seq C₁ C₂).wires x = C₁.wires x ++ C₂.wires (C₁.eval x) := by
  have := foldl_relabel C₁ x C₂.gates []
  simp only [List.append_nil] at this
  simp only [wires, seq, List.foldl_append] at this ⊢
  exact this

theorem eval_seq (C₁ C₂ : Circuit) (x : Word) : (seq C₁ C₂).eval x = C₂.eval (C₁.eval x) := by
  simp only [eval]
  rw [wires_seq]
  simp only [seq, List.map_map]
  congr 1
  funext o
  simp only [Function.comp_apply]
  exact getD_wires_append C₁ x _ o

theorem size_seq (C₁ C₂ : Circuit) : (seq C₁ C₂).size = C₁.gates.length + C₂.size := by
  simp [seq, size]; omega

/-! ## Parallel composition -/

/-- Shift the wire references of a gate by `n` (inputs are unchanged). -/
def shiftW (n : ℕ) : Gate → Gate
  | .inp i => .inp i
  | .const b => .const b
  | .not a => .not (a + n)
  | .and a b => .and (a + n) (b + n)
  | .or a b => .or (a + n) (b + n)

theorem eval_shiftW (C₁ : Circuit) (x : Word) (vals : List Bool) (g : Gate) :
    (shiftW C₁.gates.length g).eval x (C₁.wires x ++ vals) = g.eval x vals := by
  cases g <;> simp only [shiftW, Gate.eval, getD_wires_append]

theorem foldl_shiftW (C₁ : Circuit) (x : Word) : ∀ (gs : List Gate) (acc : List Bool),
    (gs.map (shiftW C₁.gates.length)).foldl (fun vals g => vals ++ [g.eval x vals])
      (C₁.wires x ++ acc) =
      C₁.wires x ++ gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
    simp only [List.map_cons, List.foldl_cons, eval_shiftW, List.append_assoc]
    exact foldl_shiftW C₁ x gs _

/-- **Parallel composition**: both circuits read the same input; outputs are concatenated. An
output of `C₁` naming a missing wire is redirected past all wires, so it still reads `false`. -/
def par (C₁ C₂ : Circuit) : Circuit :=
  ⟨C₁.gates ++ C₂.gates.map (shiftW C₁.gates.length),
    C₁.outputs.map (fun o => if o < C₁.gates.length then o
      else C₁.gates.length + C₂.gates.length) ++ C₂.outputs.map (· + C₁.gates.length)⟩

theorem wires_par (C₁ C₂ : Circuit) (x : Word) :
    (par C₁ C₂).wires x = C₁.wires x ++ C₂.wires x := by
  have := foldl_shiftW C₁ x C₂.gates []
  simp only [List.append_nil] at this
  simp only [wires, par, List.foldl_append] at this ⊢
  exact this

theorem eval_par (C₁ C₂ : Circuit) (x : Word) : (par C₁ C₂).eval x = C₁.eval x ++ C₂.eval x := by
  simp only [eval]
  rw [wires_par]
  simp only [par, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro o ho
    by_cases h : o < C₁.gates.length
    · simp only [Function.comp_apply, if_pos h]
      rw [List.getD_append _ _ _ _ (by simpa using h)]
    · simp only [Function.comp_apply, if_neg h]
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  · congr 1
    funext o
    simp only [Function.comp_apply]
    exact getD_wires_append C₁ x _ o

theorem size_par (C₁ C₂ : Circuit) : (par C₁ C₂).size = C₁.size + C₂.size := by
  simp [par, size]; omega

/-! ## Wiring, constants and a multiplexer -/

theorem wires_inputs (x : Word) : ∀ (ins : List ℕ) (acc : List Bool),
    (ins.map Gate.inp).foldl (fun vals g => vals ++ [g.eval x vals]) acc =
      acc ++ ins.map (fun i => x.getD i false)
  | [], acc => by simp
  | i :: ins, acc => by
    rw [List.map_cons, List.foldl_cons, wires_inputs x ins]
    simp [Gate.eval]

theorem map_getD_range (l : List Bool) :
    (List.range l.length).map (fun i => l.getD i false) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Copy the input bits at the given positions (missing positions read `false`). -/
def wiring (ins : List ℕ) : Circuit := ⟨ins.map Gate.inp, List.range ins.length⟩

theorem eval_wiring (ins : List ℕ) (x : Word) :
    (wiring ins).eval x = ins.map (fun i => x.getD i false) := by
  have hw : (wiring ins).wires x = ins.map (fun i => x.getD i false) := by
    simpa [wires, wiring] using wires_inputs x ins []
  simp only [eval]
  rw [hw]
  have := map_getD_range (ins.map (fun i => x.getD i false))
  rw [List.length_map] at this
  exact this

theorem size_wiring (ins : List ℕ) : (wiring ins).size = 2 * ins.length := by
  simp [wiring, size]; omega

theorem wires_consts (x : Word) : ∀ (w : Word) (acc : List Bool),
    (w.map Gate.const).foldl (fun vals g => vals ++ [g.eval x vals]) acc = acc ++ w
  | [], acc => by simp
  | b :: w, acc => by
    rw [List.map_cons, List.foldl_cons, wires_consts x w]
    simp [Gate.eval]

/-- A constant word. -/
def constC (w : Word) : Circuit := ⟨w.map Gate.const, List.range w.length⟩

theorem eval_constC (w x : Word) : (constC w).eval x = w := by
  have hw : (constC w).wires x = w := by simpa [wires, constC] using wires_consts x w []
  simp only [eval]
  rw [hw]
  exact map_getD_range w

theorem size_constC (w : Word) : (constC w).size = 2 * w.length := by
  simp [constC, size]; omega

/-- One multiplexer bit: reads input `0` (select), `1 + i` and `1 + n + i`. -/
def mux1 (n i : ℕ) : Circuit :=
  ⟨[.inp 0, .inp (1 + i), .inp (1 + n + i), .not 0, .and 0 1, .and 3 2, .or 4 5], [6]⟩

theorem eval_mux1 (n i : ℕ) (x : Word) :
    (mux1 n i).eval x =
      [if x.getD 0 false then x.getD (1 + i) false else x.getD (1 + n + i) false] := by
  simp only [eval, wires, mux1, List.foldl_cons, List.foldl_nil, Gate.eval, List.map_cons,
    List.map_nil]
  cases x.getD 0 false <;> simp

/-- **Multiplexer** on words of length `n`: on input `s · a · b` it outputs `a` if `s`, else `b`
(bit `i` of the output is bit `i` of `a` or `b`). -/
def mux (n : ℕ) : ℕ → Circuit
  | 0 => ⟨[], []⟩
  | i + 1 => par (mux n i) (mux1 n i)

theorem eval_mux (n : ℕ) (x : Word) : ∀ i, (mux n i).eval x = (List.range i).map (fun j =>
    if x.getD 0 false then x.getD (1 + j) false else x.getD (1 + n + j) false)
  | 0 => by simp [mux, eval]
  | i + 1 => by rw [mux, eval_par, eval_mux n x i, eval_mux1, List.range_succ, List.map_append]; rfl

theorem size_mux (n : ℕ) : ∀ i, (mux n i).size = 8 * i
  | 0 => rfl
  | i + 1 => by rw [mux, size_par, size_mux n i]; simp [mux1, size]; ring

/-- The multiplexer on words of equal length `n`. -/
theorem eval_mux_words (s : Bool) {a b : Word} (ha : a.length = b.length) :
    (mux a.length a.length).eval (s :: (a ++ b)) = if s then a else b := by
  rw [eval_mux]
  apply List.ext_getElem (by split_ifs <;> simp [ha])
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  have hb : j < b.length := ha ▸ h1
  have e1 : (s :: (a ++ b)).getD (1 + j) false = a[j] := by
    rw [Nat.add_comm, List.getD_cons_succ, List.getD_append _ _ _ _ h1, List.getD_eq_getElem]
  have e2 : (s :: (a ++ b)).getD (1 + a.length + j) false = b[j] := by
    rw [show 1 + a.length + j = (a.length + j) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem]
  simp only [List.getElem_map, List.getElem_range, List.getD_cons_zero, e1, e2]
  cases s <;> simp

/-! ## Padded pair codes -/

/-- The pair code of `y` padded with zeros to `2L` bits (for `|y| ≤ L`). Compiled circuits
represent a word of length at most `L` on `2L` wires this way. -/
def padCode (L : ℕ) (y : Word) : Word := encodeIn y ++ List.replicate (2 * (L - y.length)) false

theorem length_encodeIn (y : Word) : (encodeIn y).length = 2 * y.length := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [encodeIn] at ih ⊢; omega

theorem length_padCode {L : ℕ} {y : Word} (h : y.length ≤ L) : (padCode L y).length = 2 * L := by
  simp [padCode, length_encodeIn]; omega

theorem decodePairs_encodeIn_append_zeros (y : Word) (k : ℕ) :
    decodePairs (encodeIn y ++ List.replicate k false) = y := by
  induction y with
  | nil => cases k <;> simp [encodeIn, decodePairs, List.replicate_succ]
  | cons b y ih => simpa [encodeIn, decodePairs] using ih

theorem decodePairs_padCode (L : ℕ) (y : Word) : decodePairs (padCode L y) = y :=
  decodePairs_encodeIn_append_zeros y _

theorem foldl_wires_congr {x x' : Word} (h : ∀ i, x.getD i false = x'.getD i false) :
    ∀ (gs : List Gate) (acc : List Bool),
      gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc =
        gs.foldl (fun vals g => vals ++ [g.eval x' vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
    have : g.eval x acc = g.eval x' acc := by cases g <;> simp only [Gate.eval, h]
    rw [List.foldl_cons, List.foldl_cons, this, foldl_wires_congr h gs]

/-- A circuit reads its input only through `getD _ false`. -/
theorem eval_congr {x x' : Word} (h : ∀ i, x.getD i false = x'.getD i false) (C : Circuit) :
    C.eval x = C.eval x' := by
  simp only [eval, wires, foldl_wires_congr h]

theorem getD_append_replicate_false (x : Word) (k i : ℕ) :
    (x ++ List.replicate k false).getD i false = x.getD i false := by
  by_cases hi : i < x.length
  · rw [List.getD_append _ _ _ _ hi]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate,
      List.getElem?_eq_none (by omega : x.length ≤ i)]
    split_ifs <;> rfl

/-- Missing input wires read `false`, so a circuit sees `encodeIn y` exactly as the padded code;
hence a circuit that maps padded codes to padded codes computes its function under `run`. -/
theorem run_of_eval_padCode {C : Circuit} {L M : ℕ} {y z : Word}
    (h : C.eval (padCode L y) = padCode M z) : C.run y = z := by
  rw [run, eval_congr (fun i => (getD_append_replicate_false (encodeIn y) _ i).symm) C]
  change decodePairs (C.eval (padCode L y)) = z
  rw [h, decodePairs_padCode]

end Circuit

end OwfProvability
