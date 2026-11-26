/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.FP

/-!
# Boolean circuits

A circuit is a straight-line program over `{¬, ∧, ∨}` with input and constant gates, plus a list
of output wires. Gate `g` may read only wires created before it; a reference to a missing wire or
input bit reads `false`, which makes evaluation total. The size counts gates and outputs, so a
circuit of size `s` has at most `s` output bits.

Circuits enter the development in two places: as the non-uniform inverters (and counting
certificates) quantified in the sentence `InvAvg` (`OwfProvability.Sentence`), and as the
distinguishers that a pseudorandom generator must fool (`OwfProvability.Hypotheses`).

Two semantics: `Circuit.eval` maps input bits to output bits (fixed output length; used for
one-bit distinguishers), and `Circuit.run` computes a function on words of any length via the pair
codes `encodeIn` / `decodePairs` (used for inverters and certificate maps, whose input and output
lengths can vary).

Inside first-order sentences a circuit is a word; `Circuit.decode` is total (every word denotes
some circuit), so quantifying over words is quantifying over circuits.
-/

namespace OwfProvability

/-- Gates. Indices refer to earlier wires (or, for `inp`, to input bits). -/
inductive Gate
  | inp (i : ℕ)
  | const (b : Bool)
  | not (a : ℕ)
  | and (a b : ℕ)
  | or (a b : ℕ)
  deriving DecidableEq

/-- Value of a gate, given the input and the values of the earlier wires. -/
def Gate.eval (x : Word) (vals : List Bool) : Gate → Bool
  | .inp i => x.getD i false
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

/-- Straight-line Boolean circuits with multiple outputs. -/
structure Circuit where
  gates : List Gate
  outputs : List ℕ
  deriving DecidableEq

namespace Circuit

/-- Size: number of gates plus number of outputs. -/
def size (C : Circuit) : ℕ := C.gates.length + C.outputs.length

/-- Values of all wires on input `x`. -/
def wires (C : Circuit) (x : Word) : List Bool :=
  C.gates.foldl (fun vals g => vals ++ [g.eval x vals]) []

/-- Output of `C` on input `x`. -/
def eval (C : Circuit) (x : Word) : Word :=
  C.outputs.map fun i => (C.wires x).getD i false

theorem length_eval_le_size (C : Circuit) (x : Word) : (C.eval x).length ≤ C.size := by
  simp [eval, size]

/-- Input code for variable-length inputs: bit `b ↦ 1b`. Missing wires read `0`, so the circuit
sees `00` after the last bit and can tell where the input ends. -/
def encodeIn (y : Word) : Word := y.flatMap fun b => [true, b]

/-- Output decoding: read pairs `1b` up to the first pair starting with `0` (or the end). -/
def decodePairs : Word → Word
  | true :: b :: rest => b :: decodePairs rest
  | _ => []

/-- **Word semantics of a circuit**: inputs and outputs of any length, through the pair codes.
This is how circuits compute functions `{0,1}* → {0,1}*` with variable input and output lengths.
The size bounds the input bits the circuit can read and its output length. -/
def run (C : Circuit) (y : Word) : Word := decodePairs (C.eval (encodeIn y))

end Circuit

/-- Code of a gate: a packed tuple `[tag, arg₁, arg₂]`. -/
def Gate.code : Gate → Word
  | .inp i => encList [natBin 0, natBin i]
  | .const b => encList [natBin 1, [b]]
  | .not a => encList [natBin 2, natBin a]
  | .and a b => encList [natBin 3, natBin a, natBin b]
  | .or a b => encList [natBin 4, natBin a, natBin b]

/-- Total decoder for gates. -/
def Gate.decode (w : Word) : Gate :=
  match ofBin (field w 0) with
  | 0 => .inp (ofBin (field w 1))
  | 1 => .const ((field w 1).headD false)
  | 2 => .not (ofBin (field w 1))
  | 3 => .and (ofBin (field w 1)) (ofBin (field w 2))
  | _ => .or (ofBin (field w 1)) (ofBin (field w 2))

/-- Code of a circuit. -/
def Circuit.code (C : Circuit) : Word :=
  encList [encList (C.gates.map Gate.code), encList (C.outputs.map natBin)]

/-- Total decoder for circuits: every word denotes a circuit. -/
def Circuit.decode (w : Word) : Circuit where
  gates := (decList (field w 0)).map Gate.decode
  outputs := (decList (field w 1)).map ofBin

end OwfProvability
