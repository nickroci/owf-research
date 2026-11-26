/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size

/-!
# Bit strings, uniform sample spaces, and self-delimiting codes

The universe of discourse of the whole development is `Word := List Bool`, the set `{0,1}*` of
finite bit strings. This file provides

* `words n`, the finite set `{0,1}ⁿ` (with `card_words : (words n).card = 2 ^ n`), over which all
  probabilities are taken;
* `unary n = 1ⁿ`, the input-length convention of the Log scale;
* little-endian binary numerals `ofBin` / `fixBin`;
* a self-delimiting code `encList` / `decList` for tuples of words (bit `b ↦ 1b`, end of word
  `↦ 00`), used to pack several objects into one first-order variable.
-/

namespace OwfProvability

/-- Finite bit strings. -/
abbrev Word := List Bool

/-- The words of length `n`, i.e. `{0,1}ⁿ`, as a `Finset`. -/
def words (n : ℕ) : Finset Word :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

theorem mem_words {n : ℕ} {x : Word} : x ∈ words n ↔ x.length = n := by
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => x.get i, Finset.mem_univ _, List.ofFn_get x⟩

theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `1ⁿ`: the unary code of a length. -/
def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

/-- Bitwise exclusive or (truncated to the shorter argument). -/
def xorW (x y : Word) : Word := List.zipWith Bool.xor x y

/-- Little-endian binary value of a word. -/
def ofBin : Word → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * ofBin w

/-- The low `L` bits of `m`, little-endian, as a word of length exactly `L`. -/
def fixBin : ℕ → ℕ → Word
  | 0, _ => []
  | L + 1, m => (m % 2 == 1) :: fixBin L (m / 2)

@[simp] theorem length_fixBin (L m : ℕ) : (fixBin L m).length = L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => simp [fixBin, ih]

theorem ofBin_fixBin (L m : ℕ) : ofBin (fixBin L m) = m % 2 ^ L := by
  induction L generalizing m with
  | zero => simp [fixBin, ofBin, Nat.mod_one]
  | succ L ih =>
    simp only [fixBin, ofBin, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

theorem fixBin_ofBin : ∀ (w : Word), fixBin w.length (ofBin w) = w
  | [] => rfl
  | b :: w => by
    simp only [List.length_cons, fixBin, ofBin]
    have h2 : ((if b then 1 else 0) + 2 * ofBin w) / 2 = ofBin w := by
      cases b <;> simp; omega
    rw [h2, fixBin_ofBin w]
    cases b <;> simp

theorem fixBin_injOn {L m m' : ℕ} (hm : m < 2 ^ L) (hm' : m' < 2 ^ L)
    (h : fixBin L m = fixBin L m') : m = m' := by
  have := congrArg ofBin h
  rwa [ofBin_fixBin, ofBin_fixBin, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at this

/-- Binary numeral of `m` with no leading zeros. -/
def natBin (m : ℕ) : Word := fixBin (Nat.size m) m

/-- One bit of the self-delimiting code. -/
def bitPair (b : Bool) : Word := [true, b]

/-- Self-delimiting code of one word: `b ↦ 1b`, terminated by `00`. -/
def encWord (w : Word) : Word := w.flatMap bitPair ++ [false, false]

/-- Self-delimiting code of a list of words. -/
def encList (ws : List Word) : Word := (ws.map encWord).flatten

/-- Total parser for `encList`; an incomplete trailing word is dropped. The first argument is
the current word, reversed. -/
def decListAux : Word → Word → List Word
  | acc, true :: b :: rest => decListAux (b :: acc) rest
  | acc, false :: _ :: rest => acc.reverse :: decListAux [] rest
  | _, _ => []

/-- Decode a list of words (total; inverse of `encList` on its image, see `decList_encList`). -/
def decList (w : Word) : List Word := decListAux [] w

/-- The `i`-th component of a packed tuple (`[]` if absent). -/
def field (w : Word) (i : ℕ) : Word := (decList w).getD i []

theorem ofBin_natBin (m : ℕ) : ofBin (natBin m) = m := by
  rw [natBin, ofBin_fixBin, Nat.mod_eq_of_lt (Nat.lt_size_self m)]

theorem decListAux_encWord (w : Word) : ∀ (acc rest : Word),
    decListAux acc (encWord w ++ rest) = (acc.reverse ++ w) :: decListAux [] rest := by
  induction w with
  | nil => intro acc rest; simp [encWord, decListAux]
  | cons b w ih =>
    intro acc rest
    have : encWord (b :: w) ++ rest = true :: b :: (encWord w ++ rest) := by
      simp [encWord, bitPair]
    rw [this, decListAux, ih]
    simp

/-- `decList` inverts `encList`. -/
theorem decList_encList (ws : List Word) : decList (encList ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have : encList (w :: ws) = encWord w ++ encList ws := by simp [encList]
    rw [decList, this, decListAux_encWord, ← decList, ih]
    simp

@[simp] theorem field_encList (ws : List Word) (i : ℕ) : field (encList ws) i = ws.getD i [] := by
  rw [field, decList_encList]

end OwfProvability
