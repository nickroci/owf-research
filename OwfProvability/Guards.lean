/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Main

/-!
# Vacuity guards

If a hypothesis is typed too strongly it may be uninhabited, and then a theorem that assumes it is
vacuously true. This file records, for every definition that the main theorems quantify over or
assume, evidence that it is neither trivially true nor trivially false.

* `Adversary`: inhabited (`adversary_inhabited`).
* `IoStrongOWF`: not trivially true; the identity is not one (`not_ioStrongOWF_id`).
* `InvAvgUnprovable`: not trivially true; `True₀` proves `InvAvg(id)`
  (`not_invAvgUnprovable_id`). This also separates Theorem A from its hypothesis.
* `InvAvg` members: not trivially provable; a provable member forces real inverting circuits
  (`invAvg_sound`), and `Syn` forces `k ≥ 1` (`Syn.one_le_k`).
* `FoolsAt`: satisfiable by the identity generator with full seed (`foolsAt_id`); it has teeth,
  since seed length `0` fails (`not_foolsAt_seedZero`).
* `KPTWitnessing`: its converse is proved for any number of rounds (`trueZero_proves_aea_of_kpt`;
  the one-round case is `trueZero_proves_aea_of_witness`). KPT itself is a theorem (KPT 1991); its
  formal proof is planned.
* `UniversalForOWF`: **warning.** It is classically satisfiable by a non-explicit `f`
  (`exists_universalForOWF`), so the corollary has content only for an explicit universal `f`.

Not guarded, because it cannot be: whether `PRGHypothesis` and `IoOWFExists` hold is open. The
results are conditional, and they say so.
-/

namespace OwfProvability

/-- The adversary that returns its challenge. -/
def echoAdversary : Adversary where
  run := fun _ y _ => y
  coins := 0
  fp := FP.proj 1

theorem adversary_inhabited : Nonempty Adversary := ⟨echoAdversary⟩

theorem successProb_id_echo (n : ℕ) : successProb id echoAdversary n = 1 := by
  classical
  unfold successProb
  have hfilt : (((words n) ×ˢ (words (n ^ echoAdversary.coins))).filter
      (fun p => id (echoAdversary.run (unary n) (id p.1) p.2) = id p.1)) =
      (words n) ×ˢ (words (n ^ echoAdversary.coins)) := by
    apply Finset.filter_true_of_mem
    intro p _
    rfl
  rw [hfilt, Finset.card_product, card_words, card_words]
  have h2 : (2 : ℝ) ^ (n + n ^ echoAdversary.coins) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq h2]
  push_cast
  rw [pow_add]

/-- **Guard:** the identity is not an io one-way function. -/
theorem not_ioStrongOWF_id : ¬ IoStrongOWF id := by
  rintro ⟨-, h⟩
  obtain ⟨n, hlt, hn⟩ := ((h echoAdversary 0).and_eventually (Filter.eventually_ge_atTop 1)).exists
  rw [successProb_id_echo] at hlt
  simp at hlt

/-- **Guard (and separating example for Theorem A):** `True₀` proves a member of `InvAvg(id)`.
So `InvAvgUnprovable` is not trivially true, and Theorem A fails once its one-wayness hypothesis
is dropped. -/
theorem not_invAvgUnprovable_id : ¬ InvAvgUnprovable id FP.id₁ :=
  invAvg_provable_of_worstCaseInverter FP.id₁ (D := fun _ y => y) (FP.proj 1) (fun _ => rfl)

/-- **Guard:** with a full-length seed, the identity generator fools every circuit exactly. -/
theorem foolsAt_id (n k : ℕ) : FoolsAt id n n k := by
  refine ⟨fun s hs => mem_words.1 hs, fun C _ => ?_⟩
  simp only [genAcceptProb, acceptProb, id, sub_self, abs_zero]
  positivity

/-- The circuit accepting exactly the inputs whose first bit is `b` (size `≤ 3`). -/
def firstBitIs (b : Bool) : Circuit :=
  if b then ⟨[Gate.inp 0], [0]⟩ else ⟨[Gate.inp 0, Gate.not 0], [1]⟩

theorem firstBitIs_size (b : Bool) : (firstBitIs b).size ≤ 3 := by
  cases b <;> simp [firstBitIs, Circuit.size]

theorem firstBitIs_eval (b : Bool) (x : Word) :
    (firstBitIs b).eval x = oneW ↔ x.getD 0 false = b := by
  cases b <;> simp [firstBitIs, Circuit.eval, Circuit.wires, Gate.eval, oneW]

theorem words_zero : words 0 = {[]} := by
  ext x; simp [mem_words, List.length_eq_zero_iff]

theorem card_words_firstBit (m : ℕ) (b : Bool) :
    ((words (m + 1)).filter (fun r => r.getD 0 false = b)).card = 2 ^ m := by
  have : (words (m + 1)).filter (fun r => r.getD 0 false = b) = (words m).image (List.cons b) := by
    ext r
    cases r with
    | nil => simp [mem_words]
    | cons a r =>
      simp only [Finset.mem_filter, mem_words, List.length_cons, List.getD_cons_zero,
        Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨hl, rfl⟩; exact ⟨r, by omega, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨by omega, rfl⟩
  rw [this, Finset.card_image_of_injective _ (List.cons_injective), card_words]

/-- **Guard:** no generator with an empty seed fools circuits of size `n²` at large `n`. The circuit
testing the first bit against that of the single output `G([])` has size `≤ 3`, accepts the
generator's output with probability `1` and a uniform input with probability `1/2`. -/
theorem not_foolsAt_seedZero (G : Word → Word) : ∀ᶠ n : ℕ in Filter.atTop, ¬ FoolsAt G 0 n 2 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn hF
  set b := (G []).getD 0 false
  have hsize : (firstBitIs b).size ≤ n ^ 2 :=
    le_trans (firstBitIs_size b) (by nlinarith)
  have hgap := hF.2 (firstBitIs b) hsize
  have hgen : genAcceptProb (firstBitIs b) G 0 = 1 := by
    unfold genAcceptProb probW
    rw [words_zero, Finset.filter_singleton]
    simp [firstBitIs_eval, b]
  have hacc : acceptProb (firstBitIs b) n = 1 / 2 := by
    unfold acceptProb probW
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [firstBitIs_eval]
    rw [card_words_firstBit, pow_succ]
    have : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast
    rw [div_mul_eq_div_div, div_self this]
  rw [hgen, hacc] at hgap
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn2
  norm_num [abs_of_pos] at hgap
  rw [one_div] at this
  linarith

/-- **Warning guard:** `UniversalForOWF` alone has no content, since a non-explicit choice
satisfies it. Levin's explicit universal function is what gives the corollary its meaning. -/
theorem exists_universalForOWF : ∃ f, FP₁ f ∧ UniversalForOWF f := by
  by_cases h : IoOWFExists
  · obtain ⟨f, hf⟩ := h
    exact ⟨f, hf.1, fun _ => hf⟩
  · exact ⟨id, FP.id₁, fun h' => absurd h' h⟩

end OwfProvability
