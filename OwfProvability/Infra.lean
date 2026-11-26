/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import OwfProvability.Hypotheses
import OwfProvability.FPLib
import OwfProvability.CircuitBuild

/-!
# Infrastructure: enumeration, hard-wiring, and the complexity facts used by the constructions

Proved here:
* `wordsList ℓ`, an explicit enumeration of `{0,1}^ℓ` (`mem_wordsList`);
* `Circuit.hardwire x C`, which fixes the first `|x|` input bits of `C` to `x`
  (`Circuit.eval_hardwire`, `Circuit.size_hardwire`);
* coin padding for adversaries: extra coins that are ignored do not change the success
  probability (`successProb_padCoins`).

Proved here from the closure library (`OwfProvability.FPLib`): the facts that the specific
functions built in the proofs are in FP (entries `S1.x`). Proved from the compiler
(`OwfProvability.CircuitCompile`): FP predicates have polynomial-size circuits at every pair of
input lengths (`circuit_of_fp₂_pred`, formerly entry `S8.1`).
-/

namespace OwfProvability

/-! ## Enumerating `{0,1}^ℓ` -/

/-- All words of length `ℓ`, as a list. -/
def wordsList : ℕ → List Word
  | 0 => [[]]
  | ℓ + 1 => (wordsList ℓ).flatMap fun w => [false :: w, true :: w]

theorem mem_wordsList {ℓ : ℕ} {w : Word} : w ∈ wordsList ℓ ↔ w.length = ℓ := by
  induction ℓ generalizing w with
  | zero => cases w <;> simp [wordsList]
  | succ ℓ ih =>
    cases w with
    | nil => simp [wordsList]
    | cons b w =>
      simp only [wordsList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨v, hv, h | h⟩ <;> (obtain ⟨-, rfl⟩ := List.cons.inj h; exact ih.1 hv)
      · intro h
        exact ⟨w, ih.2 h, by cases b <;> simp⟩

/-! ## Hard-wiring a prefix of the input -/

/-- Replace input bit `i < n` by the constant `x[i]`, and shift the later inputs down by `n`. -/
def Gate.shift (x : Word) (n : ℕ) : Gate → Gate
  | .inp i => if i < n then .const (x.getD i false) else .inp (i - n)
  | g => g

theorem Gate.eval_shift (x r : Word) (vals : List Bool) (g : Gate) :
    (g.shift x x.length).eval r vals = g.eval (x ++ r) vals := by
  cases g with
  | inp i =>
    simp only [Gate.shift]
    split_ifs with h
    · simp only [Gate.eval]; rw [List.getD_append _ _ _ _ h]
    · simp only [Gate.eval]; rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)]
  | _ => rfl

/-- `C` with its first `|x|` inputs fixed to `x`. -/
def Circuit.hardwire (x : Word) (C : Circuit) : Circuit :=
  ⟨C.gates.map (Gate.shift x x.length), C.outputs⟩

theorem Circuit.size_hardwire (x : Word) (C : Circuit) : (C.hardwire x).size = C.size := by
  simp [Circuit.hardwire, Circuit.size]

theorem foldl_shift (x r : Word) : ∀ (gs : List Gate) (acc : List Bool),
    (gs.map (Gate.shift x x.length)).foldl (fun vals g => vals ++ [g.eval r vals]) acc =
      gs.foldl (fun vals g => vals ++ [g.eval (x ++ r) vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
    simp only [List.map_cons, List.foldl_cons, Gate.eval_shift]
    exact foldl_shift x r gs _

theorem Circuit.eval_hardwire (x r : Word) (C : Circuit) :
    (C.hardwire x).eval r = C.eval (x ++ r) := by
  simp only [Circuit.eval, Circuit.wires, Circuit.hardwire, foldl_shift]

/-! ## Coin padding -/

theorem card_filter_product {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [DecidableRel P] :
    ((s ×ˢ t).filter (fun p => P p.1 p.2)).card = ∑ x ∈ s, (t.filter (P x)).card := by
  simp only [Finset.card_filter, Finset.sum_product]

theorem card_filter_take (M L : ℕ) (Q : Word → Prop) [DecidablePred Q] :
    ((words (M + L)).filter (fun r => Q (r.take M))).card = ((words M).filter Q).card * 2 ^ L := by
  have : (words (M + L)).filter (fun r => Q (r.take M)) =
      (((words M).filter Q) ×ˢ words L).image (fun p => p.1 ++ p.2) := by
    ext r
    simp only [Finset.mem_filter, mem_words, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hl, hq⟩
      refine ⟨r.take M, r.drop M, ⟨⟨by simp [hl], hq⟩, by simp [hl]⟩, List.take_append_drop _ _⟩
    · rintro ⟨a, b, ⟨⟨ha, hq⟩, hb⟩, rfl⟩
      refine ⟨by simp [ha, hb], ?_⟩
      rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [this, Finset.card_image_of_injOn, Finset.card_product, card_words]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
    mem_words] at hab hab'
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hab.1.1, hab'.1.1])
  exact Prod.ext h1 h2

/-- (Was S1.1; proved from the closure library.) Ignoring coins beyond the first `|u|^c` keeps
the algorithm polynomial-time. -/
theorem fp₃_takeCoins {run : Word → Word → Word → Word} (h : FP₃ run) (c : ℕ) :
    FP₃ (fun u y r => run u y (r.take (u.length ^ c))) :=
  FP.congr (FP.comp₃ h (FP.proj 0) (FP.proj 1)
    (FP.comp₂ FP.takeU (FP.comp₁ (FP.powW₁ c) (FP.proj 0)) (FP.proj 2)))
    (fun v => by simp [FP.length_powW])

/-- The adversary `A` with one more coin exponent; the extra coins are ignored. -/
def Adversary.padCoins (A : Adversary) : Adversary where
  run := fun u y r => A.run u y (r.take (u.length ^ A.coins))
  coins := A.coins + 1
  fp := fp₃_takeCoins A.fp A.coins

theorem successProb_padCoins (f : Word → Word) (A : Adversary) {n : ℕ} (hn : 1 ≤ n) :
    successProb f A.padCoins n = successProb f A n := by
  classical
  have hle : n ^ A.coins ≤ n ^ (A.coins + 1) := Nat.pow_le_pow_right hn (Nat.le_succ _)
  obtain ⟨L, hL⟩ : ∃ L, n ^ (A.coins + 1) = n ^ A.coins + L := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  unfold successProb
  simp only [Adversary.padCoins, length_unary]
  rw [hL]
  have key : ∀ (P : Word → Word → Prop) [DecidableRel P],
      ((words n ×ˢ words (n ^ A.coins + L)).filter (fun p => P p.1 (p.2.take (n ^ A.coins)))).card =
        ((words n ×ˢ words (n ^ A.coins)).filter (fun p => P p.1 p.2)).card * 2 ^ L := by
    intro P _
    rw [card_filter_product (P := fun (x r : Word) => P x (r.take (n ^ A.coins))),
      card_filter_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => card_filter_take _ _ _
  rw [key (fun x r => f (A.run (unary n) (f x) r) = f x)]
  push_cast
  rw [pow_add, pow_add]
  have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
  field_simp
  rw [pow_add]
  ring

end OwfProvability

namespace OwfProvability

/-! ## The functions built in Theorem B, step 1 -/

/-- The derandomized search: run `run (u, y, G(1^m, s))` for the seeds `s ∈ {0,1}^{seedLen b m}` in
order (`m = |u|^c`), and return the first output that is a preimage of `y` (or `ε`). -/
def seedSearch (f : Word → Word) (run : Word → Word → Word → Word) (G : Word → Word → Word)
    (b c : ℕ) (u y : Word) : Word :=
  match (wordsList (seedLen b (u.length ^ c))).find?
      (fun s => decide (f (run u y (G (unary (u.length ^ c)) s)) = y)) with
  | some s => run u y (G (unary (u.length ^ c)) s)
  | none => []

theorem map_range_two_mul (g : ℕ → Word) : ∀ n : ℕ,
    (List.range (2 * n)).map g = (List.range n).flatMap (fun i => [g (2 * i), g (2 * i + 1)])
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.flatMap_append, ← map_range_two_mul g n]
    simp

/-- `wordsList ℓ` lists `{0,1}^ℓ` in counting order: its `i`-th entry is `bin_ℓ(i)`. -/
theorem wordsList_eq : ∀ ℓ : ℕ, wordsList ℓ = (List.range (2 ^ ℓ)).map (fixBin ℓ)
  | 0 => rfl
  | ℓ + 1 => by
    rw [wordsList, wordsList_eq ℓ, pow_succ, mul_comm, map_range_two_mul, List.flatMap_map]
    congr 1
    funext i
    have h1 : 2 * i / 2 = i := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    have h3 : (2 * i + 1) % 2 = 1 := by omega
    simp [fixBin, h1, h2, h3]

theorem two_pow_seedLen_le (b m : ℕ) : 2 ^ seedLen b m ≤ (2 * m + 2) ^ b := by
  rw [seedLen, mul_comm, pow_mul]
  apply Nat.pow_le_pow_left
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have := Nat.pow_log_le_self 2 hm.ne'
    rw [pow_succ]; omega

open FP in
/-- `1^{seedLen b |u|}`. -/
theorem seedLenU (b : ℕ) : FP₁ (fun u : Word => unary (seedLen b u.length)) :=
  FP.congr (comp₁ unary₁ (comp₂ smash₂ (comp₁ logU (FP.proj 0)) (const₁ (unary b))))
    (fun v => by simp [seedLen, mul_comm])

open FP in
/-- `1^{2^{seedLen b |u|}}` (a polynomial count, `≤ (2|u|+2)^b`). -/
theorem twoPowSeedLenU (b : ℕ) : FP₁ (fun u : Word => unary (2 ^ seedLen b u.length)) :=
  FP.congr (comp₂ pow2U (seedLenU b) (comp₁ (powW₁ b) (comp₁ (cons₁ true) (comp₁ (cons₁ true)
      (comp₂ append₂ (FP.proj 0) (FP.proj 0))))))
    (fun v => by
      simp only [length_unary, length_powW, List.length_cons, List.length_append]
      rw [min_eq_left (le_of_le_of_eq (two_pow_seedLen_le b _) (by ring))])

open FP in
/-- **S1.2.** The derandomized search is polynomial-time (the seed set has size
`2^{b(⌊log m⌋+1)} ≤ (2m+2)^b`). -/
theorem fp₂_seedSearch {f : Word → Word} {run : Word → Word → Word → Word}
    {G : Word → Word → Word} (hf : FP₁ f) (hrun : FP₃ run) (hG : FP₂ G) (b c : ℕ) :
    FP₂ (seedSearch f run G b c) := by
  classical
  -- `1^m` with `m = |u|^c`, a word of length `seedLen b m`, and `1^{2^{seedLen b m}}`
  set mW : Word → Word := fun u => unary (u.length ^ c)
  set lW : Word → Word := fun u =>
    List.replicate ((unary (Nat.log 2 (mW u).length + 1)).length * (unary b).length) false
  set nW : Word → Word := fun u => unary (min (2 ^ (lW u).length)
    (powW b (true :: true :: (mW u ++ mW u))).length)
  have hm : FP₁ mW := FP.congr (comp₁ unary₁ (FP.powW₁ c)) (fun v => by simp [mW, FP.length_powW])
  have hl : FP₁ lW := comp₂ smash₂ (comp₁ logU hm) (const₁ _)
  have hn : FP₁ nW := comp₂ pow2U hl (comp₁ (FP.powW₁ b) (comp₁ (cons₁ true) (comp₁ (cons₁ true)
    (comp₂ append₂ hm hm))))
  have hlen : ∀ u, (lW u).length = seedLen b (u.length ^ c) := fun u => by
    simp [lW, mW, seedLen, mul_comm]
  have hnlen : ∀ u, (nW u).length = 2 ^ seedLen b (u.length ^ c) := fun u => by
    simp only [nW, length_unary, hlen, FP.length_powW, List.length_cons, List.length_append, mW]
    have := two_pow_seedLen_le b (u.length ^ c)
    exact min_eq_left (le_of_le_of_eq this (by ring))
  -- the test at index `i`
  set P : ℕ → (Fin 2 → Word) → Prop := fun i v =>
    f (run (v 0) (v 1) (G (unary ((v 0).length ^ c)) (fixBin (seedLen b ((v 0).length ^ c)) i))) =
      v 1
  have hP : FP 3 (fun w => chi (P (w 0).length (fun i => w i.succ))) := by
    refine FP.congr (Pred.eq (comp₁ hf (comp₃ hrun (FP.proj 1) (FP.proj 2)
      (comp₂ hG (comp₁ hm (FP.proj 1)) (comp₂ fixBinU (FP.proj 0) (comp₁ hl (FP.proj 1))))))
      (FP.proj 2)) (fun w => ?_)
    simp [P, hlen, mW]
  have hF := findN hP
  have hfind : FP₂ (fun u y => optU ((List.range (nW u).length).find?
      (fun i => decide (P i ![u, y])))) :=
    FP.congr (compV₃ hF (comp₁ hn (FP.proj 0)) (FP.proj 0) (FP.proj 1)) (fun v => by
      have : (fun j : Fin 2 => ![nW (v 0), v 0, v 1] j.succ) = ![v 0, v 1] := by
        funext j; fin_cases j <;> rfl
      simp only [this]; rfl)
  refine FP.congr (ite' (Pred.eq hfind (FP.const 2 [])) (FP.const 2 [])
    (comp₃ hrun (FP.proj 0) (FP.proj 1) (comp₂ hG (comp₁ hm (FP.proj 0))
      (comp₂ fixBinU (comp₁ tail₁ hfind) (comp₁ hl (FP.proj 0)))))) (fun v => ?_)
  simp only [seedSearch, wordsList_eq, List.find?_map, hnlen]
  have e : ∀ i, decide (P i ![v 0, v 1]) =
      ((fun s => decide (f (run (v 0) (v 1) (G (unary ((v 0).length ^ c)) s)) = v 1)) ∘
        fixBin (seedLen b ((v 0).length ^ c))) i := fun i => rfl
  simp only [e]
  cases (List.range (2 ^ seedLen b ((v 0).length ^ c))).find? _ <;> simp [optU, hlen, mW]

/-- The inversion test `[f(run(1^{|x|}, f x, r)) = f x]` as a characteristic function. -/
noncomputable def invTest (f : Word → Word) (run : Word → Word → Word → Word) (x r : Word) : Word :=
  open Classical in if f (run (unary x.length) (f x) r) = f x then oneW else []

theorem invTest_eq_one {f : Word → Word} {run : Word → Word → Word → Word} {x r : Word} :
    invTest f run x r = oneW ↔ f (run (unary x.length) (f x) r) = f x := by
  unfold invTest
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by simp [oneW]), fun h' => absurd h' h⟩

/-- (Was S1.3; proved from the closure library.) The inversion test is polynomial-time. -/
theorem fp₂_invTest {f : Word → Word} {run : Word → Word → Word → Word} (hf : FP₁ f)
    (hrun : FP₃ run) : FP₂ (invTest f run) :=
  FP.congr (FP.comp₂ FP.eqW₂
    (FP.comp₁ hf (FP.comp₃ hrun (FP.comp₁ FP.unary₁ (FP.proj 0)) (FP.comp₁ hf (FP.proj 0))
      (FP.proj 1))) (FP.comp₁ hf (FP.proj 0)))
    (fun v => by unfold invTest FP.chi; simp [unary, oneW])

/-- Polynomial-time predicates have polynomial-size circuits at every pair of input
lengths (polynomial time ⊆ P/poly). -/
theorem circuit_of_fp₂_pred {χ : Word → Word → Word} (h : FP₂ χ) :
    ∃ e : ℕ, ∀ N M : ℕ, ∃ C : Circuit, C.size ≤ (N + M + 2) ^ e ∧
      ∀ x r : Word, x.length = N → r.length = M → (C.eval (x ++ r) = oneW ↔ χ x r = oneW) := by
  obtain ⟨C, oW, hc, e, he⟩ := Circuit.compile h
  refine ⟨e + 3, fun N M => ⟨Circuit.seq (Circuit.seq (Circuit.sel (Circuit.pairSel N M))
    (C (N + M))) Circuit.isOneC, ?_, ?_⟩⟩
  · have h1 := Circuit.size_seq_le (Circuit.seq (Circuit.sel (Circuit.pairSel N M)) (C (N + M)))
      Circuit.isOneC
    have h2 := Circuit.size_seq_le (Circuit.sel (Circuit.pairSel N M)) (C (N + M))
    have h3 : (C (N + M)).size ≤ (N + M + 2) ^ e := he (N + M)
    rw [Circuit.size_isOneC] at h1
    rw [Circuit.size_sel, Circuit.length_pairSel] at h2
    generalize N + M = W at h1 h2 h3 ⊢
    have hX := Circuit.PolyB.le_pow_add_two W e
    have hc3 : 12 * W + 8 ≤ (W + 2) ^ 3 := by
      have : (W + 2) ^ 3 = (W + 2) * (W + 2) * (W + 2) := by ring
      rw [this]; nlinarith [Nat.zero_le (W * W * W), Nat.zero_le (W * W)]
    calc _ ≤ (W + 2) ^ e + (8 * W + 7) := by omega
      _ ≤ (W + 2) ^ e * (W + 2) ^ 3 := by nlinarith [Nat.mul_le_mul hX hc3]
      _ = (W + 2) ^ (e + 3) := by ring
  · intro x r hx hr
    subst hx hr
    have hv : ∀ i, (![x, r] i).length ≤ x.length + r.length := by
      intro i; fin_cases i <;> simp
    obtain ⟨h1, h2⟩ := hc (x.length + r.length) ![x, r] hv
    have hin : Circuit.inCode (x.length + r.length) ![x, r] =
        Circuit.padCode (x.length + r.length) x ++ Circuit.padCode (x.length + r.length) r := by
      simp [Circuit.inCode, List.ofFn_succ]
    rw [Circuit.eval_seq, Circuit.eval_seq, Circuit.eval_pairSel, ← hin, h2]
    exact Circuit.eval_isOneC _ _

end OwfProvability
