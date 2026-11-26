/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Intervals
import OwfProvability.ShiftCert

/-!
# The sampling student (Theorem A)

A KPT disjunction `t₀, …, t_{r-1}` for a matrix `g` is played against a *sampling teacher*.
Round `i`
proposes `Wᵢ = tᵢ(u, ⟨Z₀, …, Z_{i-1}⟩)`. The teacher draws `M` samples `Z` from the `i`-th block of
the coins, and answers with the first one at which the matrix fails. If there is none, the student
stops and outputs `Wᵢ`.

The coin string is split into `r` blocks of length `Bk = M·(n + Λ)`. Block `i` is read only in round
`i`, so the proposal of round `i` depends only on the blocks before it (`studentAux_take`). This is
what makes the round-by-round counting argument work (`card_stop_poor_le`).

Everything is finite counting over `{0,1}^*`.
-/

namespace OwfProvability

section Student

variable (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word) (u : Word)
  (n Λ M : ℕ)

/-- Sample `m` of a block: the counterexample candidate `⟨z, jbits⟩` read from bits
`[m(n+Λ), (m+1)(n+Λ))`. -/
def sampleZ (blk : Word) (m : ℕ) : Word :=
  encList [((blk.drop (m * (n + Λ))).take (n + Λ)).take n,
    ((blk.drop (m * (n + Λ))).take (n + Λ)).drop n]

/-- The teacher's answer: the first of `M` samples at which the matrix fails. -/
def findCex (W blk : Word) : Option Word :=
  ((List.range M).find? (fun m => decide (g u W (sampleZ n Λ blk m) ≠ oneW))).map
    (sampleZ n Λ blk)

/-- Block `i` of the coins. -/
def block (ρ : Word) (i : ℕ) : Word := (ρ.drop (i * (M * (n + Λ)))).take (M * (n + Λ))

/-- State after `i` rounds: `inl hist` (still running, counterexamples so far) or `inr W`
(stopped with `W`). -/
def studentAux (ρ : Word) : ℕ → List Word ⊕ Word
  | 0 => .inl []
  | i + 1 =>
    match studentAux ρ i with
    | .inr W => .inr W
    | .inl hist =>
      match findCex g u n Λ M (t i u (encList hist)) (block n Λ M ρ i) with
      | none => .inr (t i u (encList hist))
      | some Z => .inl (hist ++ [Z])

/-- The proposal of round `i` given the coins of the earlier rounds. -/
def proposal (ρ : Word) (i : ℕ) : Word :=
  match studentAux g t u n Λ M ρ i with
  | .inl hist => t i u (encList hist)
  | .inr _ => []

end Student

theorem block_take {n Λ M : ℕ} {ρ : Word} {i j : ℕ} (hj : j < i) :
    block n Λ M (ρ.take (i * (M * (n + Λ)))) j = block n Λ M ρ j := by
  unfold block
  rw [List.drop_take, List.take_take]
  congr 1
  have : (j + 1) * (M * (n + Λ)) ≤ i * (M * (n + Λ)) := Nat.mul_le_mul_right _ hj
  rw [add_mul, one_mul] at this
  omega

/-- The first `i` rounds read only the first `i` blocks. -/
theorem studentAux_take (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word) (u : Word)
    (n Λ M : ℕ) (ρ : Word) : ∀ (i k : ℕ), k ≤ i →
      studentAux g t u n Λ M (ρ.take (i * (M * (n + Λ)))) k = studentAux g t u n Λ M ρ k
  | _, 0, _ => rfl
  | i, k + 1, hk => by
    simp only [studentAux, studentAux_take g t u n Λ M ρ i k (by omega),
      block_take (n := n) (Λ := Λ) (M := M) (ρ := ρ) (by omega : k < i)]

/-- Invariant of a running student: the history has one counterexample per round. -/
theorem studentAux_inl {g : Word → Word → Word → Word} {t : ℕ → Word → Word → Word} {u : Word}
    {n Λ M : ℕ} {ρ : Word} : ∀ {i : ℕ} {hist : List Word},
      studentAux g t u n Λ M ρ i = .inl hist →
      hist.length = i ∧ ∀ m < i,
        g u (t m u (encList (hist.take m))) (hist.getD m []) ≠ oneW
  | 0, hist, h => by
    simp only [studentAux, Sum.inl.injEq] at h
    subst h; simp
  | i + 1, hist, h => by
    simp only [studentAux] at h
    rcases hprev : studentAux g t u n Λ M ρ i with prev | W
    · rw [hprev] at h
      obtain ⟨hlen, hcex⟩ := studentAux_inl hprev
      simp only at h
      rcases hfind : findCex g u n Λ M (t i u (encList prev)) (block n Λ M ρ i) with _ | Z
      · rw [hfind] at h; simp at h
      · rw [hfind] at h
        simp only [Sum.inl.injEq] at h
        subst h
        refine ⟨by simp [hlen], fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
          exact hcex m hm
        · rw [List.take_left' hlen, List.getD_append_right _ _ _ _ (by omega), hlen,
            Nat.sub_self, List.getD_cons_zero]
          unfold findCex at hfind
          obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 hfind
          have := List.find?_some hm'
          simpa using this
    · rw [hprev] at h; simp at h

theorem map_range_getD (hist : List Word) :
    (List.range hist.length).map (fun m => hist.getD m []) = hist := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **A true KPT disjunction never lets the student run through all `r` rounds.** -/
theorem studentAux_stops {g : Word → Word → Word → Word} {r : ℕ} {t : ℕ → Word → Word → Word}
    (hK : KPTDisjunction g r t) (u : Word) (n Λ M : ℕ) (ρ : Word) :
    ∃ W, studentAux g t u n Λ M ρ r = .inr W := by
  rcases h : studentAux g t u n Λ M ρ r with hist | W
  · exfalso
    obtain ⟨hlen, hcex⟩ := studentAux_inl h
    obtain ⟨i, hi, hgood⟩ := hK.2 u (fun m => hist.getD m [])
    have : (List.range i).map (fun m => hist.getD m []) = hist.take i := by
      conv_rhs => rw [← map_range_getD hist]
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    rw [this] at hgood
    exact hcex i hi hgood
  · exact ⟨W, rfl⟩

/-- A stopped student stopped in some round `i`, at the proposal of round `i`, with a miss. -/
theorem studentAux_inr {g : Word → Word → Word → Word} {t : ℕ → Word → Word → Word} {u : Word}
    {n Λ M : ℕ} {ρ : Word} : ∀ {k : ℕ} {W : Word}, studentAux g t u n Λ M ρ k = .inr W →
      ∃ i < k, W = proposal g t u n Λ M ρ i ∧
        findCex g u n Λ M (proposal g t u n Λ M ρ i) (block n Λ M ρ i) = none
  | 0, W, h => by simp [studentAux] at h
  | k + 1, W, h => by
    simp only [studentAux] at h
    rcases hprev : studentAux g t u n Λ M ρ k with prev | W'
    · rw [hprev] at h
      simp only at h
      rcases hfind : findCex g u n Λ M (t k u (encList prev)) (block n Λ M ρ k) with _ | Z
      · rw [hfind] at h
        simp only [Sum.inr.injEq] at h
        refine ⟨k, by omega, ?_, ?_⟩
        · rw [← h]; simp [proposal, hprev]
        · simp only [proposal, hprev]; exact hfind
      · rw [hfind] at h; simp at h
    · rw [hprev] at h
      simp only [Sum.inr.injEq] at h
      subst h
      obtain ⟨i, hi, h1, h2⟩ := studentAux_inr hprev
      exact ⟨i, by omega, h1, h2⟩

end OwfProvability

namespace OwfProvability

/-! ## Counting over concatenated coin strings -/

theorem card_words_append (A B : ℕ) (Q : Word → Word → Prop) [DecidableRel Q] :
    ((words (A + B)).filter (fun w => Q (w.take A) (w.drop A))).card =
      ((words A ×ˢ words B).filter (fun p => Q p.1 p.2)).card := by
  classical
  refine Finset.card_bij' (fun w _ => (w.take A, w.drop A)) (fun p _ => p.1 ++ p.2) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_words] at hw
    simp only [Finset.mem_filter, Finset.mem_product, mem_words, List.length_take,
      List.length_drop, hw.1]
    exact ⟨⟨by omega, by omega⟩, hw.2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_words] at hp
    simp only [Finset.mem_filter, mem_words, List.length_append, hp.1.1, hp.1.2,
      List.take_left' hp.1.1, List.drop_left' hp.1.1]
    exact ⟨trivial, hp.2⟩
  · intro w _; exact List.take_append_drop _ _
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_words] at hp
    simp [List.take_left' hp.1.1, List.drop_left' hp.1.1]

/-- `M` independent samples of length `S`: the number of blocks all of whose samples satisfy `P`
is `|{s : P s}|^M`. -/
theorem card_all_samples (S : ℕ) (P : Word → Prop) [DecidablePred P] : ∀ M : ℕ,
    ((words (M * S)).filter (fun blk => ∀ m < M, P ((blk.drop (m * S)).take S))).card =
      ((words S).filter P).card ^ M
  | 0 => by
    have : words (0 * S) = {[]} := by ext x; simp [mem_words, List.length_eq_zero_iff]
    rw [this]; simp
  | M + 1 => by
    classical
    have hlen : (M + 1) * S = S + M * S := by ring
    rw [hlen, pow_succ]
    have hiff : ∀ w : Word, w.length = S + M * S →
        ((∀ m < M + 1, P ((w.drop (m * S)).take S)) ↔
          (P (w.take S) ∧ ∀ m < M, P (((w.drop S).drop (m * S)).take S))) := by
      intro w hw
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun m hm => ?_⟩
        have := h (m + 1) (by omega)
        rwa [List.drop_drop, show S + m * S = (m + 1) * S by ring]
      · rintro ⟨h0, h⟩ m hm
        rcases m with _ | m
        · simpa using h0
        · have := h m (by omega)
          rwa [List.drop_drop, show S + m * S = (m + 1) * S by ring] at this
    rw [Finset.filter_congr (fun w hw => hiff w (mem_words.1 hw))]
    rw [card_words_append S (M * S)
      (fun a b => P a ∧ ∀ m < M, P ((b.drop (m * S)).take S))]
    rw [card_filter_product (P := fun (a b : Word) => P a ∧ ∀ m < M, P ((b.drop (m * S)).take S))]
    have : ∀ a ∈ words S, ((words (M * S)).filter
        (fun b => P a ∧ ∀ m < M, P ((b.drop (m * S)).take S))).card =
          if P a then ((words S).filter P).card ^ M else 0 := by
      intro a _
      split_ifs with ha
      · rw [← card_all_samples S P M]
        congr 1
        exact Finset.filter_congr fun b _ => by simp [ha]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _ hb
        exact ha hb.1
    rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]

theorem findCex_eq_none_iff {g : Word → Word → Word → Word} {u : Word} {n Λ M : ℕ}
    {W blk : Word} :
    findCex g u n Λ M W blk = none ↔ ∀ m < M, g u W (sampleZ n Λ blk m) = oneW := by
  unfold findCex
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp only [List.mem_range, decide_eq_true_eq, not_not]

/-- Splitting coin strings at block `i`. -/
theorem card_split_block (A B C : ℕ) (Q : Word → Word → Prop) [DecidableRel Q] :
    ((words (A + B + C)).filter (fun ρ => Q (ρ.take A) ((ρ.drop A).take B))).card =
      (∑ pre ∈ words A, ((words B).filter (Q pre)).card) * 2 ^ C := by
  classical
  rw [show A + B + C = A + (B + C) by ring,
    card_words_append A (B + C) (fun a b => Q a (b.take B)),
    card_filter_product (P := fun (a b : Word) => Q a (b.take B)),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun pre _ => card_filter_take B C (Q pre)

end OwfProvability

namespace OwfProvability

/-! ## The miss probability of a poor proposal -/

theorem card_filter_imp_range (k Λ : ℕ) (hk : k ≤ 2 ^ Λ) (C : ℕ → Prop) [DecidablePred C] :
    ((Finset.range (2 ^ Λ)).filter (fun j => j < k → C j)).card =
      (2 ^ Λ - k) + ((Finset.range k).filter C).card := by
  classical
  simp only [Finset.card_filter]
  rw [← Finset.sum_range_add_sum_Ico _ hk, add_comm]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      mul_one]
    intro j hj
    rw [if_pos (fun h => absurd h (by simp at hj; omega))]
  · exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_range] at hj
      simp [hj]

theorem two_pow_size_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.size m ≤ 2 * m := by
  have hpos : 0 < Nat.size m := Nat.size_pos.2 (by omega)
  have : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.1 (by omega)
  calc 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
        rw [← pow_succ']; congr 1; omega
    _ ≤ 2 * m := by omega

/-- A sample `⟨z, jbits⟩` read from `s ∈ {0,1}^{n+Λ}`. -/
def zOf (n : ℕ) (s : Word) : Word := encList [s.take n, s.drop n]

theorem sampleZ_eq (n Λ : ℕ) (blk : Word) (m : ℕ) :
    sampleZ n Λ blk m = zOf n ((blk.drop (m * (n + Λ))).take (n + Λ)) := rfl

/-- **Miss bound.** A proposal that violates `Syn`, or whose circuit inverts on less than a
`(5/8)·n^{-c}` fraction, survives `M` uniform samples with probability at most
`(1 − 1/(8nᵈ))^M`. -/
theorem card_miss_le {f : Word → Word} {c d n₀ : ℕ} {slack : ℕ → ℕ}
    (hs : AdmissibleSlack c slack) {u W : Word} (hn : n₀ ≤ u.length) (hn1 : 1 ≤ u.length)
    (hpoor : ¬ (Syn c d u.length (Cert.decode W) ∧
      5 * 2 ^ u.length ≤ 8 * u.length ^ c *
        ((words u.length).filter (Inverts f (Cert.decode W).C)).card))
    (M : ℕ) :
    (((words (M * (u.length + Nat.size (u.length ^ d)))).filter (fun blk =>
        findCex (matrixFun f c d n₀ slack) u u.length (Nat.size (u.length ^ d)) M W blk =
          none)).card
        : ℝ) ≤
      ((1 - 1 / (8 * (u.length : ℝ) ^ d)) * 2 ^ (u.length + Nat.size (u.length ^ d))) ^ M := by
  classical
  set n := u.length with hn_def
  set Λ := Nat.size (n ^ d) with hΛ
  set V := Cert.decode W with hV
  have hfilt : (words (M * (n + Λ))).filter (fun blk =>
      findCex (matrixFun f c d n₀ slack) u n Λ M W blk = none) =
      (words (M * (n + Λ))).filter (fun blk => ∀ m < M,
        MatrixHolds f c d n₀ slack u W (zOf n ((blk.drop (m * (n + Λ))).take (n + Λ)))) := by
    apply Finset.filter_congr
    intro blk _
    rw [findCex_eq_none_iff]
    simp only [sampleZ_eq, matrixFun_eq_one]
  have hall : ((words (M * (n + Λ))).filter (fun blk => ∀ m < M,
      MatrixHolds f c d n₀ slack u W (zOf n ((blk.drop (m * (n + Λ))).take (n + Λ))))).card =
      ((words (n + Λ)).filter (fun s => MatrixHolds f c d n₀ slack u W (zOf n s))).card ^ M := by
    convert card_all_samples (n + Λ) (fun s => MatrixHolds f c d n₀ slack u W (zOf n s)) M
  rw [hfilt, hall]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  -- count good samples
  have hgood : (((words (n + Λ)).filter
      (fun s => MatrixHolds f c d n₀ slack u W (zOf n s))).card : ℝ) ≤
      (1 - 1 / (8 * (n : ℝ) ^ d)) * 2 ^ (n + Λ) := by
    by_cases hsyn : Syn c d n V
    · have hk1 := Syn.one_le_k hsyn
      have hsmall : ¬ 5 * 2 ^ n ≤ 8 * n ^ c * ((words n).filter (Inverts f V.C)).card :=
        fun h => hpoor ⟨hsyn, h⟩
      have hcg := card_good_le f c d n (slack n) V hsyn
      have hsyn' := hsyn
      obtain ⟨-, ht1, htd, -, -, hkt, htk⟩ := hsyn
      have hΛk : V.k ≤ 2 ^ Λ := le_trans hkt (le_trans htd (Nat.lt_size_self _).le)
      have hiff : ∀ s ∈ words (n + Λ), MatrixHolds f c d n₀ slack u W (zOf n s) ↔
          (ofBin (s.drop n) < V.k → CertOK f n (idxWidth V.t) (slack n) V (s.take n)
            (ofBin (s.drop n))) := by
        intro s hs
        have hsl := mem_words.1 hs
        have htl : (s.take n).length = n := by rw [List.length_take, hsl]; omega
        simp only [MatrixHolds, zOf, field_encList, List.getD_cons_zero, List.getD_cons_succ,
          ← hn_def, ← hV, htl]
        constructor
        · intro h; exact (h hn).2 trivial
        · intro h _; exact ⟨hsyn', fun _ => h⟩
      have hcount : ((words (n + Λ)).filter
          (fun s => MatrixHolds f c d n₀ slack u W (zOf n s))).card =
          2 ^ n * (2 ^ Λ - V.k) + ((words n ×ˢ Finset.range V.k).filter
            (fun p => CertOK f n (idxWidth V.t) (slack n) V p.1 p.2)).card := by
        rw [Finset.filter_congr hiff]
        rw [card_words_append n Λ
          (fun z w => ofBin w < V.k → CertOK f n (idxWidth V.t) (slack n) V z (ofBin w))]
        rw [card_filter_product (P := fun (z w : Word) =>
          ofBin w < V.k → CertOK f n (idxWidth V.t) (slack n) V z (ofBin w))]
        rw [card_filter_product (P := fun (z : Word) (j : ℕ) =>
          CertOK f n (idxWidth V.t) (slack n) V z j)]
        rw [Finset.sum_congr rfl (g := fun z => (2 ^ Λ - V.k) +
          ((Finset.range V.k).filter (CertOK f n (idxWidth V.t) (slack n) V z)).card)]
        · rw [Finset.sum_add_distrib, Finset.sum_const, card_words, smul_eq_mul]
        · intro z _
          rw [← card_filter_imp_range V.k Λ hΛk, ← card_filter_range_fixBin Λ]
          congr 1
          apply Finset.filter_congr
          intro i hi
          rw [ofBin_fixBin, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
      set X := ((words n).filter (Inverts f V.C)).card with hX
      set Pc := ((words n ×ˢ Finset.range V.k).filter
            (fun p => CertOK f n (idxWidth V.t) (slack n) V p.1 p.2)).card with hPc
      have hnc : 0 < n ^ c := pow_pos (by omega) _
      have hsl := hs.small n
      have h1 : 8 * n ^ c * (X + slack n) ≤ 6 * 2 ^ n := by
        have : 8 * n ^ c * X < 5 * 2 ^ n := Nat.lt_of_not_le hsmall
        nlinarith
      have h2 : n ^ c * (8 * (Pc)) ≤ n ^ c * (6 * 2 ^ n * V.k) := by
        calc n ^ c * (8 * Pc) ≤ n ^ c * (8 * (X * V.t + slack n * V.t)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcg)
          _ = 8 * n ^ c * (X + slack n) * V.t := by ring
          _ ≤ 6 * 2 ^ n * V.t := Nat.mul_le_mul_right _ h1
          _ ≤ 6 * 2 ^ n * (V.k * n ^ c) := Nat.mul_le_mul_left _ htk
          _ = n ^ c * (6 * 2 ^ n * V.k) := by ring
      have h3 : 4 * Pc ≤ 3 * 2 ^ n * V.k := by
        have := Nat.le_of_mul_le_mul_left h2 hnc
        linarith
      have hΛn : 2 ^ Λ ≤ 2 * n ^ d := two_pow_size_le (Nat.one_le_pow _ _ (by omega))
      rw [hcount]
      have hnr : (0 : ℝ) < (n : ℝ) ^ d := by
        have : (0 : ℝ) < n := by exact_mod_cast hn1
        positivity
      have h3r : (4 : ℝ) * Pc ≤ 3 * 2 ^ n * V.k := by exact_mod_cast h3
      have hΛr : (2 : ℝ) ^ Λ ≤ 2 * (n : ℝ) ^ d := by exact_mod_cast hΛn
      have hkr : (1 : ℝ) ≤ V.k := by exact_mod_cast hk1
      have hkΛ : (V.k : ℝ) ≤ 2 ^ Λ := by exact_mod_cast hΛk
      push_cast [Nat.cast_sub hΛk]
      rw [pow_add]
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have key : (2 : ℝ) ^ n * 2 ^ Λ / (8 * (n : ℝ) ^ d) ≤ 2 ^ n / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have : (1 - 1 / (8 * (n : ℝ) ^ d)) * (2 ^ n * 2 ^ Λ) =
          2 ^ n * 2 ^ Λ - 2 ^ n * 2 ^ Λ / (8 * (n : ℝ) ^ d) := by ring
      rw [this]
      nlinarith
    · rw [Finset.filter_false_of_mem]
      · simp only [Finset.card_empty, Nat.cast_zero]
        have : (0 : ℝ) < 8 * (n : ℝ) ^ d := by
          have : (0 : ℝ) < n := by exact_mod_cast hn1
          positivity
        have h1 : 1 / (8 * (n : ℝ) ^ d) ≤ 1 := by
          rw [div_le_one this]
          have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn1)
          linarith
        have : (0 : ℝ) ≤ 1 - 1 / (8 * (n : ℝ) ^ d) := by linarith
        positivity
      · intro s _ hm
        exact hsyn (hm hn).1
  exact hgood

end OwfProvability

namespace OwfProvability

/-! ## The adversary built from a KPT disjunction -/

/-- The word a student run outputs (`ε` if it never stopped). -/
def studentOut (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word) (u : Word)
    (n Λ M r : ℕ) (ρ : Word) : Word :=
  match studentAux g t u n Λ M ρ r with
  | .inr W => W
  | .inl _ => []

/-- Coin bookkeeping at length `n`: `Λ = size(nᵈ)` index bits, `M = 40·r·nᵈ` samples per round. -/
def kptLam (d n : ℕ) : ℕ := Nat.size (n ^ d)

def kptM (r d n : ℕ) : ℕ := 40 * r * n ^ d

def kptBlen (r d n : ℕ) : ℕ := r * (kptM r d n * (n + kptLam d n))

/-- The adversary: run the sampling student on the first `kptBlen` coins and apply the circuit of
the block it stops at. -/
noncomputable def kptAdv (f : Word → Word) (c d n₀ : ℕ) (slack : ℕ → ℕ) (r : ℕ)
    (t : ℕ → Word → Word → Word) (u y ρ : Word) : Word :=
  (Cert.decode (studentOut (matrixFun f c d n₀ slack) t u u.length (kptLam d u.length)
    (kptM r d u.length) r (ρ.take (kptBlen r d u.length)))).C.run y

/-- Word code of a student state: `inl hist ↦ 0 · encList hist`, `inr W ↦ 1 · W`. -/
def stEnc : List Word ⊕ Word → Word
  | .inl hist => false :: encList hist
  | .inr W => true :: W

/-- One round of the student on encoded states (a stopped state is kept). -/
def kptRound (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word) (d r i : ℕ)
    (u ρ s : Word) : Word :=
  if s.take 1 = [true] then s else
    match findCex g u u.length (kptLam d u.length) (kptM r d u.length) (t i u s.tail)
        (block u.length (kptLam d u.length) (kptM r d u.length) ρ i) with
    | none => true :: t i u s.tail
    | some Z => false :: (s.tail ++ encWord Z)

theorem stEnc_studentAux_succ (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word)
    (d r i : ℕ) (u ρ : Word) :
    stEnc (studentAux g t u u.length (kptLam d u.length) (kptM r d u.length) ρ (i + 1)) =
      kptRound g t d r i u ρ
        (stEnc (studentAux g t u u.length (kptLam d u.length) (kptM r d u.length) ρ i)) := by
  rw [studentAux]
  cases studentAux g t u u.length (kptLam d u.length) (kptM r d u.length) ρ i with
  | inr W => simp [stEnc, kptRound]
  | inl hist =>
    simp only [stEnc, kptRound, List.take_succ_cons, List.take_zero, List.cons.injEq,
      Bool.false_eq_true, false_and, if_false, List.tail_cons]
    cases findCex g u u.length (kptLam d u.length) (kptM r d u.length) (t i u (encList hist))
      (block u.length (kptLam d u.length) (kptM r d u.length) ρ i) <;> simp [encList]

open FP in
/-- **S1.10.** The KPT adversary is polynomial-time (`r` is a constant, each round is a bounded
search over `M = poly(n)` samples evaluating the matrix, S1). -/
theorem fp₃_kptAdv {f : Word → Word} (hf : FP₁ f) {c d n₀ : ℕ} {slack : ℕ → ℕ}
    (hs : AdmissibleSlack c slack) {r : ℕ} {t : ℕ → Word → Word → Word}
    (ht : ∀ i < r, FP₂ (t i)) : FP₃ (kptAdv f c d n₀ slack r t) := by
  set g := matrixFun f c d n₀ slack
  have hg : FP₃ g := matrixFun_fp hf c d n₀ hs.fp
  -- lengths as functions of `u`
  have hΛ : FP₁ (fun u : Word => unary (kptLam d u.length)) :=
    FP.congr (comp₁ unary₁ (comp₁ natBinU (powW₁ d))) (fun v => by
      simp [kptLam, natBin, length_powW])
  have hnΛ : FP₁ (fun u : Word => unary (u.length + kptLam d u.length)) :=
    FP.congr (comp₁ unary₁ (comp₂ append₂ (FP.proj 0) hΛ)) (fun v => by simp)
  have hM : FP₁ (fun u : Word => unary (kptM r d u.length)) :=
    FP.congr (comp₁ unary₁ (comp₂ smash₂ (const₁ (unary (40 * r))) (powW₁ d)))
      (fun v => by simp [kptM, length_powW])
  have hBk : FP₁ (fun u : Word => unary (kptM r d u.length * (u.length + kptLam d u.length))) :=
    FP.congr (comp₁ unary₁ (comp₂ smash₂ hM hnΛ)) (fun v => by simp)
  -- one sample, with the sample index in unary: `(m, u, blk) ↦ sampleZ n Λ blk |m|`
  have hsample : FP₃ (fun m u blk => sampleZ u.length (kptLam d u.length) blk m.length) := by
    have hseg : FP 3 (fun v => ((v 2).drop ((v 0).length * ((v 1).length +
        kptLam d (v 1).length))).take ((v 1).length + kptLam d (v 1).length)) :=
      FP.congr (comp₂ takeU (comp₁ hnΛ (FP.proj 1)) (comp₂ dropU (comp₂ smash₂ (FP.proj 0)
        (comp₁ hnΛ (FP.proj 1))) (FP.proj 2))) (fun v => by simp)
    exact FP.congr (comp₂ append₂ (comp₁ encWord₁ (comp₂ takeU (FP.proj 1) hseg))
      (comp₂ append₂ (comp₁ encWord₁ (comp₂ dropU (FP.proj 1) hseg)) (FP.const 3 [])))
      (fun v => by simp [sampleZ, encList])
  -- the teacher's search, as an optional unary index
  have hP : FP 4 (fun w => chi ((fun m (v : Fin 3 → Word) =>
      g (v 0) (v 1) (sampleZ (v 0).length (kptLam d (v 0).length) (v 2) m) ≠ oneW)
        (w 0).length (fun i => w i.succ))) :=
    (Pred.eq (comp₃ hg (FP.proj 1) (FP.proj 2) (comp₃ hsample (FP.proj 0) (FP.proj 1)
      (FP.proj 3))) (FP.const 4 oneW)).not.congr (fun w => by simp)
  have hfind := findN (k := 3) (P := fun m (v : Fin 3 → Word) =>
    g (v 0) (v 1) (sampleZ (v 0).length (kptLam d (v 0).length) (v 2) m) ≠ oneW) hP
  have hcex0 : FP₃ (fun u W blk => optU ((List.range (unary (kptM r d u.length)).length).find?
      (fun m => decide (g u W (sampleZ u.length (kptLam d u.length) blk m) ≠ oneW)))) :=
    FP.congr (compV₄ hfind (comp₁ hM (FP.proj 0)) (FP.proj 0) (FP.proj 1) (FP.proj 2))
      (fun _ => rfl)
  have hcex : FP₃ (fun u W blk => optU ((List.range (kptM r d u.length)).find?
      (fun m => decide (g u W (sampleZ u.length (kptLam d u.length) blk m) ≠ oneW)))) :=
    FP.congr hcex0 (fun _ => by beta_reduce; rw [length_unary])
  -- one round, on encoded states
  have hround : ∀ i < r, FP₃ (kptRound g t d r i) := by
    intro i hi
    have hW : FP 3 (fun v => t i (v 0) (v 2).tail) := comp₂ (ht i hi) (FP.proj 0)
      (comp₁ tail₁ (FP.proj 2))
    have hblk : FP 3 (fun v => block (v 0).length (kptLam d (v 0).length)
        (kptM r d (v 0).length) (v 1) i) :=
      FP.congr (comp₂ takeU (comp₁ hBk (FP.proj 0)) (comp₂ dropU (comp₂ smash₂
        (FP.const 3 (unary i)) (comp₁ hBk (FP.proj 0))) (FP.proj 1)))
        (fun v => by simp [block])
    have ho := comp₃ hcex (FP.proj 0) hW hblk
    refine FP.congr (ite' (Pred.eq (comp₁ hd₁ (FP.proj 2)) (FP.const 3 [true])) (FP.proj 2)
      (ite' (Pred.eq ho (FP.const 3 [])) (comp₁ (cons₁ true) hW)
        (comp₁ (cons₁ false) (comp₂ append₂ (comp₁ tail₁ (FP.proj 2)) (comp₁ encWord₁
          (comp₃ hsample (comp₁ tail₁ ho) (FP.proj 0) hblk)))))) (fun v => ?_)
    unfold kptRound findCex
    cases (List.range (kptM r d (v 0).length)).find? (fun m => decide (g (v 0)
      (t i (v 0) (v 2).tail) (sampleZ (v 0).length (kptLam d (v 0).length)
        (block (v 0).length (kptLam d (v 0).length) (kptM r d (v 0).length) (v 1) i) m) ≠
          oneW)) <;> simp [optU]
  have hstate : ∀ i ≤ r, FP₂ (fun u ρ => stEnc (studentAux g t u u.length (kptLam d u.length)
      (kptM r d u.length) ρ i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact FP.congr (FP.const 2 [false]) (fun v => by simp [studentAux, stEnc, encList])
    | succ i ih =>
      intro hi
      exact FP.congr (comp₃ (hround i (by omega)) (FP.proj 0) (FP.proj 1) (ih (by omega)))
        (fun v => (stEnc_studentAux_succ g t d r i (v 0) (v 1)).symm)
  have hout : FP₂ (fun u ρ => studentOut g t u u.length (kptLam d u.length) (kptM r d u.length)
      r ρ) :=
    FP.congr (ite' (Pred.eq (comp₁ hd₁ (hstate r le_rfl)) (FP.const 2 [true]))
      (comp₁ tail₁ (hstate r le_rfl)) (FP.const 2 [])) (fun v => by
        unfold studentOut
        obtain ⟨σ, hσ⟩ : ∃ σ, studentAux g t (v 0) (v 0).length (kptLam d (v 0).length)
          (kptM r d (v 0).length) (v 1) r = σ := ⟨_, rfl⟩
        simp only [hσ]
        cases σ <;> simp [stEnc])
  have hB : FP₁ (fun u : Word => unary (kptBlen r d u.length)) :=
    FP.congr (comp₁ unary₁ (comp₂ smash₂ (const₁ (unary r)) hBk)) (fun v => by simp [kptBlen])
  exact FP.congr (comp₂ run (comp₁ (field₁ 0) (comp₂ hout (FP.proj 0) (comp₂ takeU
    (comp₁ hB (FP.proj 0)) (FP.proj 2)))) (FP.proj 1)) (fun v => by
      simp [kptAdv, Cert.decode, g])

theorem sum_take (A L : ℕ) (h : Word → ℕ) :
    ∑ ρ ∈ words (A + L), h (ρ.take A) = 2 ^ L * ∑ ρ ∈ words A, h ρ := by
  classical
  have : ∑ ρ ∈ words (A + L), h (ρ.take A) = ∑ p ∈ words A ×ˢ words L, h p.1 := by
    refine Finset.sum_bij' (fun w _ => (w.take A, w.drop A)) (fun p _ => p.1 ++ p.2) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      have hl := mem_words.1 hw
      simp only [Finset.mem_product, mem_words, List.length_take, List.length_drop, hl]
      exact ⟨by omega, by omega⟩
    · intro p hp
      simp only [Finset.mem_product, mem_words] at hp
      simp [mem_words, hp.1, hp.2]
    · intro w _; exact List.take_append_drop _ _
    · intro p hp
      simp only [Finset.mem_product, mem_words] at hp
      simp [List.take_left' hp.1, List.drop_left' hp.1]
    · intro w _; rfl
  rw [this, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only
  rw [Finset.sum_const, card_words, smul_eq_mul]

theorem proposal_take (g : Word → Word → Word → Word) (t : ℕ → Word → Word → Word) (u : Word)
    (n Λ M : ℕ) (ρ : Word) (i : ℕ) :
    proposal g t u n Λ M (ρ.take (i * (M * (n + Λ)))) i = proposal g t u n Λ M ρ i := by
  unfold proposal
  rw [studentAux_take g t u n Λ M ρ i i le_rfl]

/-- Bernoulli: `(1 − x)^M ≤ 1/(1 + Mx)` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ 1 / (1 + M * x) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : 1 + M * x ≤ (1 + x) ^ M := one_add_mul_le_pow (by linarith) M
  have h2 : (1 - x) ^ M * (1 + x) ^ M ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ M := pow_nonneg (by linarith) M
  nlinarith

end OwfProvability
