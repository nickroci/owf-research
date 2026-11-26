/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Sampling

/-!
# Theorem A (unprovability): io-one-wayness ⇒ `True₀` proves no `InvAvg(f)`

If `f` is an io strongly one-way function, no member of the family `InvAvg(f)` is provable in
`True₀`. Given KPT witnessing, a proof would yield a true KPT disjunction, and the disjunction
yields a uniform PPT inverter (`ppt_inverter_of_kpt`):

* at length `n`, play the KPT student on `u = 1ⁿ`;
* answer each proposed witness block `W_i` with a **sampled** counterexample: draw polynomially
  many uniform `(z, j)` and return the first at which the matrix fails;
* if none is found, stop and use `C_i`.

By Lemma D (`card_good_le`), a block whose circuit inverts on less than about `(5/8)·n^{-c}` is
refuted by a uniform sample with probability `≥ 1/4`. So stopping on a bad block is exponentially
unlikely. Running through all `r` rounds without stopping is impossible, because the disjunction is
true. Applying the output circuit to the challenge gives success `≥ n^{-c}/2` at all large `n`,
which
contradicts io one-wayness.

This is the template of Carmosino–Kabanets–Kolokolova–Oliveira (FOCS 2021, §5): a refuter that
answers equivalence queries. Here the refuter is the OWF's own sampler, and random examples replace
equivalence queries.
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

theorem kptBlen_le {r d n : ℕ} (hn : 80 * r * r + 2 ≤ n) : kptBlen r d n ≤ n ^ (2 * d + 3) := by
  unfold kptBlen kptM kptLam
  have hn2 : 2 ≤ n := by omega
  have hsz : Nat.size (n ^ d) ≤ n ^ d := Nat.size_le.2 Nat.lt_two_pow_self
  have h1 : n + Nat.size (n ^ d) ≤ n ^ (d + 2) := by
    have a1 : n ≤ n ^ (d + 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : n ^ d ≤ n ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : n ^ (d + 2) = n ^ (d + 1) * n := by ring
    nlinarith
  calc r * (40 * r * n ^ d * (n + Nat.size (n ^ d)))
      ≤ r * (40 * r * n ^ d * n ^ (d + 2)) := by gcongr
    _ = (40 * r * r) * n ^ (2 * d + 2) := by ring
    _ ≤ n * n ^ (2 * d + 2) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n ^ (2 * d + 3) := by ring

/-- **The sampling inverter.** A true KPT disjunction for the matrix of `InvAvg(f)` gives a PPT
algorithm that inverts `f` with probability `≥ n^{-c}/2` at all large `n`. (FP-ness of the
adversary is `fp₃_kptAdv`, formerly S1.10.) -/
theorem ppt_inverter_of_kpt {f : Word → Word} (hf : FP₁ f) {c d n₀ : ℕ} {slack : ℕ → ℕ}
    (hs : AdmissibleSlack c slack) {r : ℕ} {t : ℕ → Word → Word → Word}
    (hK : KPTDisjunction (matrixFun f c d n₀ slack) r t) :
    ∃ A : Adversary, ∀ᶠ n : ℕ in Filter.atTop, 1 / (2 * (n : ℝ) ^ c) ≤ successProb f A n := by
  classical
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · obtain ⟨i, hi, -⟩ := hK.2 [] (fun _ => []); omega
    · exact h
  refine ⟨⟨kptAdv f c d n₀ slack r t, 2 * d + 3, fp₃_kptAdv hf hs hK.1⟩, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max n₀ (80 * r * r + 2))] with n hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnr : 80 * r * r + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  set g := matrixFun f c d n₀ slack with hg
  set Λ := kptLam d n with hΛ
  set M := kptM r d n with hM
  set Bk := M * (n + Λ) with hBk
  set Blen := kptBlen r d n with hBlen
  have hBlenBk : Blen = r * Bk := rfl
  set Cof : Word → Circuit := fun ρ' =>
    (Cert.decode (studentOut g t (unary n) n Λ M r ρ')).C with hCof
  set h : Word → ℕ := fun ρ' => ((words n).filter (Inverts f (Cof ρ'))).card with hh
  -- the success probability as an average over coin prefixes
  obtain ⟨L, hL⟩ : ∃ L, n ^ (2 * d + 3) = Blen + L :=
    ⟨_, (Nat.add_sub_cancel' (kptBlen_le hnr)).symm⟩
  have hsp : successProb f ⟨kptAdv f c d n₀ slack r t, 2 * d + 3, fp₃_kptAdv hf hs hK.1⟩ n =
      (∑ ρ' ∈ words Blen, (h ρ' : ℝ)) / 2 ^ (n + Blen) := by
    unfold successProb
    simp only
    rw [Finset.card_filter, Finset.sum_product_right, hL]
    have : ∀ ρ ∈ words (Blen + L), (∑ x ∈ words n,
        if f (kptAdv f c d n₀ slack r t (unary n) (f x) ρ) = f x then 1 else 0) =
          h (ρ.take Blen) := by
      intro ρ _
      simp only [hh, Finset.card_filter, Inverts, hCof, kptAdv, length_unary]
      rfl
    rw [Finset.sum_congr rfl this, sum_take]
    push_cast
    rw [pow_add, pow_add]
    have : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp
    ring
  rw [hsp]
  -- good and poor coin prefixes
  set Good : Word → Prop := fun W => Syn c d n (Cert.decode W) ∧
    5 * 2 ^ n ≤ 8 * n ^ c * ((words n).filter (Inverts f (Cert.decode W).C)).card with hGood
  set x : ℝ := 1 / (8 * (n : ℝ) ^ d) with hx
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn1)
    linarith
  have hMx : (M : ℝ) * x = 5 * r := by
    rw [hM, hx, kptM]; push_cast; field_simp; ring
  have hmiss : ∀ W, ¬ Good W →
      (((words Bk).filter (fun blk => findCex g (unary n) n Λ M W blk = none)).card : ℝ) ≤
        (1 - x) ^ M * 2 ^ Bk := by
    intro W hW
    have := card_miss_le (f := f) (d := d) (n₀ := n₀) hs (u := unary n) (W := W)
      (by simpa using hn0) (by simpa using hn1) (by simpa [hGood] using hW) M
    simp only [length_unary] at this
    calc _ ≤ ((1 - 1 / (8 * (n : ℝ) ^ d)) * 2 ^ (n + Nat.size (n ^ d))) ^ M := this
      _ = (1 - x) ^ M * 2 ^ Bk := by
          rw [mul_pow, ← pow_mul, hBk, hΛ, kptLam, mul_comm M]
  -- the poor event, round by round
  set E : ℕ → Finset Word := fun i => (words Blen).filter (fun ρ' =>
    ¬ Good (proposal g t (unary n) n Λ M (ρ'.take (i * Bk)) i) ∧
      findCex g (unary n) n Λ M (proposal g t (unary n) n Λ M (ρ'.take (i * Bk)) i)
        ((ρ'.drop (i * Bk)).take Bk) = none) with hE
  have hEcard : ∀ i < r, ((E i).card : ℝ) ≤ (1 - x) ^ M * 2 ^ Blen := by
    intro i hi
    have hsplit : Blen = i * Bk + Bk + (r - i - 1) * Bk := by
      rw [hBlenBk]
      have : r = i + 1 + (r - i - 1) := by omega
      conv_lhs => rw [this]
      ring
    have hc := card_split_block (i * Bk) Bk ((r - i - 1) * Bk) (fun pre blk =>
      ¬ Good (proposal g t (unary n) n Λ M pre i) ∧
        findCex g (unary n) n Λ M (proposal g t (unary n) n Λ M pre i) blk = none)
    have hEi : E i = (words (i * Bk + Bk + (r - i - 1) * Bk)).filter (fun ρ' =>
        ¬ Good (proposal g t (unary n) n Λ M (ρ'.take (i * Bk)) i) ∧
          findCex g (unary n) n Λ M (proposal g t (unary n) n Λ M (ρ'.take (i * Bk)) i)
            ((ρ'.drop (i * Bk)).take Bk) = none) := by
      rw [hE]; simp only; rw [← hsplit]
    rw [hEi, hc]
    push_cast
    have hterm : ∀ pre ∈ words (i * Bk), ((((words Bk).filter (fun blk =>
        ¬ Good (proposal g t (unary n) n Λ M pre i) ∧
          findCex g (unary n) n Λ M (proposal g t (unary n) n Λ M pre i) blk = none)).card : ℕ)
          : ℝ) ≤ (1 - x) ^ M * 2 ^ Bk := by
      intro pre _
      by_cases hgd : Good (proposal g t (unary n) n Λ M pre i)
      · rw [Finset.filter_false_of_mem (fun blk _ hb => hb.1 hgd)]
        simp only [Finset.card_empty, Nat.cast_zero]
        have : (0 : ℝ) ≤ 1 - x := by linarith
        positivity
      · calc _ = (((words Bk).filter (fun blk => findCex g (unary n) n Λ M
                (proposal g t (unary n) n Λ M pre i) blk = none)).card : ℝ) := by
              congr 2
              exact Finset.filter_congr fun blk _ => by simp [hgd]
          _ ≤ _ := hmiss _ hgd
    calc (∑ pre ∈ words (i * Bk), ((((words Bk).filter _).card : ℕ) : ℝ)) * 2 ^ ((r - i - 1) * Bk)
        ≤ (∑ _pre ∈ words (i * Bk), (1 - x) ^ M * 2 ^ Bk) * 2 ^ ((r - i - 1) * Bk) := by
          gcongr with pre hpre
          exact hterm pre hpre
      _ = (1 - x) ^ M * 2 ^ Blen := by
          rw [Finset.sum_const, card_words, nsmul_eq_mul, hsplit]
          push_cast
          rw [pow_add, pow_add]
          ring
  -- every poor prefix lies in some `E i`
  have hpoor_sub : (words Blen).filter (fun ρ' => ¬ Good (studentOut g t (unary n) n Λ M r ρ')) ⊆
      (Finset.range r).biUnion E := by
    intro ρ' hρ'
    obtain ⟨hρw, hng⟩ := Finset.mem_filter.1 hρ'
    obtain ⟨W, hW⟩ := studentAux_stops hK (unary n) n Λ M ρ'
    obtain ⟨i, hi, hWi, hmissi⟩ := studentAux_inr hW
    have hout : studentOut g t (unary n) n Λ M r ρ' = W := by simp [studentOut, hW]
    rw [hout, hWi] at hng
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_filter.2 ⟨hρw, ?_⟩⟩
    rw [proposal_take]
    exact ⟨hng, hmissi⟩
  have hpoor : (((words Blen).filter
      (fun ρ' => ¬ Good (studentOut g t (unary n) n Λ M r ρ'))).card : ℝ) ≤
        r * ((1 - x) ^ M * 2 ^ Blen) := by
    calc _ ≤ (((Finset.range r).biUnion E).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hpoor_sub
      _ ≤ ∑ i ∈ Finset.range r, ((E i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range r, (1 - x) ^ M * 2 ^ Blen :=
          Finset.sum_le_sum fun i hi => hEcard i (Finset.mem_range.1 hi)
      _ = r * ((1 - x) ^ M * 2 ^ Blen) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hber : (1 - x) ^ M ≤ 1 / (1 + 5 * r) := by
    have := one_sub_pow_le hx0 hx1 M; rwa [hMx] at this
  have hrr : (r : ℝ) * (1 / (1 + 5 * r)) ≤ 1 / 5 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- the good prefixes carry the success
  have hsplit_good : ((words Blen).card : ℝ) =
      ((words Blen).filter (fun ρ' => Good (studentOut g t (unary n) n Λ M r ρ'))).card +
      ((words Blen).filter (fun ρ' => ¬ Good (studentOut g t (unary n) n Λ M r ρ'))).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have hgoodsum : (((words Blen).filter
      (fun ρ' => Good (studentOut g t (unary n) n Λ M r ρ'))).card : ℝ) * (5 * 2 ^ n) ≤
        (∑ ρ' ∈ words Blen, (h ρ' : ℝ)) * (8 * (n : ℝ) ^ c) := by
    calc _ = ∑ ρ' ∈ (words Blen).filter (fun ρ' => Good (studentOut g t (unary n) n Λ M r ρ')),
          (5 * 2 ^ n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ρ' ∈ (words Blen).filter (fun ρ' => Good (studentOut g t (unary n) n Λ M r ρ')),
          (h ρ' : ℝ) * (8 * (n : ℝ) ^ c) := by
          apply Finset.sum_le_sum
          intro ρ' hρ'
          have := (Finset.mem_filter.1 hρ').2.2
          have : ((5 * 2 ^ n : ℕ) : ℝ) ≤ ((8 * n ^ c * h ρ' : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
      _ ≤ ∑ ρ' ∈ words Blen, (h ρ' : ℝ) * (8 * (n : ℝ) ^ c) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (∑ ρ' ∈ words Blen, (h ρ' : ℝ)) * (8 * (n : ℝ) ^ c) := by rw [Finset.sum_mul]
  rw [card_words] at hsplit_good
  push_cast at hsplit_good
  have hncpos : (0 : ℝ) < (n : ℝ) ^ c := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have h2B : (0 : ℝ) < 2 ^ Blen := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  have hpoor' : (((words Blen).filter
      (fun ρ' => ¬ Good (studentOut g t (unary n) n Λ M r ρ'))).card : ℝ) ≤ 2 ^ Blen / 5 := by
    calc _ ≤ r * ((1 - x) ^ M * 2 ^ Blen) := hpoor
      _ ≤ r * (1 / (1 + 5 * r) * 2 ^ Blen) := by gcongr
      _ = (r * (1 / (1 + 5 * r))) * 2 ^ Blen := by ring
      _ ≤ 1 / 5 * 2 ^ Blen := by gcongr
      _ = 2 ^ Blen / 5 := by ring
  nlinarith

/-- **Theorem A.** Assume KPT witnessing. If `f` is an io strongly one-way function, then `True₀`
proves no member of `InvAvg(f)`. -/
theorem invAvgUnprovable_of_ioStrongOWF (hKPT : KPTWitnessing) {f : Word → Word}
    (howf : IoStrongOWF f) : InvAvgUnprovable f howf.1 := by
  intro c d n₀ slack hs hprov
  obtain ⟨r, t, hK⟩ := hKPT _ _ hprov
  obtain ⟨A, hA⟩ := ppt_inverter_of_kpt howf.1 hs hK
  obtain ⟨n, hlt, hge, hn3⟩ :=
    ((howf.2 A (c + 1)).and_eventually (hA.and (Filter.eventually_ge_atTop 3))).exists
  have hnpos : (0 : ℝ) < (n : ℝ) ^ c := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have key : 1 / (n : ℝ) ^ (c + 1) ≤ 1 / (2 * (n : ℝ) ^ c) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  linarith

end OwfProvability
