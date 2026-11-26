/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.ShiftCert

/-!
# Theorem B (provability): no io-one-wayness + PRGs ⇒ `True₀` proves some `InvAvg(f)`

Suppose some PPT algorithm `A` inverts `f` with probability `≥ n^{-a}` at all large `n`, and the PRG
hypothesis holds. Then there is a **polynomial-time** function `w` with `w(u)` a witness block that
is
correct against every counterexample. The universal sentence `∀u ∀Z, matrix(u, w(u), Z) = 1` is
then true, hence an axiom of `True₀`, and it implies `InvAvg(f)` (`trueZero_proves_aea_of_witness`).

Construction of `w`, in two derandomization steps:
1. `derandomized_inverter`. Let `D(1ⁿ, y)` be the first `A(1ⁿ, y; G₁(s))` over all `O(log n)`-bit
   seeds `s` that is a preimage. For each `x`, the test `r ↦ [f(A(1ⁿ, f x; r)) = f x]` is a small
   circuit, which `G₁` fools. Averaging gives `Pr_x[D inverts] ≥ n^{-a}/2`.
2. `witness_of_detInverter`. Take shifts `r_i = G₂(s_i)` over all seeds; `G₂` fools the tests
   `r ↦ [z ⊕ r ∈ X_D]`. Then every `z` has at least `(μ_D − ε)·t` good shifts, and
   `E(z, j) = (z ⊕ r_{i_j}, i_j)`, `G(x, i) = (x ⊕ r_i, rank of i)` is a slack-free certificate.
   Every object is polynomial-time constructible from `1ⁿ`, using P-uniform circuits for FP
   functions (`uniform_circuits`).

Also here, with no PRG hypothesis: if `f` has a deterministic polynomial-time inverter that succeeds
on **every** image (for every `f ∈ FP` this follows from `P = NP`), then `True₀` proves a member
with
the identity certificate (`invAvg_provable_of_worstCaseInverter`).
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

/-- **Step 1 (derandomized inverter).** If an adversary inverts `f` with probability `≥ n^{-a}` at
all large `n`, then under the PRG hypothesis a deterministic polynomial-time algorithm inverts `f`
on a
`≥ n^{-a}/2` fraction at all large `n`.

Proof: pad the coins to length `m = n^c` with `c ≥ 1`. For each `x`, the test
`r ↦ [f(A(1ⁿ, f x, r)) = f x]` is a hard-wired circuit of size `≤ m^k`. If no seed works for `x`,
the generator's acceptance is `0`, so by fooling `p_x ≤ m^{-k}`. Averaging over `x` gives
`successProb ≤ μ_D + m^{-k}`. -/
theorem derandomized_inverter (hPRG : PRGHypothesis) {f : Word → Word} (hf : FP₁ f)
    (A : Adversary) (a : ℕ) (hA : ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ^ a ≤ successProb f A n) :
    ∃ D : Word → Word → Word, FP₂ D ∧
      ∀ᶠ n : ℕ in Filter.atTop, 1 / (2 * (n : ℝ) ^ a) ≤ detSuccess f D n := by
  classical
  set A' := A.padCoins with hA'def
  set c := A'.coins with hcdef
  have hc : c ≠ 0 := Nat.succ_ne_zero _
  have hA' : ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ^ a ≤ successProb f A' n := by
    filter_upwards [hA, Filter.eventually_ge_atTop 1] with n h1 h2
    rwa [hA'def, successProb_padCoins f A h2]
  obtain ⟨e, he⟩ := circuit_of_fp₂_pred (fp₂_invTest hf A'.fp)
  set k := 2 * e + a + 1 with hk
  obtain ⟨G, b, hG, hfool⟩ := hPRG k
  refine ⟨seedSearch f A'.run G b c, fp₂_seedSearch hf A'.fp hG b c, ?_⟩
  have hm : Filter.Tendsto (fun n : ℕ => n ^ c) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop hc
  filter_upwards [hA', hm.eventually hfool, Filter.eventually_ge_atTop 3] with n hsucc hF hn3
  set m := n ^ c with hmdef
  set ℓ := seedLen b m with hℓ
  set D := seedSearch f A'.run G b c with hD
  have hnm : n ≤ m := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ c := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 hc)
  have hm3 : 3 ≤ m := le_trans hn3 hnm
  -- per-`x` bound for the points where `D` fails
  have hfail : ∀ x ∈ words n, ¬ f (D (unary n) (f x)) = f x →
      (((words m).filter (fun r => f (A'.run (unary n) (f x) r) = f x)).card : ℝ) ≤
        2 ^ m / (m : ℝ) ^ k := by
    intro x hx hnot
    have hxl : x.length = n := mem_words.1 hx
    obtain ⟨C, hCs, hCe⟩ := he n m
    set Cx := C.hardwire x
    have hsize : Cx.size ≤ m ^ k := by
      rw [Circuit.size_hardwire]
      have h2 : n + m + 2 ≤ m ^ 2 := by nlinarith
      refine le_trans hCs (le_trans (Nat.pow_le_pow_left h2 e) ?_)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hCx : ∀ r, r.length = m → (Cx.eval r = oneW ↔ f (A'.run (unary n) (f x) r) = f x) := by
      intro r hr
      rw [Circuit.eval_hardwire, hCe x r hxl hr, invTest_eq_one, hxl]
    have hgap := hF.2 Cx hsize
    have hgen : genAcceptProb Cx (G (unary m)) ℓ = 0 := by
      unfold genAcceptProb probW
      rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero, zero_div]
      intro s hs hacc
      rw [hCx _ (hF.1 s hs)] at hacc
      apply hnot
      simp only [hD, seedSearch, length_unary]
      cases hfind : (wordsList (seedLen b (n ^ c))).find?
          (fun s => decide (f (A'.run (unary n) (f x) (G (unary (n ^ c)) s)) = f x)) with
      | some s' =>
        have := List.find?_some hfind
        simpa using this
      | none =>
        have := List.find?_eq_none.1 hfind s (mem_wordsList.2 (mem_words.1 hs))
        exact absurd hacc (by simpa using this)
    have hacc : acceptProb Cx m =
        (((words m).filter (fun r => f (A'.run (unary n) (f x) r) = f x)).card : ℝ) / 2 ^ m := by
      unfold acceptProb probW
      rw [Finset.filter_congr fun r hr => hCx r (mem_words.1 hr)]
    rw [hgen, hacc, zero_sub, abs_neg, abs_div, abs_of_nonneg (by positivity),
      abs_of_pos (by positivity)] at hgap
    rw [div_le_iff₀ (by positivity)] at hgap
    calc _ ≤ 1 / (m : ℝ) ^ k * 2 ^ m := hgap
      _ = 2 ^ m / (m : ℝ) ^ k := by ring
  -- averaging
  set S := (words n).filter (fun x => f (D (unary n) (f x)) = f x) with hS
  have hsum : (((words n ×ˢ words m).filter
        (fun p => f (A'.run (unary n) (f p.1) p.2) = f p.1)).card : ℝ) ≤
      S.card * 2 ^ m + 2 ^ n * (2 ^ m / (m : ℝ) ^ k) := by
    rw [card_filter_product (P := fun x r => f (A'.run (unary n) (f x) r) = f x)]
    push_cast
    calc (∑ x ∈ words n, ((((words m).filter
            (fun r => f (A'.run (unary n) (f x) r) = f x)).card : ℕ) : ℝ))
        ≤ ∑ x ∈ words n, (if f (D (unary n) (f x)) = f x then (2 : ℝ) ^ m
            else 2 ^ m / (m : ℝ) ^ k) := by
          apply Finset.sum_le_sum
          intro x hx
          split_ifs with h
          · have := Finset.card_filter_le (words m)
              (fun r => f (A'.run (unary n) (f x) r) = f x)
            rw [card_words] at this
            exact_mod_cast this
          · exact hfail x hx h
      _ = S.card * 2 ^ m +
            ((words n).filter (fun x => ¬ f (D (unary n) (f x)) = f x)).card *
              (2 ^ m / (m : ℝ) ^ k) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ S.card * 2 ^ m + 2 ^ n * (2 ^ m / (m : ℝ) ^ k) := by
          gcongr
          have := Finset.card_filter_le (words n) (fun x => ¬ f (D (unary n) (f x)) = f x)
          rw [card_words] at this
          exact_mod_cast this
  have hsp : successProb f A' n ≤ detSuccess f D n + 1 / (m : ℝ) ^ k := by
    unfold successProb detSuccess probW
    rw [← hcdef, ← hmdef, ← hS]
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ S.card * 2 ^ m + 2 ^ n * (2 ^ m / (m : ℝ) ^ k) := hsum
      _ = (S.card / 2 ^ n + 1 / (m : ℝ) ^ k) * 2 ^ (n + m) := by
          rw [pow_add]; field_simp; ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have herr : 1 / (m : ℝ) ^ k ≤ 1 / (2 * (n : ℝ) ^ a) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (n : ℝ) ^ k ≤ (m : ℝ) ^ k := by
      gcongr
    have h2 : 2 * (n : ℝ) ^ a ≤ (n : ℝ) ^ k := by
      have : (n : ℝ) ^ k = (n : ℝ) ^ a * (n : ℝ) ^ (2 * e + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have : (2 : ℝ) ≤ (n : ℝ) ^ (2 * e + 1) := by
        calc (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ (2 * e + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left this (pow_pos hnpos a).le]
    linarith
  have : 1 / (n : ℝ) ^ a = 1 / (2 * (n : ℝ) ^ a) + 1 / (2 * (n : ℝ) ^ a) := by
    field_simp; ring
  linarith

/-- Arithmetic facts about the shift count `t = 2^{b(⌊log₂ n⌋ + 1)}`. -/
theorem numShifts_le {b n : ℕ} (hn : 2 ≤ n) : numShifts b n ≤ n ^ (2 * b) := by
  unfold numShifts seedLen
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (b * (Nat.log 2 n + 1)) = (2 * 2 ^ Nat.log 2 n) ^ b := by
        rw [mul_comm b, pow_mul, pow_succ, mul_comm]
    _ ≤ (n * n) ^ b := Nat.pow_le_pow_left (by nlinarith) b
    _ = n ^ (2 * b) := by rw [← pow_two, ← pow_mul]

theorem idxWidth_numShifts_le {b n : ℕ} (hn : 2 ≤ n) :
    idxWidth (numShifts b n) ≤ b * (n + 1) + 1 := by
  unfold idxWidth numShifts
  have hlog : Nat.log 2 n ≤ n :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_log_le_self 2 (by omega))
  have : Nat.size (2 ^ seedLen b n) ≤ seedLen b n + 1 :=
    Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold seedLen at this
  calc _ ≤ b * (Nat.log 2 n + 1) + 1 := this
    _ ≤ b * (n + 1) + 1 := by gcongr

/-- **Step 2 (shift certificate).** A deterministic average-case inverter and PRGs give a
polynomial-time witness function for a slack-free member of the family. It uses the FP facts
S1.5–S1.9, `circuit_of_fp₂_pred` and `uniform_circuits`. -/
theorem witness_of_detInverter (hPRG : PRGHypothesis) {f : Word → Word} (hf : FP₁ f)
    {D : Word → Word → Word} (hD : FP₂ D) (a : ℕ)
    (hμ : ∀ᶠ n : ℕ in Filter.atTop, 1 / (2 * (n : ℝ) ^ a) ≤ detSuccess f D n) :
    ∃ (c d n₀ : ℕ) (w : Word → Word), FP₁ w ∧
      ∀ u Z, matrixFun f c d n₀ (fun _ => 0) u (w u) Z = oneW := by
  classical
  obtain ⟨pf, hpf⟩ := FP.length_le₁ hf
  obtain ⟨eT, heT⟩ := circuit_of_fp₂_pred (fp₂_xorTest hf hD)
  obtain ⟨G, b, hG, hfool⟩ := hPRG (2 * eT + a + 2)
  obtain ⟨BC, eC, hBC, hCs⟩ := uniform_circuits (fp₂_unaryLength hD)
  obtain ⟨BE, eE, hBE, hEs⟩ := uniform_circuits (fp₂_certE hf hD hG b)
  obtain ⟨BG, eG, hBG, hGs⟩ := uniform_circuits (fp₂_certG hf hD hG b)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hμ.and hfool)
  refine ⟨a + 2 + 2 * (pf + 2) * eC, 2 * (eE + eG + b) + 1, max N₁ (b + 8),
    certWitness BC BE BG pf a b, fp₁_certWitness hBC hBE hBG pf a b, ?_⟩
  intro u Z
  rw [matrixFun_eq_one]
  intro hn
  obtain ⟨hμn, hF⟩ := hN₁ u.length (le_trans (le_max_left _ _) hn)
  have hnb : b + 8 ≤ u.length := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ u.length := by omega
  have hq1 : 1 ≤ 4 * u.length ^ a := by
    have := Nat.one_le_pow a u.length (by omega); omega
  have ht1 : 1 ≤ numShifts b u.length := Nat.one_le_two_pow
  have htn : numShifts b u.length ≤ u.length ^ (2 * b) := numShifts_le hn2
  have hLb := idxWidth_numShifts_le (b := b) hn2
  have hsq : 1 + u.length + idxWidth (numShifts b u.length) + u.length + 2 ≤ u.length ^ 2 := by
    nlinarith
  have hdec : Cert.decode (certWitness BC BE BG pf a b u) =
      ⟨Circuit.decode (BC u (unary ((u.length + 2) ^ pf))), numShifts b u.length,
        (numShifts b u.length + 4 * u.length ^ a - 1) / (4 * u.length ^ a),
        Circuit.decode (BE u (unary (u.length + idxWidth (numShifts b u.length)))),
        Circuit.decode (BG u (unary (1 + u.length + idxWidth (numShifts b u.length))))⟩ := by
    simp only [Cert.decode, certWitness, field_encList, ofBin_natBin, List.getD_cons_zero,
      List.getD_cons_succ]
  rw [hdec]
  have hkq := ceilDiv_le_mul (numShifts b u.length) _ hq1
  have hkle := fun s (hs : numShifts b u.length ≤ s * (4 * u.length ^ a)) =>
    ceilDiv_le_of (numShifts b u.length) _ s hq1 hs
  have hqc : 4 * u.length ^ a ≤ u.length ^ (a + 2 + 2 * (pf + 2) * eC) :=
    le_trans (four_mul_pow_le hn2) (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨⟨?_, ht1, le_trans htn (Nat.pow_le_pow_right (by omega) (by omega)), ?_, ?_,
    hkle _ (Nat.le_mul_of_pos_right _ hq1), le_trans hkq (Nat.mul_le_mul_left _ hqc)⟩, ?_⟩
  · refine le_trans (hCs u _).1 ?_
    have h1 : u.length + (u.length + 2) ^ pf + 2 ≤ (u.length + 2) ^ (pf + 2) := by
      have := Nat.one_le_pow pf (u.length + 2) (by omega)
      rw [pow_add]; nlinarith
    have h2 : (u.length + 2) ^ (pf + 2) ≤ (u.length ^ 2) ^ (pf + 2) :=
      Nat.pow_le_pow_left (by nlinarith) _
    calc (u.length + (u.length + 2) ^ pf + 2) ^ eC ≤ ((u.length ^ 2) ^ (pf + 2)) ^ eC :=
          Nat.pow_le_pow_left (le_trans h1 h2) _
      _ = u.length ^ (2 * (pf + 2) * eC) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · exact le_trans (hEs u _).1 (pow_two_le (by omega) (by omega) (by omega))
  · exact le_trans (hGs u _).1 (pow_two_le (by omega) (by omega) (by omega))
  intro hz hj
  simp only at hj
  -- many good shifts
  obtain ⟨CT, hCTs, hCTe⟩ := heT u.length u.length
  have hsz : (u.length + u.length + 2) ^ eT ≤ u.length ^ (2 * eT + a + 2) :=
    pow_two_le (by omega) (by omega) (by nlinarith)
  have hmany := goodShifts_mul_ge (u := u) (z := field Z 0) hF hCTs hCTe hsz hμn
    (err_bound hn2) (by omega) rfl hz
  have hjS := lt_of_lt_of_le hj (hkle _ hmany)
  obtain ⟨i, hit, hgood, hrank⟩ :=
    exists_rankBelow (GoodShift f D G b u (field Z 0)) _ _ hjS
  have hit2 : i < 2 ^ idxWidth (numShifts b u.length) := lt_two_pow_idxWidth hit
  have hj2 : ofBin (field Z 1) < 2 ^ idxWidth (numShifts b u.length) :=
    lt_two_pow_idxWidth (lt_of_lt_of_le hj (hkle _ (Nat.le_mul_of_pos_right _ hq1)))
  have hrl : (shiftAt G b u i).length = u.length :=
    hF.1 _ (mem_words.2 (length_fixBin _ _))
  have hxl : (xorW (field Z 0) (shiftAt G b u i)).length = u.length := by
    rw [length_xorW, hz, hrl, min_self]
  have hEout : (Circuit.decode (BE u (unary (u.length + idxWidth (numShifts b u.length))))).run
      (field Z 0 ++ fixBin (idxWidth (numShifts b u.length)) (ofBin (field Z 1))) =
      true :: (xorW (field Z 0) (shiftAt G b u i) ++
        fixBin (idxWidth (numShifts b u.length)) i) := by
    rw [(hEs u _).2 _ (by simp [hz]), certE_eq hz hj2 hit hgood hrank]
  simp only [CertOK]
  rw [hEout]
  have hdrop1 : (true :: (xorW (field Z 0) (shiftAt G b u i) ++
      fixBin (idxWidth (numShifts b u.length)) i)).drop (1 + u.length) =
        fixBin (idxWidth (numShifts b u.length)) i := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_left' hxl]
  have htake1 : ((true :: (xorW (field Z 0) (shiftAt G b u i) ++
      fixBin (idxWidth (numShifts b u.length)) i)).drop 1).take u.length =
        xorW (field Z 0) (shiftAt G b u i) := by
    rw [List.drop_one, List.tail_cons, List.take_left' hxl]
  rw [hdrop1, htake1, ofBin_fixBin, Nat.mod_eq_of_lt hit2]
  have hol : (true :: (xorW (field Z 0) (shiftAt G b u i) ++
      fixBin (idxWidth (numShifts b u.length)) i)).length =
        1 + u.length + idxWidth (numShifts b u.length) := by
    simp only [List.length_cons, List.length_append, length_fixBin, hxl]; omega
  refine ⟨?_, hol, hit, Or.inl ⟨rfl, ?_⟩⟩
  · rw [(hGs u _).2 _ hol.le, certG_eq hz hrl hit2, hrank]
  · unfold Inverts
    have hfl : (f (xorW (field Z 0) (shiftAt G b u i))).length ≤ (u.length + 2) ^ pf := by
      have := hpf (xorW (field Z 0) (shiftAt G b u i)); rwa [hxl] at this
    rw [(hCs u _).2 _ hfl]
    exact hgood

/-- A failure of io one-wayness gives an adversary with polynomial success at all large `n`. -/
theorem exists_adversary_of_not_ioStrongOWF {f : Word → Word} (hf : FP₁ f)
    (h : ¬ IoStrongOWF f) :
    ∃ (A : Adversary) (a : ℕ), ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ^ a ≤ successProb f A n := by
  simp only [IoStrongOWF, not_and, not_forall, Filter.not_frequently, not_lt] at h
  obtain ⟨A, a, hA⟩ := h hf
  exact ⟨A, a, hA⟩

/-- **Theorem B.** Assume the PRG hypothesis. If `f ∈ FP` is not io strongly one-way, then `True₀`
proves some member of `InvAvg(f)` (with slack `0`). -/
theorem invAvg_provable_of_not_ioStrongOWF (hPRG : PRGHypothesis) {f : Word → Word}
    (hf : FP₁ f) (h : ¬ IoStrongOWF f) : ¬ InvAvgUnprovable f hf := by
  obtain ⟨A, a, hA⟩ := exists_adversary_of_not_ioStrongOWF hf h
  obtain ⟨D, hD, hμ⟩ := derandomized_inverter hPRG hf A a hA
  obtain ⟨c, d, n₀, w, hw, hwit⟩ := witness_of_detInverter hPRG hf hD a hμ
  intro hun
  exact hun c d n₀ (fun _ => 0) (zeroSlack_admissible c)
    (trueZero_proves_aea_of_witness _ _ w hw hwit)

/-- The identity certificate: from a worst-case polynomial-time inverter, a polynomial-time
witness function (`t = k = 1`). It uses the FP facts S1.12–S1.14 and `uniform_circuits`. -/
theorem witness_of_worstCaseInverter {f : Word → Word} (hf : FP₁ f) {D : Word → Word → Word}
    (hD : FP₂ D) (hinv : ∀ x, f (D (unary x.length) (f x)) = f x) :
    ∃ (c d n₀ : ℕ) (w : Word → Word), FP₁ w ∧
      ∀ u Z, matrixFun f c d n₀ (fun _ => 0) u (w u) Z = oneW := by
  classical
  obtain ⟨pf, hpf⟩ := FP.length_le₁ hf
  obtain ⟨BC, eC, hBC, hCs⟩ := uniform_circuits (fp₂_unaryLength hD)
  obtain ⟨BE, eE, hBE, hEs⟩ := uniform_circuits fp₂_idE
  obtain ⟨BG, eG, hBG, hGs⟩ := uniform_circuits fp₂_idG
  refine ⟨2 * (pf + 2) * eC, 2 * (eE + eG) + 1, 8, idWitness BC BE BG pf,
    fp₁_idWitness hBC hBE hBG pf, ?_⟩
  intro u Z
  rw [matrixFun_eq_one]
  intro hn
  have hn2 : 2 ≤ u.length := by omega
  have hdec : Cert.decode (idWitness BC BE BG pf u) =
      ⟨Circuit.decode (BC u (unary ((u.length + 2) ^ pf))), 1, 1,
        Circuit.decode (BE u (unary (u.length + 1))),
        Circuit.decode (BG u (unary (u.length + 2)))⟩ := by
    simp only [Cert.decode, idWitness, field_encList, ofBin_natBin, List.getD_cons_zero,
      List.getD_cons_succ]
  rw [hdec]
  have hW1 : idxWidth 1 = 1 := by simp [idxWidth]
  have hnc : 1 ≤ u.length ^ (2 * (pf + 2) * eC) := Nat.one_le_pow _ _ (by omega)
  refine ⟨⟨?_, le_rfl, Nat.one_le_pow _ _ (by omega), ?_, ?_, le_rfl, by simpa using hnc⟩, ?_⟩
  · refine le_trans (hCs u _).1 ?_
    have h1 : u.length + (u.length + 2) ^ pf + 2 ≤ (u.length + 2) ^ (pf + 2) := by
      have hX := Nat.one_le_pow pf (u.length + 2) (by omega)
      have ha := Nat.mul_le_mul_right ((u.length + 2) ^ 2) hX
      have hb := Nat.mul_le_mul_left ((u.length + 2) ^ pf)
        (show 4 ≤ (u.length + 2) ^ 2 by nlinarith)
      rw [pow_add]; nlinarith
    have h2 : (u.length + 2) ^ (pf + 2) ≤ (u.length ^ 2) ^ (pf + 2) :=
      Nat.pow_le_pow_left (by nlinarith) _
    calc (u.length + (u.length + 2) ^ pf + 2) ^ eC ≤ ((u.length ^ 2) ^ (pf + 2)) ^ eC :=
          Nat.pow_le_pow_left (le_trans h1 h2) _
      _ = u.length ^ (2 * (pf + 2) * eC) := by ring
  · exact le_trans (hEs u _).1 (pow_two_le (by omega) (by omega) (by nlinarith))
  · exact le_trans (hGs u _).1 (pow_two_le (by omega) (by omega) (by nlinarith))
  intro hz hj
  simp only at hj
  have hj0 : ofBin (field Z 1) = 0 := by omega
  rw [hj0, hW1]
  simp only [CertOK]
  have hfx : fixBin 1 0 = [false] := rfl
  rw [hfx]
  have hEout : (Circuit.decode (BE u (unary (u.length + 1)))).run (field Z 0 ++ [false]) =
      true :: (field Z 0 ++ [false]) := by
    rw [(hEs u _).2 _ (by simp [hz]), idE, List.take_left' hz]
  rw [hEout]
  have hdrop : (true :: (field Z 0 ++ [false])).drop (1 + u.length) = [false] := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_left' hz]
  have htake : ((true :: (field Z 0 ++ [false])).drop 1).take u.length = field Z 0 := by
    rw [List.drop_one, List.tail_cons, List.take_left' hz]
  rw [hdrop, htake]
  have hol : (true :: (field Z 0 ++ [false])).length = 1 + u.length + 1 := by
    simp only [List.length_cons, List.length_append, List.length_nil, hz]; omega
  refine ⟨?_, hol, by simp [ofBin], Or.inl ⟨rfl, ?_⟩⟩
  · rw [(hGs u _).2 _ (by omega), idG, htake]
  · unfold Inverts
    have hfl : (f (field Z 0)).length ≤ (u.length + 2) ^ pf := by
      have := hpf (field Z 0); rwa [hz] at this
    rw [(hCs u _).2 _ hfl, ← hz]
    exact hinv _

/-- **Worst-case inverters give provability (no hypothesis).** If a polynomial-time `D` inverts `f`
on every image, `True₀` proves a member of `InvAvg(f)`. Informally (not formalized: P and NP are not
defined in this development), for `f ∈ FP` such a `D` exists if `P = NP` (search-to-decision), so
`InvAvgUnprovable f` implies `P ≠ NP`. -/
theorem invAvg_provable_of_worstCaseInverter {f : Word → Word} (hf : FP₁ f)
    {D : Word → Word → Word} (hD : FP₂ D) (hinv : ∀ x, f (D (unary x.length) (f x)) = f x) :
    ¬ InvAvgUnprovable f hf := by
  obtain ⟨c, d, n₀, w, hw, hwit⟩ := witness_of_worstCaseInverter hf hD hinv
  intro hun
  exact hun c d n₀ (fun _ => 0) (zeroSlack_admissible c)
    (trueZero_proves_aea_of_witness _ _ w hw hwit)

end OwfProvability
