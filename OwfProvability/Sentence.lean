/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.OWF
import OwfProvability.PV
import OwfProvability.CircuitFP

/-!
# The average-case inverter sentences `InvAvg`

For `f ∈ FP` we formalize, as one `∀∃∀` sentence of `L_PV`, the statement

> for every length `n ≥ n₀` there is a circuit `C` of size `≤ nᶜ` that inverts `f` on at least an
> `n^{-c}` fraction of `{0,1}ⁿ`,

on the Log scale (the outer variable `u` only supplies the length `n = |u|`). "At least an `n^{-c}`
fraction" is expressed, as in the bounded-arithmetic literature, by an explicit **counting
certificate**: an injection

  `E : {0,1}ⁿ × [k] ↪ (X_C ⊔ [slack(n)]) × [t]`,  with a left inverse `G` and `t ≤ k·nᶜ`,

where `X_C = {x ∈ {0,1}ⁿ : f(C(f x)) = f x}` and `slack(n)` "dummy points" (at most `2ⁿ/(8nᶜ)`)
absorb approximation error. The witness block is `W = (C, t, k, E, G)` (circuits as words), the
counterexample block is `Z = (z, j)`, and the open matrix checks the syntactic bounds (`Syn`) and,
at `(z, j)`, the certificate condition (`CertOK`).

Faithfulness (`density_of_certificate`): a certificate that is valid at every `(z, j)` forces
`|X_C| ≥ (k/t)·2ⁿ − slack(n) ≥ (7/8)·n^{-c}·2ⁿ`. The converse (density gives a certificate with
a polynomial loss) is the shifting argument of `OwfProvability.Provability`.

Design notes (vacuity guards built into the definitions):
* `Syn` demands `1 ≤ t`. Without it, `t = k = 0` satisfies `k ≤ t` and `t ≤ k·nᶜ`, there is no
  `j < k`,
  and every sentence of the family would be trivially true.
* An output of `E` is accepted only in canonical form (exact length `1 + n + L`), so the decoding
  of outputs is injective and the counting argument is sound.
* `slack(n)` is bounded by `2ⁿ/(8nᶜ)`, so dummies cannot make up the density `k/t ≥ n^{-c}`.
-/

namespace OwfProvability

open FirstOrder FirstOrder.Language

/-- A decoded witness block `W = (C, t, k, E, G)`. -/
structure Cert where
  /-- The candidate inverter. -/
  C : Circuit
  /-- Number of shifts / copies of the target. -/
  t : ℕ
  /-- Number of copies of the domain. -/
  k : ℕ
  /-- The injection. -/
  E : Circuit
  /-- Its left inverse. -/
  G : Circuit

/-- Total decoder of witness blocks. -/
def Cert.decode (W : Word) : Cert :=
  ⟨Circuit.decode (field W 0), ofBin (field W 1), ofBin (field W 2), Circuit.decode (field W 3),
    Circuit.decode (field W 4)⟩

/-- Code of a witness block. -/
def Cert.code (W : Cert) : Word :=
  encList [W.C.code, natBin W.t, natBin W.k, W.E.code, W.G.code]

/-- Syntactic conditions on the witness block at length `n`. -/
def Syn (c d n : ℕ) (W : Cert) : Prop :=
  W.C.size ≤ n ^ c ∧ 1 ≤ W.t ∧ W.t ≤ n ^ d ∧ W.E.size ≤ n ^ d ∧ W.G.size ≤ n ^ d ∧
    W.k ≤ W.t ∧ W.t ≤ W.k * n ^ c

theorem Syn.one_le_k {c d n : ℕ} {W : Cert} (h : Syn c d n W) : 1 ≤ W.k := by
  obtain ⟨-, ht, -, -, -, -, htk⟩ := h
  rcases Nat.eq_zero_or_pos W.k with hk | hk
  · rw [hk, zero_mul] at htk; omega
  · exact hk

/-- Bit width of indices `< t`: the length of the binary numeral of `t`. -/
def idxWidth (t : ℕ) : ℕ := Nat.size t

/-- `x ∈ X_C`: the circuit `C` inverts `f` at `x`. -/
def Inverts (f : Word → Word) (C : Circuit) (x : Word) : Prop := f (C.run (f x)) = f x

instance (f : Word → Word) (C : Circuit) : DecidablePred (Inverts f C) :=
  fun x => inferInstanceAs (Decidable (f (C.run (f x)) = f x))

/-- The certificate condition at `(z, j)`, with index width `L`. The circuits `E`, `G` act by
their word semantics `Circuit.run`. The output `o = E(z ++ bin_L j)`
must have length exactly `1 + n + L`. If its first bit is `1` it is a real point
`(x, i) = (o[1..n], bin(o[n+1..]))` with `x ∈ X_C` and `i < t`; if it is `0` it is a dummy point
`(m, i)` with `m = bin(o[1..n]) < slack` and `i < t`. In both cases `G(o) = z ++ bin_L j`. -/
def CertOK (f : Word → Word) (n L slack : ℕ) (W : Cert) (z : Word) (j : ℕ) : Prop :=
  let o := W.E.run (z ++ fixBin L j)
  let x := (o.drop 1).take n
  let i := ofBin (o.drop (1 + n))
  W.G.run o = z ++ fixBin L j ∧ o.length = 1 + n + L ∧ i < W.t ∧
    ((o.head? = some true ∧ Inverts f W.C x) ∨ (o.head? = some false ∧ ofBin x < slack))

/-- The open matrix of `InvAvg`, as a proposition about `(u, W, Z)`. Malformed counterexamples
(`|z| ≠ n` or `j ≥ k`) are not counterexamples; a witness block violating `Syn` is refuted by every
`Z`. -/
def MatrixHolds (f : Word → Word) (c d n₀ : ℕ) (slack : ℕ → ℕ) (u W Z : Word) : Prop :=
  n₀ ≤ u.length →
    Syn c d u.length (Cert.decode W) ∧
      ((field Z 0).length = u.length → ofBin (field Z 1) < (Cert.decode W).k →
        CertOK f u.length (idxWidth (Cert.decode W).t) (slack u.length) (Cert.decode W) (field Z 0)
          (ofBin (field Z 1)))

open Classical in
/-- Characteristic function of the matrix: `1` if it holds, `ε` otherwise. -/
noncomputable def matrixFun (f : Word → Word) (c d n₀ : ℕ) (slack : ℕ → ℕ) (u W Z : Word) :
    Word :=
  if MatrixHolds f c d n₀ slack u W Z then oneW else []

theorem matrixFun_eq_one {f : Word → Word} {c d n₀ : ℕ} {slack : ℕ → ℕ} {u W Z : Word} :
    matrixFun f c d n₀ slack u W Z = oneW ↔ MatrixHolds f c d n₀ slack u W Z := by
  unfold matrixFun
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by simp [oneW]), fun h' => absurd h' h⟩

/-- Admissible slack functions for exponent `c`: polynomial-time computable (from `1ⁿ` to binary)
and at most `2ⁿ / (8 nᶜ)`. -/
structure AdmissibleSlack (c : ℕ) (slack : ℕ → ℕ) : Prop where
  fp : FP₁ (fun u => natBin (slack u.length))
  small : ∀ n, 8 * slack n * n ^ c ≤ 2 ^ n

theorem zeroSlack_admissible (c : ℕ) : AdmissibleSlack c (fun _ => 0) where
  fp := by
    have h0 : natBin 0 = [] := by simp [natBin, fixBin]
    simp only [FP₁, h0]
    exact FP.const 1 []
  small := fun n => by simp

theorem head?_eq_some_iff_take (o : Word) (b : Bool) : o.head? = some b ↔ o.take 1 = [b] := by
  cases o <;> simp

instance (c d n : ℕ) : DecidablePred (Syn c d n) := fun _ => by unfold Syn; infer_instance

open FP in
/-- The syntactic conditions are polynomial-time: sizes are counted in unary, `t` is capped at
`nᵈ + 1` before it is compared with `k·nᶜ`. -/
theorem syn_pred (c d : ℕ) : Pred 3 (fun v => Syn c d (v 0).length (Cert.decode (v 1))) := by
  classical
  have hW : ∀ i, FP 3 (fun v => field (v 1) i) := fun i => comp₁ (field₁ i) (FP.proj 1)
  have hnc : FP 3 (fun v => powW c (v 0)) := comp₁ (powW₁ c) (FP.proj 0)
  have hnd : FP 3 (fun v => powW d (v 0)) := comp₁ (powW₁ d) (FP.proj 0)
  have hsz : ∀ i, FP 3 (fun v => unary (Circuit.decode (field (v 1) i)).size) :=
    fun i => comp₁ circuitSize (hW i)
  have htU : FP 3 (fun v => unary (min (ofBin (field (v 1) 1)) (true :: powW d (v 0)).length)) :=
    comp₂ binU (hW 1) (comp₁ (cons₁ true) hnd)
  have hkU : FP 3 (fun v => unary (min (ofBin (field (v 1) 2)) (true :: powW d (v 0)).length)) :=
    comp₂ binU (hW 2) (comp₁ (cons₁ true) hnd)
  refine ((Pred.leU (hsz 0) hnc).and ((Pred.ltBin (FP.const 3 []) (hW 1)).and
    ((Pred.leU htU hnd).and ((Pred.leU (hsz 3) hnd).and ((Pred.leU (hsz 4) hnd).and
    ((Pred.ltBin (hW 1) (hW 2)).not.and (Pred.leU htU (comp₂ smash₂ hkU hnc)))))))).congr
    (fun v => ?_)
  simp only [Syn, Cert.decode, length_unary, length_powW, List.length_cons,
    List.length_replicate, ofBin]
  set N := (v 0).length ^ d
  set t := ofBin (field (v 1) 1)
  set k := ofBin (field (v 1) 2)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have ht : t ≤ N := by omega
    rw [min_eq_left (by omega : t ≤ N + 1), min_eq_left (by omega : k ≤ N + 1)] at h7
    exact ⟨h1, h2, ht, h4, h5, by omega, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [min_eq_left (by omega : t ≤ N + 1), min_eq_left (by omega : k ≤ N + 1)]
    exact ⟨h1, h2, by omega, h4, h5, by omega, h7⟩

open FP in
/-- The matrix is polynomial-time computable, so it is an `L_PV` function symbol. -/
theorem matrixFun_fp {f : Word → Word} (hf : FP₁ f) (c d n₀ : ℕ) {slack : ℕ → ℕ}
    (hs : FP₁ (fun u => natBin (slack u.length))) : FP₃ (matrixFun f c d n₀ slack) := by
  classical
  have hW : ∀ i, FP 3 (fun v => field (v 1) i) := fun i => comp₁ (field₁ i) (FP.proj 1)
  have hz : FP 3 (fun v => field (v 2) 0) := comp₁ (field₁ 0) (FP.proj 2)
  have hj : FP 3 (fun v => field (v 2) 1) := comp₁ (field₁ 1) (FP.proj 2)
  have hL : FP 3 (fun v => strip (field (v 1) 1)) := comp₁ strip₁ (hW 1)
  have hinp : FP 3 (fun v => field (v 2) 0 ++ (field (v 2) 1 ++
      List.replicate ((strip (field (v 1) 1)).length * [true].length) false).take
        (strip (field (v 1) 1)).length) :=
    comp₂ append₂ hz (comp₂ takeU hL (comp₂ append₂ hj (comp₂ smash₂ hL (FP.const 3 _))))
  have ho := comp₂ run (hW 3) hinp
  have hx := comp₂ takeU (FP.proj 0) (comp₂ dropU (FP.const 3 [true]) ho)
  have hi := comp₂ dropU (comp₁ (cons₁ true) (FP.proj 0)) ho
  have hcert := (Pred.eq (comp₂ run (hW 4) ho) hinp).and ((Pred.eqU ho
    (comp₁ (cons₁ true) (comp₂ append₂ (FP.proj 0) hL))).and ((Pred.ltBin hi (hW 1)).and
    (((Pred.eq (comp₁ hd₁ ho) (FP.const 3 [true])).and (Pred.eq (comp₁ hf (comp₂ run (hW 0)
      (comp₁ hf hx))) (comp₁ hf hx))).or ((Pred.eq (comp₁ hd₁ ho) (FP.const 3 [false])).and
      (Pred.ltBin hx (comp₁ hs (FP.proj 0)))))))
  have hmat := (Pred.leU (FP.const 3 (unary n₀)) (FP.proj 0)).imp ((syn_pred c d).and
    ((Pred.eqU hz (FP.proj 0)).imp ((Pred.ltBin hj (hW 2)).imp hcert)))
  refine FP.congr (hmat.congr (Q := fun v => MatrixHolds f c d n₀ slack (v 0) (v 1) (v 2))
    (fun v => ?_)) (fun v => ?_)
  · simp only [MatrixHolds, CertOK, Cert.decode, idxWidth, size_ofBin, fixBin_ofBin_eq,
      head?_eq_some_iff_take, ofBin_natBin, length_unary, List.length_cons, List.length_append,
      List.length_nil, Nat.zero_add, Nat.mul_one, Nat.add_comm, Nat.add_assoc, Inverts]
  · unfold matrixFun chi
    by_cases h : MatrixHolds f c d n₀ slack (v 0) (v 1) (v 2) <;> simp [h, oneW]

/-- **The sentence** `InvAvg^{ae,slack}_{c,d,n₀}(f) := ∀u ∃W ∀Z, matrix(u, W, Z) = 1`. -/
noncomputable def invAvg (f : Word → Word) (hf : FP₁ f) (c d n₀ : ℕ) (slack : ℕ → ℕ)
    (hs : AdmissibleSlack c slack) : L_PV.Sentence :=
  aea (matrixFun f c d n₀ slack) (matrixFun_fp hf c d n₀ hs.fp)

/-- `True₀` proves **no** member of the family `InvAvg(f)` (all `c, d, n₀`, all admissible
slacks). -/
def InvAvgUnprovable (f : Word → Word) (hf : FP₁ f) : Prop :=
  ∀ (c d n₀ : ℕ) (slack : ℕ → ℕ) (hs : AdmissibleSlack c slack),
    ¬ True₀ ⊨ᵇ invAvg f hf c d n₀ slack hs

/-- Meaning of `InvAvg` in the standard model. -/
theorem std_realize_invAvg (f : Word → Word) (hf : FP₁ f) (c d n₀ : ℕ) (slack : ℕ → ℕ)
    (hs : AdmissibleSlack c slack) :
    Word ⊨ invAvg f hf c d n₀ slack hs ↔ ∀ u, ∃ W, ∀ Z, MatrixHolds f c d n₀ slack u W Z := by
  simp only [invAvg, std_realize_aea, matrixFun_eq_one]

/-! ## Counting: Lemma D and faithfulness -/

/-- Indices below `t` fit in `idxWidth t` bits. -/
theorem lt_two_pow_idxWidth {t j : ℕ} (hj : j < t) : j < 2 ^ idxWidth t :=
  lt_trans hj (Nat.lt_size_self _)

open Classical in
/-- **Lemma D (dense refutations), counting form.** For a witness block satisfying `Syn`, the
number of good pairs `(z, j) ∈ {0,1}ⁿ × [k]` is at most `(|X_C| + slack)·t`. Hence if
`|X_C| + slack` is well below `(k/t)·2ⁿ`, most pairs are counterexamples.

Proof: `(z, j) ↦ E(z ++ bin j)` is injective on good pairs (`G` is a left inverse there, and
`j < k ≤ t < 2^L`), and its image consists of canonical codes of real points
`(x, i) ∈ X_C × [t]` or dummies `(m, i) ∈ [slack] × [t]`. -/
theorem card_good_le (f : Word → Word) (c d n slack : ℕ) (W : Cert) (hW : Syn c d n W) :
    (((words n) ×ˢ (Finset.range W.k)).filter
        (fun p => CertOK f n (idxWidth W.t) slack W p.1 p.2)).card ≤
      ((words n).filter (Inverts f W.C)).card * W.t + slack * W.t := by
  obtain ⟨-, -, htd, -, -, hkt, -⟩ := hW
  set L := idxWidth W.t with hL
  set X := (words n).filter (Inverts f W.C) with hX
  let realF : Word × ℕ → Word := fun q => true :: (q.1 ++ fixBin L q.2)
  let dumF : ℕ × ℕ → Word := fun q => false :: (fixBin n q.1 ++ fixBin L q.2)
  let T := (X ×ˢ Finset.range W.t).image realF ∪
    (Finset.range slack ×ˢ Finset.range W.t).image dumF
  have hT : T.card ≤ X.card * W.t + slack * W.t := by
    calc T.card ≤ ((X ×ˢ Finset.range W.t).image realF).card +
          ((Finset.range slack ×ˢ Finset.range W.t).image dumF).card := Finset.card_union_le _ _
      _ ≤ (X ×ˢ Finset.range W.t).card + (Finset.range slack ×ˢ Finset.range W.t).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = X.card * W.t + slack * W.t := by simp [Finset.card_product]
  refine le_trans (Finset.card_le_card_of_injOn (fun p => W.E.run (p.1 ++ fixBin L p.2))
    ?_ ?_) hT
  · intro p hp
    replace hp := Finset.mem_filter.1 hp
    simp only [Finset.mem_product, Finset.mem_range, CertOK] at hp
    obtain ⟨⟨hz, -⟩, -, hlen, hi, hcase⟩ := hp
    change W.E.run (p.1 ++ fixBin L p.2) ∈ T
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    generalize W.E.run (p.1 ++ fixBin L p.2) = o at hlen hi hcase ⊢
    cases o with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons b rest =>
      simp only [List.length_cons] at hlen
      have hrest : rest.length = n + L := by omega
      have hdrop : (b :: rest).drop (1 + n) = rest.drop n := by
        rw [Nat.add_comm]; rfl
      simp only [hdrop, List.drop_succ_cons, List.drop_zero, List.head?_cons,
        Option.some.injEq] at hi hcase
      have htl : (rest.drop n).length = L := by simp [hrest]
      have hhd : (rest.take n).length = n := by simp [hrest]
      have hsplit : rest = rest.take n ++ fixBin L (ofBin (rest.drop n)) := by
        conv_lhs => rw [← List.take_append_drop n rest]
        rw [← htl, fixBin_ofBin]
      rcases hcase with ⟨rfl, hinv⟩ | ⟨rfl, hm⟩
      · left
        refine ⟨rest.take n, ofBin (rest.drop n), ⟨?_, hi⟩, ?_⟩
        · exact Finset.mem_filter.2 ⟨mem_words.2 hhd, hinv⟩
        · simp only [realF]; rw [← hsplit]
      · right
        refine ⟨ofBin (rest.take n), ofBin (rest.drop n), ⟨hm, hi⟩, ?_⟩
        simp only [dumF]
        have hfx := fixBin_ofBin (rest.take n)
        rw [hhd] at hfx
        rw [hfx, ← hsplit]
  · intro p hp q hq heq
    replace hp := Finset.mem_filter.1 hp
    replace hq := Finset.mem_filter.1 hq
    simp only [Finset.mem_product, Finset.mem_range, CertOK] at hp hq
    obtain ⟨⟨hpz, hpj⟩, hpG, -⟩ := hp
    obtain ⟨⟨hqz, hqj⟩, hqG, -⟩ := hq
    simp only at heq
    rw [heq] at hpG
    have happ := hpG.symm.trans hqG
    obtain ⟨h1, h2⟩ := List.append_inj happ (by rw [mem_words.1 hpz, mem_words.1 hqz])
    have h3 := fixBin_injOn (lt_two_pow_idxWidth (lt_of_lt_of_le hpj hkt))
      (lt_two_pow_idxWidth (lt_of_lt_of_le hqj hkt)) h2
    exact Prod.ext h1 h3

/-- **Faithfulness of the certificate.** If the matrix holds for every `Z` at some `u` of length
`n ≥ max n₀ 1`, the decoded circuit inverts `f` on at least a `(7/8)·n^{-c}` fraction of
`{0,1}ⁿ`. -/
theorem density_of_certificate (f : Word → Word) {c d n₀ : ℕ} {slack : ℕ → ℕ}
    (hs : AdmissibleSlack c slack) {u W : Word} (hn : max n₀ 1 ≤ u.length)
    (h : ∀ Z, MatrixHolds f c d n₀ slack u W Z) :
    (Cert.decode W).C.size ≤ u.length ^ c ∧
      7 / (8 * (u.length : ℝ) ^ c) ≤ probW u.length (Inverts f (Cert.decode W).C) := by
  classical
  set n := u.length with hn_def
  set V := Cert.decode W with hV
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hSyn : Syn c d n V := (h []) hn0 |>.1
  obtain ⟨hC, ht1, -, -, -, -, htk⟩ := hSyn
  have hk1 : 1 ≤ V.k := Syn.one_le_k ((h []) hn0 |>.1)
  -- every pair is good
  have hall : ((words n) ×ˢ (Finset.range V.k)).filter
      (fun p => CertOK f n (idxWidth V.t) (slack n) V p.1 p.2) =
        (words n) ×ˢ (Finset.range V.k) := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨hz, hj⟩ := Finset.mem_product.1 hp
    have := ((h (encList [p.1, natBin p.2])) hn0).2
    simp only [field_encList, List.getD_cons_zero, List.getD_cons_succ, ofBin_natBin] at this
    exact this (mem_words.1 hz) (Finset.mem_range.1 hj)
  have hcount := card_good_le f c d n (slack n) V ((h []) hn0 |>.1)
  rw [hall, Finset.card_product, card_words, Finset.card_range] at hcount
  set X := ((words n).filter (Inverts f V.C)).card with hX
  have hnc : 1 ≤ n ^ c := Nat.one_le_pow _ _ hn1
  have hsmall := hs.small n
  -- 2ⁿ k ≤ (X + s) t ≤ (X + s) k nᶜ, so 2ⁿ ≤ (X + s) nᶜ
  have h1 : 2 ^ n * V.k ≤ (X + slack n) * n ^ c * V.k := by
    calc 2 ^ n * V.k ≤ X * V.t + slack n * V.t := hcount
      _ = (X + slack n) * V.t := by ring
      _ ≤ (X + slack n) * (V.k * n ^ c) := Nat.mul_le_mul_left _ htk
      _ = (X + slack n) * n ^ c * V.k := by ring
  have h2 : 2 ^ n ≤ (X + slack n) * n ^ c := Nat.le_of_mul_le_mul_right h1 hk1
  have h3 : 7 * 2 ^ n ≤ 8 * n ^ c * X := by nlinarith
  refine ⟨hC, ?_⟩
  unfold probW
  rw [← hX]
  have hpos : (0 : ℝ) < 8 * (n : ℝ) ^ c := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  exact_mod_cast (by linarith [h3] : 7 * 2 ^ n ≤ X * (8 * n ^ c))

/-- **Soundness of the family.** If `True₀` proves `InvAvg^{ae,slack}_{c,d,n₀}(f)`, then at every
length `n ≥ max n₀ 1` some circuit of size `≤ nᶜ` inverts `f` on at least a `(7/8)·n^{-c}`
fraction. So a provable member says what it should; with `density_of_certificate` this is the
guard against a vacuously satisfiable sentence. -/
theorem invAvg_sound (f : Word → Word) (hf : FP₁ f) {c d n₀ : ℕ} {slack : ℕ → ℕ}
    (hs : AdmissibleSlack c slack) (h : True₀ ⊨ᵇ invAvg f hf c d n₀ slack hs) (n : ℕ)
    (hn : max n₀ 1 ≤ n) :
    ∃ C : Circuit, C.size ≤ n ^ c ∧ 7 / (8 * (n : ℝ) ^ c) ≤ probW n (Inverts f C) := by
  obtain ⟨W, hW⟩ := (std_realize_invAvg f hf c d n₀ slack hs).1 (trueZero_sound h) (unary n)
  have hn' : max n₀ 1 ≤ (unary n).length := by simpa using hn
  have := density_of_certificate f hs hn' hW
  simp only [length_unary] at this
  exact ⟨_, this⟩

end OwfProvability
