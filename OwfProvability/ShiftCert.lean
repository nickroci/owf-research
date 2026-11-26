/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Infra

/-!
# The shift certificate (Theorem B, step 2)

Given a deterministic inverter `D` and a generator `G`, the shifts at length `n` are
`r_i = G(1ⁿ, bin_ℓ(i))` for `i < t = 2^ℓ`, `ℓ = seedLen b n`. For a point `z`, shift `i` is *good*
if `D` inverts `f` at `z ⊕ r_i`. The certificate maps are

* `certE (z, j) = 1 · (z ⊕ r_i) · bin_L(i)`, with `i` the good shift of rank `j`;
* `certG (1 · x · bin_L(i)) = (x ⊕ r_i) · bin_L(rank of i)`.

This file proves the combinatorial facts behind the construction: xor is a bijection, binary
numerals enumerate `{0,1}^ℓ`, and every rank below the number of good shifts is attained. It also
states the polynomial-time facts about the maps (entries `S1.x`) and the P-uniform circuits
(`uniform_circuits`, from the compiler in `OwfProvability.CircuitBuild`).
-/

namespace OwfProvability

/-! ## xor -/

theorem length_xorW (x y : Word) : (xorW x y).length = min x.length y.length :=
  List.length_zipWith

theorem xorW_xorW_right : ∀ (x y : Word), x.length = y.length → xorW (xorW x y) y = x
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    have ih := xorW_xorW_right x y (by simpa using h)
    simp only [xorW, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem xorW_xorW_left : ∀ (z r : Word), z.length = r.length → xorW z (xorW z r) = r
  | [], [], _ => rfl
  | a :: z, b :: r, h => by
    have ih := xorW_xorW_left z r (by simpa using h)
    simp only [xorW, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Shifting by a fixed `z` permutes `{0,1}ⁿ`. -/
theorem card_filter_xorW {n : ℕ} {z : Word} (hz : z.length = n) (P : Word → Prop)
    [DecidablePred P] :
    ((words n).filter (fun r => P (xorW z r))).card = ((words n).filter P).card := by
  apply Finset.card_bij' (fun r _ => xorW z r) (fun x _ => xorW z x)
  · intro r hr
    obtain ⟨hr, hp⟩ := Finset.mem_filter.1 hr
    refine Finset.mem_filter.2 ⟨mem_words.2 ?_, hp⟩
    rw [length_xorW, hz, mem_words.1 hr, min_self]
  · intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.1 hx
    have hxl := mem_words.1 hx
    refine Finset.mem_filter.2 ⟨mem_words.2 ?_, ?_⟩
    · rw [length_xorW, hz, hxl, min_self]
    · rwa [xorW_xorW_left z x (by rw [hz, hxl])]
  · intro r hr
    exact xorW_xorW_left z r (by rw [hz, mem_words.1 (Finset.mem_filter.1 hr).1])
  · intro x hx
    exact xorW_xorW_left z x (by rw [hz, mem_words.1 (Finset.mem_filter.1 hx).1])

/-! ## Binary numerals enumerate `{0,1}^ℓ` -/

theorem card_filter_range_fixBin (ℓ : ℕ) (Q : Word → Prop) [DecidablePred Q] :
    ((Finset.range (2 ^ ℓ)).filter (fun i => Q (fixBin ℓ i))).card =
      ((words ℓ).filter Q).card := by
  apply Finset.card_bij' (fun i _ => fixBin ℓ i) (fun s _ => ofBin s)
  · intro i hi
    exact Finset.mem_filter.2 ⟨mem_words.2 (length_fixBin _ _), (Finset.mem_filter.1 hi).2⟩
  · intro s hs
    obtain ⟨hs, hq⟩ := Finset.mem_filter.1 hs
    have hsl := mem_words.1 hs
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · have := ofBin_lt s; rwa [hsl] at this
    · have := fixBin_ofBin s; rw [hsl] at this; rwa [this]
  · intro i hi
    rw [ofBin_fixBin, Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)]
  · intro s hs
    have hsl := mem_words.1 (Finset.mem_filter.1 hs).1
    have := fixBin_ofBin s; rwa [hsl] at this

/-! ## Ranks -/

/-- Number of `i' < i` satisfying `p`. -/
def rankBelow (p : ℕ → Prop) [DecidablePred p] (i : ℕ) : ℕ :=
  ((List.range i).filter (fun i' => decide (p i'))).length

/-- Every rank below the number of `i < t` with `p i` is attained by some such `i`. -/
theorem exists_rankBelow (p : ℕ → Prop) [DecidablePred p] :
    ∀ (t j : ℕ), j < ((List.range t).filter (fun i => decide (p i))).length →
      ∃ i < t, p i ∧ rankBelow p i = j
  | 0, j, h => by simp at h
  | t + 1, j, h => by
    rw [List.range_succ, List.filter_append, List.length_append] at h
    by_cases hj : j < ((List.range t).filter (fun i => decide (p i))).length
    · obtain ⟨i, hi, hp, hr⟩ := exists_rankBelow p t j hj
      exact ⟨i, by omega, hp, hr⟩
    · by_cases hpt : p t
      · simp only [List.filter_cons, hpt, decide_true, ite_true, List.filter_nil,
          List.length_singleton] at h
        exact ⟨t, by omega, hpt, by unfold rankBelow; omega⟩
      · simp [hpt] at h
        omega

/-! ## The certificate maps -/

/-- Number of shifts at length `n`. -/
def numShifts (b n : ℕ) : ℕ := 2 ^ seedLen b n

/-- The `i`-th shift at length `|u|`. -/
def shiftAt (G : Word → Word → Word) (b : ℕ) (u : Word) (i : ℕ) : Word :=
  G (unary u.length) (fixBin (seedLen b u.length) i)

/-- Shift `i` is good for `z`: `D` inverts `f` at `z ⊕ r_i`. -/
def GoodShift (f : Word → Word) (D G : Word → Word → Word) (b : ℕ) (u z : Word) (i : ℕ) : Prop :=
  f (D (unary u.length) (f (xorW z (shiftAt G b u i)))) = f (xorW z (shiftAt G b u i))

instance (f : Word → Word) (D G : Word → Word → Word) (b : ℕ) (u z : Word) :
    DecidablePred (GoodShift f D G b u z) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- The injection `E`. -/
def certE (f : Word → Word) (D G : Word → Word → Word) (b : ℕ) (u w : Word) : Word :=
  match (List.range (numShifts b u.length)).find? (fun i =>
      decide (GoodShift f D G b u (w.take u.length) i ∧
        rankBelow (GoodShift f D G b u (w.take u.length)) i = ofBin (w.drop u.length))) with
  | some i =>
    true :: (xorW (w.take u.length) (shiftAt G b u i) ++ fixBin (idxWidth (numShifts b u.length)) i)
  | none => []

/-- Its left inverse `G`. The index is read from exactly `L = idxWidth t` bits: reading the whole
rest of `o` would let the rank computation run for up to `2^{|o|}` steps, which is not polynomial
time. -/
def certG (f : Word → Word) (D G : Word → Word → Word) (b : ℕ) (u o : Word) : Word :=
  let i := ofBin ((o.drop (1 + u.length)).take (idxWidth (numShifts b u.length)))
  xorW ((o.drop 1).take u.length) (shiftAt G b u i) ++
    fixBin (idxWidth (numShifts b u.length))
      (rankBelow (GoodShift f D G b u (xorW ((o.drop 1).take u.length) (shiftAt G b u i))) i)

/-- The test `[f(D(1^{|z|}, f(z ⊕ r))) = f(z ⊕ r)]`. -/
noncomputable def xorTest (f : Word → Word) (D : Word → Word → Word) (z r : Word) : Word :=
  open Classical in
  if f (D (unary z.length) (f (xorW z r))) = f (xorW z r) then oneW else []

theorem xorTest_eq_one {f : Word → Word} {D : Word → Word → Word} {z r : Word} :
    xorTest f D z r = oneW ↔ f (D (unary z.length) (f (xorW z r))) = f (xorW z r) := by
  unfold xorTest
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by simp [oneW]), fun h' => absurd h' h⟩

/-- The witness block: circuits from the builders, `t = 2^ℓ`, `k = ⌈t / (4nᵃ)⌉`. -/
def certWitness (BC BE BG : Word → Word → Word) (p a b : ℕ) (u : Word) : Word :=
  encList [BC u (unary ((u.length + 2) ^ p)), natBin (numShifts b u.length),
    natBin ((numShifts b u.length + 4 * u.length ^ a - 1) / (4 * u.length ^ a)),
    BE u (unary (u.length + idxWidth (numShifts b u.length))),
    BG u (unary (1 + u.length + idxWidth (numShifts b u.length)))]

/-! ## Polynomial-time facts (open entries are listed in `SORRIES.md`) -/

open FP in
/-- The good-shift test, with the shift index given as a unary count. -/
theorem fp₃_goodShift {f : Word → Word} {D G : Word → Word → Word} (hf : FP₁ f) (hD : FP₂ D)
    (hG : FP₂ G) (b : ℕ) : FP₃ (fun c u z => chi (GoodShift f D G b u z c.length)) := by
  have hsh : FP 3 (fun w => shiftAt G b (w 1) (w 0).length) :=
    FP.congr (comp₂ hG (comp₁ unary₁ (FP.proj 1)) (comp₂ fixBinU (FP.proj 0)
      (comp₁ (seedLenU b) (FP.proj 1)))) (fun w => by simp [shiftAt])
  have hx : FP 3 (fun w => xorW (w 2) (shiftAt G b (w 1) (w 0).length)) :=
    comp₂ xorW₂ (FP.proj 2) hsh
  exact FP.congr (Pred.eq (comp₁ hf (comp₂ hD (comp₁ unary₁ (FP.proj 1)) (comp₁ hf hx)))
    (comp₁ hf hx)) (fun w => by simp only [chi, GoodShift, unary]; congr)

open FP in
/-- The rank of a shift among the good shifts, in unary. -/
theorem fp₃_rankBelow {f : Word → Word} {D G : Word → Word → Word} (hf : FP₁ f) (hD : FP₂ D)
    (hG : FP₂ G) (b : ℕ) :
    FP₃ (fun c u z => unary (rankBelow (GoodShift f D G b u z) c.length)) :=
  countN (k := 2) (P := fun i v => GoodShift f D G b (v 0) (v 1) i) (fp₃_goodShift hf hD hG b)

theorem idxWidth_numShifts (b n : ℕ) : idxWidth (numShifts b n) = seedLen b n + 1 := by
  simp [idxWidth, numShifts, Nat.size_pow]

open FP in
/-- **S1.5.** -/
theorem fp₂_certE {f : Word → Word} {D G : Word → Word → Word} (hf : FP₁ f) (hD : FP₂ D)
    (hG : FP₂ G) (b : ℕ) : FP₂ (certE f D G b) := by
  classical
  set P : ℕ → (Fin 2 → Word) → Prop := fun i v =>
    GoodShift f D G b (v 0) ((v 1).take (v 0).length) i ∧
      rankBelow (GoodShift f D G b (v 0) ((v 1).take (v 0).length)) i =
        ofBin ((v 1).drop (v 0).length)
  have hP : FP 3 (fun w => chi (P (w 0).length (fun i => w i.succ))) := by
    have hz : FP 3 (fun w => (w 2).take (w 1).length) := comp₂ takeU (FP.proj 1) (FP.proj 2)
    have hg := comp₃ (fp₃_goodShift hf hD hG b) (FP.proj 0) (FP.proj 1) hz
    have hr := comp₃ (fp₃_rankBelow hf hD hG b) (FP.proj 0) (FP.proj 1) hz
    have hx : FP 3 (fun w => unary (min (ofBin ((w 2).drop (w 1).length)) (true :: w 0).length)) :=
      comp₂ binU (comp₂ dropU (FP.proj 1) (FP.proj 2)) (comp₁ (cons₁ true) (FP.proj 0))
    refine FP.congr (Pred.and hg (Pred.eq hx hr)) (fun w => ?_)
    have hle : rankBelow (GoodShift f D G b (w 1) ((w 2).take (w 1).length)) (w 0).length ≤
        (w 0).length := by
      unfold rankBelow
      exact le_trans (List.length_filter_le _ _) (by simp)
    have key : unary (min (ofBin ((w 2).drop (w 1).length)) (true :: w 0).length) =
        unary (rankBelow (GoodShift f D G b (w 1) ((w 2).take (w 1).length)) (w 0).length) ↔
        rankBelow (GoodShift f D G b (w 1) ((w 2).take (w 1).length)) (w 0).length =
          ofBin ((w 2).drop (w 1).length) := by
      constructor
      · intro h
        have := congrArg List.length h
        simp only [length_unary, List.length_cons] at this
        omega
      · intro h
        rw [h]; congr 1; simp only [List.length_cons]; omega
    simp only [P]
    unfold chi
    congr 1
    exact propext (and_congr_right (fun _ => key))
  have hF := findN hP
  have hfind : FP₂ (fun u w => optU ((List.range (numShifts b u.length)).find?
      (fun i => decide (P i ![u, w])))) :=
    FP.congr (compV₃ hF (comp₁ (twoPowSeedLenU b) (FP.proj 0)) (FP.proj 0) (FP.proj 1))
      (fun v => by
        have : (fun j : Fin 2 => ![unary (2 ^ seedLen b (v 0).length), v 0, v 1] j.succ) =
            ![v 0, v 1] := by
          funext j; fin_cases j <;> rfl
        simp only [this, numShifts, Matrix.cons_val_zero, length_unary])
  have hidx : FP₂ (fun u w => (optU ((List.range (numShifts b u.length)).find?
      (fun i => decide (P i ![u, w])))).tail) := comp₁ tail₁ hfind
  refine FP.congr (ite' (Pred.eq hfind (FP.const 2 [])) (FP.const 2 [])
    (comp₁ (cons₁ true) (comp₂ append₂
      (comp₂ xorW₂ (comp₂ takeU (FP.proj 0) (FP.proj 1))
        (comp₂ hG (comp₁ unary₁ (FP.proj 0)) (comp₂ fixBinU hidx (comp₁ (seedLenU b) (FP.proj 0)))))
      (comp₂ fixBinU hidx (comp₁ (cons₁ true) (comp₁ (seedLenU b) (FP.proj 0))))))) (fun v => ?_)
  have e : (fun i => decide (P i ![v 0, v 1])) = (fun i =>
      decide (GoodShift f D G b (v 0) ((v 1).take (v 0).length) i ∧
        rankBelow (GoodShift f D G b (v 0) ((v 1).take (v 0).length)) i =
          ofBin ((v 1).drop (v 0).length))) := rfl
  simp only [e, certE]
  cases (List.range (numShifts b (v 0).length)).find? _ <;>
    simp [optU, shiftAt, idxWidth_numShifts]

open FP in
/-- **S1.6.** -/
theorem fp₂_certG {f : Word → Word} {D G : Word → Word → Word} (hf : FP₁ f) (hD : FP₂ D)
    (hG : FP₂ G) (b : ℕ) : FP₂ (certG f D G b) := by
  classical
  have hs := seedLenU b
  set iW : Word → Word → Word := fun u o =>
    (o.drop (1 + u.length)).take (idxWidth (numShifts b u.length))
  have hiW : FP₂ iW := FP.congr (comp₂ takeU (comp₁ (cons₁ true) (comp₁ hs (FP.proj 0)))
      (comp₂ dropU (comp₁ (cons₁ true) (FP.proj 0)) (FP.proj 1)))
    (fun v => by simp [iW, idxWidth_numShifts, Nat.add_comm])
  have hxW : FP₂ (fun u o : Word => (o.drop 1).take u.length) :=
    comp₂ takeU (FP.proj 0) (comp₂ dropU (FP.const 2 [true]) (FP.proj 1))
  have ht := twoPowSeedLenU b
  have hiU : FP₂ (fun u o => unary (ofBin (iW u o))) := by
    refine FP.congr (comp₂ binU hiW (comp₂ append₂ (comp₁ ht (FP.proj 0))
      (comp₁ ht (FP.proj 0)))) (fun v => ?_)
    simp only [List.length_append, length_unary]
    congr 1
    apply min_eq_left
    have h1 := ofBin_lt (iW (v 0) (v 1))
    have h2 : (iW (v 0) (v 1)).length ≤ seedLen b (v 0).length + 1 := by
      simp only [iW, List.length_take, idxWidth_numShifts]; omega
    have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
    rw [pow_succ] at h3
    omega
  have hsh : FP₂ (fun u o => shiftAt G b u (ofBin (iW u o))) :=
    FP.congr (comp₂ hG (comp₁ unary₁ (FP.proj 0)) (comp₂ fixBinU hiU (comp₁ hs (FP.proj 0))))
      (fun v => by simp [shiftAt])
  have hz := comp₂ xorW₂ hxW hsh
  refine FP.congr (comp₂ append₂ hz (comp₂ fixBinU (comp₃ (fp₃_rankBelow hf hD hG b) hiU
    (FP.proj 0) hz) (comp₁ (cons₁ true) (comp₁ hs (FP.proj 0))))) (fun v => ?_)
  simp [certG, iW, idxWidth_numShifts]

open FP in
/-- **S1.7.** -/
theorem fp₁_certWitness {BC BE BG : Word → Word → Word} (hC : FP₂ BC) (hE : FP₂ BE)
    (hG : FP₂ BG) (p a b : ℕ) : FP₁ (certWitness BC BE BG p a b) := by
  have hs := seedLenU b
  have ht := twoPowSeedLenU b
  have hM : FP₁ (fun u : Word =>
      List.replicate ((powW a u).length * [true, true, true, true].length) false) :=
    comp₂ smash₂ (powW₁ a) (const₁ _)
  have h0 : FP₁ (fun u => BC u (unary ((u.length + 2) ^ p))) :=
    FP.congr (comp₂ hC (FP.proj 0) (comp₁ unary₁ (comp₁ (powW₁ p) (comp₁ (cons₁ true)
      (comp₁ (cons₁ true) (FP.proj 0)))))) (fun v => by simp [length_powW])
  have h1 : FP₁ (fun u : Word => natBin (numShifts b u.length)) :=
    FP.congr (comp₁ natBinU ht) (fun v => by simp [numShifts])
  have h2 : FP₁ (fun u : Word =>
      natBin ((numShifts b u.length + 4 * u.length ^ a - 1) / (4 * u.length ^ a))) :=
    FP.congr (comp₁ natBinU (comp₂ divU (comp₂ dropU (const₁ [true])
      (comp₂ append₂ ht hM)) hM)) (fun v => by simp [numShifts, length_powW, mul_comm])
  have h3 : FP₁ (fun u => BE u (unary (u.length + idxWidth (numShifts b u.length)))) :=
    FP.congr (comp₂ hE (FP.proj 0) (comp₁ unary₁ (comp₂ append₂ (FP.proj 0)
      (comp₁ (cons₁ true) hs)))) (fun v => by simp [idxWidth_numShifts])
  have h4 : FP₁ (fun u => BG u (unary (1 + u.length + idxWidth (numShifts b u.length)))) :=
    FP.congr (comp₂ hG (FP.proj 0) (comp₁ unary₁ (comp₁ (cons₁ true) (comp₂ append₂ (FP.proj 0)
      (comp₁ (cons₁ true) hs))))) (fun v => by simp [idxWidth_numShifts]; ring_nf)
  exact FP.congr (comp₂ append₂ (comp₁ encWord₁ h0) (comp₂ append₂ (comp₁ encWord₁ h1)
    (comp₂ append₂ (comp₁ encWord₁ h2) (comp₂ append₂ (comp₁ encWord₁ h3)
      (comp₁ encWord₁ h4))))) (fun v => by simp [certWitness, encList])

/-- **S1.8.** -/
theorem fp₂_xorTest {f : Word → Word} {D : Word → Word → Word} (hf : FP₁ f) (hD : FP₂ D) :
    FP₂ (xorTest f D) :=
  FP.congr (FP.Pred.eq (FP.comp₁ hf (FP.comp₂ hD (FP.comp₁ FP.unary₁ (FP.proj 0))
      (FP.comp₁ hf (FP.comp₂ FP.xorW₂ (FP.proj 0) (FP.proj 1)))))
    (FP.comp₁ hf (FP.comp₂ FP.xorW₂ (FP.proj 0) (FP.proj 1))))
    (fun v => by unfold xorTest FP.chi; simp [unary, oneW])

/-- `(u, y) ↦ D(1^{|u|}, y)` is polynomial-time (was S1.9). -/
theorem fp₂_unaryLength {D : Word → Word → Word} (hD : FP₂ D) :
    FP₂ (fun u y => D (unary u.length) y) :=
  FP.comp_unaryLength hD

/-- **P-uniform circuits** (formerly entry S8.2). For every FP function `g(u, y)` there is a
polynomial-time builder `B(u, 1^N)` of circuits of size `(|u| + N + 2)^e` that compute
`y ↦ g(u, y)` (word semantics) on all inputs of length `≤ N`. Proved from the compiler
(`Circuit.compileD`): the compiled family is a described family, so its codes are
polynomial-time (`Circuit.Desc.code`). -/
theorem uniform_circuits {g : Word → Word → Word} (hg : FP₂ g) :
    ∃ (B : Word → Word → Word) (e : ℕ), FP₂ B ∧ ∀ (u : Word) (N : ℕ),
      (Circuit.decode (B u (unary N))).size ≤ (u.length + N + 2) ^ e ∧
        ∀ y : Word, y.length ≤ N → (Circuit.decode (B u (unary N))).run y = g u y :=
  uniform_circuits_of_fp hg

end OwfProvability

namespace OwfProvability

theorem length_filter_range (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ((List.range t).filter (fun i => decide (p i))).length = ((Finset.range t).filter p).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hp : p t
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]
      simp [hp]
    · rw [if_neg hp]
      simp [hp]

/-- **Many good shifts.** If the generator fools the hard-wired test circuits at length `n`, every
`z ∈ {0,1}ⁿ` has at least `t / (4nᵃ)` good shifts, where `μ_D ≥ 1/(2nᵃ)` and the fooling error is
at most `1/(4nᵃ)`. -/
theorem goodShifts_mul_ge {f : Word → Word} {D G : Word → Word → Word} {b n k' eT a : ℕ}
    {C : Circuit} (hF : FoolsAt (G (unary n)) (seedLen b n) n k')
    (hCs : C.size ≤ (n + n + 2) ^ eT)
    (hCe : ∀ x r : Word, x.length = n → r.length = n →
      (C.eval (x ++ r) = oneW ↔ xorTest f D x r = oneW))
    (hsz : (n + n + 2) ^ eT ≤ n ^ k') (hμ : 1 / (2 * (n : ℝ) ^ a) ≤ detSuccess f D n)
    (herr : 1 / (n : ℝ) ^ k' ≤ 1 / (4 * (n : ℝ) ^ a)) (hn : 1 ≤ n) {u z : Word}
    (hu : u.length = n) (hz : z.length = n) :
    numShifts b n ≤
      ((List.range (numShifts b n)).filter (fun i => decide (GoodShift f D G b u z i))).length *
        (4 * n ^ a) := by
  classical
  set Cz := C.hardwire z
  have hsize : Cz.size ≤ n ^ k' := by rw [Circuit.size_hardwire]; exact le_trans hCs hsz
  have hgap := hF.2 Cz hsize
  set P : Word → Prop := fun x => f (D (unary n) (f x)) = f x
  have hCz : ∀ r : Word, r.length = n → (Cz.eval r = oneW ↔ P (xorW z r)) := by
    intro r hr
    rw [Circuit.eval_hardwire, hCe z r hz hr, xorTest_eq_one, hz]
  have hgen : genAcceptProb Cz (G (unary n)) (seedLen b n) =
      (((List.range (numShifts b n)).filter (fun i => decide (GoodShift f D G b u z i))).length :
        ℝ) / numShifts b n := by
    unfold genAcceptProb probW
    rw [length_filter_range]
    have h1 : (words (seedLen b n)).filter (fun s => Cz.eval (G (unary n) s) = oneW) =
        (words (seedLen b n)).filter (fun s => P (xorW z (G (unary n) s))) :=
      Finset.filter_congr fun s hs => hCz _ (hF.1 s hs)
    rw [h1, ← card_filter_range_fixBin]
    unfold numShifts
    push_cast
    congr 2
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [GoodShift, shiftAt, hu, P]
  have hacc : acceptProb Cz n = detSuccess f D n := by
    unfold acceptProb detSuccess probW
    rw [Finset.filter_congr fun r hr => hCz r (mem_words.1 hr), card_filter_xorW hz P]
  rw [hgen, hacc] at hgap
  have hnpos : (0 : ℝ) < (n : ℝ) ^ a := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have htpos : (0 : ℝ) < numShifts b n := by unfold numShifts; positivity
  have hlow : 1 / (4 * (n : ℝ) ^ a) ≤
      (((List.range (numShifts b n)).filter (fun i => decide (GoodShift f D G b u z i))).length :
        ℝ) / numShifts b n := by
    have := (abs_sub_le_iff.1 hgap).2
    have h2 : 1 / (2 * (n : ℝ) ^ a) = 1 / (4 * (n : ℝ) ^ a) + 1 / (4 * (n : ℝ) ^ a) := by
      field_simp; ring
    linarith
  rw [div_le_div_iff₀ (by positivity) htpos] at hlow
  exact_mod_cast (by linarith : ((numShifts b n : ℕ) : ℝ) ≤
    (((List.range (numShifts b n)).filter (fun i => decide (GoodShift f D G b u z i))).length :
      ℝ) * (4 * (n : ℝ) ^ a))

end OwfProvability

namespace OwfProvability

/-! ## Facts for the verification of the shift certificate -/

theorem rankBelow_lt {p : ℕ → Prop} [DecidablePred p] {i i' : ℕ} (hlt : i < i') (hp : p i) :
    rankBelow p i < rankBelow p i' := by
  unfold rankBelow
  have hsplit : List.range i' = List.range i ++ List.range' i (i' - i) := by
    have h := (@List.range'_append_1 0 i (i' - i)).symm
    rw [Nat.zero_add, show i + (i' - i) = i' by omega] at h
    rw [List.range_eq_range', List.range_eq_range', h]
  rw [hsplit, List.filter_append, List.length_append]
  have : 0 < ((List.range' i (i' - i)).filter (fun k => decide (p k))).length :=
    List.length_pos_of_mem
      (List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨le_rfl, by omega⟩, by simp [hp]⟩)
  omega

theorem rankBelow_inj {p : ℕ → Prop} [DecidablePred p] {i i' : ℕ} (hp : p i) (hp' : p i')
    (h : rankBelow p i = rankBelow p i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (rankBelow_lt hlt hp).ne
  · exact heq
  · exact absurd h (rankBelow_lt hgt hp').ne'

theorem certE_eq {f : Word → Word} {D G : Word → Word → Word} {b : ℕ} {u z : Word} {i j : ℕ}
    (hz : z.length = u.length) (hj : j < 2 ^ idxWidth (numShifts b u.length))
    (hit : i < numShifts b u.length) (hgood : GoodShift f D G b u z i)
    (hrank : rankBelow (GoodShift f D G b u z) i = j) :
    certE f D G b u (z ++ fixBin (idxWidth (numShifts b u.length)) j) =
      true :: (xorW z (shiftAt G b u i) ++ fixBin (idxWidth (numShifts b u.length)) i) := by
  unfold certE
  have htake : (z ++ fixBin (idxWidth (numShifts b u.length)) j).take u.length = z :=
    List.take_left' hz
  have hdrop : ofBin ((z ++ fixBin (idxWidth (numShifts b u.length)) j).drop u.length) = j := by
    rw [List.drop_left' hz, ofBin_fixBin, Nat.mod_eq_of_lt hj]
  simp only [htake, hdrop]
  obtain ⟨i', hi'⟩ : ∃ i', (List.range (numShifts b u.length)).find? (fun i => decide
      (GoodShift f D G b u z i ∧ rankBelow (GoodShift f D G b u z) i = j)) = some i' := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    exact ⟨i, List.mem_range.2 hit, by simp [hgood, hrank]⟩
  rw [hi']
  have hp' := List.find?_some hi'
  simp only [decide_eq_true_eq] at hp'
  rw [rankBelow_inj hp'.1 hgood (hp'.2.trans hrank.symm)]

theorem certG_eq {f : Word → Word} {D G : Word → Word → Word} {b : ℕ} {u z : Word} {i : ℕ}
    (hz : z.length = u.length) (hr : (shiftAt G b u i).length = u.length)
    (hi : i < 2 ^ idxWidth (numShifts b u.length)) :
    certG f D G b u
        (true :: (xorW z (shiftAt G b u i) ++ fixBin (idxWidth (numShifts b u.length)) i))
      = z ++ fixBin (idxWidth (numShifts b u.length)) (rankBelow (GoodShift f D G b u z) i) := by
  have hxl : (xorW z (shiftAt G b u i)).length = u.length := by
    rw [length_xorW, hz, hr, min_self]
  unfold certG
  have hdrop : (true :: (xorW z (shiftAt G b u i) ++
      fixBin (idxWidth (numShifts b u.length)) i)).drop (1 + u.length) =
        fixBin (idxWidth (numShifts b u.length)) i := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_left' hxl]
  have htake : ((true :: (xorW z (shiftAt G b u i) ++
      fixBin (idxWidth (numShifts b u.length)) i)).drop 1).take u.length =
        xorW z (shiftAt G b u i) := by
    rw [List.drop_one, List.tail_cons, List.take_left' hxl]
  simp only
  rw [hdrop, htake, List.take_of_length_le (by rw [length_fixBin]), ofBin_fixBin,
    Nat.mod_eq_of_lt hi, xorW_xorW_right z _ (by rw [hz, hr])]

/-! ## Arithmetic -/

theorem ceilDiv_le_mul (t q : ℕ) (hq : 1 ≤ q) : t ≤ (t + q - 1) / q * q := by
  have h1 := Nat.div_add_mod (t + q - 1) q
  have h2 := Nat.mod_lt (t + q - 1) (by omega : 0 < q)
  rw [mul_comm]
  omega

theorem ceilDiv_le_of (t q s : ℕ) (hq : 1 ≤ q) (h : t ≤ s * q) : (t + q - 1) / q ≤ s := by
  have : (t + q - 1) / q < s + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    rw [add_mul, one_mul]; omega)
  omega

theorem four_mul_pow_le {n a : ℕ} (hn : 2 ≤ n) : 4 * n ^ a ≤ n ^ (a + 2) := by
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem err_bound {n eT a : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ (2 * eT + a + 2) ≤ 1 / (4 * (n : ℝ) ^ a) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ a := by positivity
  apply one_div_le_one_div_of_le (by positivity)
  calc 4 * (n : ℝ) ^ a ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ a := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        nlinarith
    _ = (n : ℝ) ^ (a + 2) := by ring
    _ ≤ (n : ℝ) ^ (2 * eT + a + 2) := pow_le_pow_right₀ (by linarith) (by omega)

theorem pow_two_le {n e k : ℕ} (hn : 1 ≤ n) (hk : 2 * e ≤ k) {m : ℕ} (hm : m ≤ n ^ 2) :
    m ^ e ≤ n ^ k :=
  le_trans (Nat.pow_le_pow_left hm e) (by rw [← pow_mul]; exact Nat.pow_le_pow_right hn hk)

end OwfProvability

namespace OwfProvability

/-! ## The identity certificate (worst-case inverters) -/

/-- `E(z, 0) = 1 · z · 0` at length `|u|`. -/
def idE (u w : Word) : Word := true :: (w.take u.length ++ [false])

/-- `G(1 · x · 0) = x · 0` at length `|u|`. -/
def idG (u o : Word) : Word := (o.drop 1).take u.length ++ [false]

/-- The identity witness block: `t = k = 1`. -/
def idWitness (BC BE BG : Word → Word → Word) (p : ℕ) (u : Word) : Word :=
  encList [BC u (unary ((u.length + 2) ^ p)), natBin 1, natBin 1, BE u (unary (u.length + 1)),
    BG u (unary (u.length + 2))]

/-- (Was S1.12; proved from the closure library.) -/
theorem fp₂_idE : FP₂ idE :=
  FP.comp₁ (FP.cons₁ true) (FP.comp₂ FP.append₂ FP.takeU (FP.const 2 [false]))

/-- (Was S1.13; proved from the closure library.) -/
theorem fp₂_idG : FP₂ idG :=
  FP.congr (FP.comp₂ FP.append₂ (FP.comp₂ FP.takeU (FP.proj 0) (FP.comp₁ FP.tail₁ (FP.proj 1)))
    (FP.const 2 [false])) (fun v => by simp [idG, List.drop_one])

/-- (Was S1.14; proved from the closure library.) -/
theorem fp₁_idWitness {BC BE BG : Word → Word → Word} (hC : FP₂ BC) (hE : FP₂ BE)
    (hG : FP₂ BG) (p : ℕ) : FP₁ (idWitness BC BE BG p) := by
  have hpow : FP₁ (fun u : Word => unary ((u.length + 2) ^ p)) :=
    FP.congr (FP.comp₁ FP.unary₁ (FP.comp₁ (FP.powW₁ p)
      (FP.comp₁ (FP.cons₁ true) (FP.comp₁ (FP.cons₁ true) (FP.proj 0)))))
      (fun v => by simp [FP.length_powW, unary])
  have h1 : FP₁ (fun u : Word => unary (u.length + 1)) :=
    FP.congr (FP.comp₁ FP.unary₁ (FP.comp₁ (FP.cons₁ true) (FP.proj 0)))
      (fun v => by simp [unary])
  have h2 : FP₁ (fun u : Word => unary (u.length + 2)) :=
    FP.congr (FP.comp₁ FP.unary₁ (FP.comp₁ (FP.cons₁ true) (FP.comp₁ (FP.cons₁ true)
      (FP.proj 0)))) (fun v => by simp [unary])
  have hn1 : natBin 1 = [true] := by simp [natBin, fixBin]
  refine FP.congr (FP.encList_ofFn (k := 1) 5 ![fun v => BC (v 0) (unary (((v 0).length + 2) ^ p)),
    fun _ => [true], fun _ => [true], fun v => BE (v 0) (unary ((v 0).length + 1)),
    fun v => BG (v 0) (unary ((v 0).length + 2))] ?_) (fun v => ?_)
  · intro j
    fin_cases j
    · exact FP.comp₂ hC (FP.proj 0) hpow
    · exact FP.const 1 _
    · exact FP.const 1 _
    · exact FP.comp₂ hE (FP.proj 0) h1
    · exact FP.comp₂ hG (FP.proj 0) h2
  · simp [idWitness, List.ofFn_succ, hn1]

end OwfProvability
