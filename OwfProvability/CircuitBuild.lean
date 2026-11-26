/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.CircuitDesc

/-!
# The compiler is polynomial-time

The circuits of the compiler (`OwfProvability.CircuitCompile`) are described families
(`Circuit.Desc`), with the width as parameter: every piece is built from selection circuits with
polynomial-time sources, parallel and sequential composition, iterated composition of uniform
pieces, and multiplexers. So the compiled family of every FP function is P-uniform
(`Circuit.compileD`), and hard-wiring one argument gives the builder of `uniform_circuits`.
-/

namespace OwfProvability

namespace Circuit

open FP

/-- A described family indexed by a width. -/
abbrev DescN (C : ℕ → Circuit) : Prop := Desc 1 (fun v => C (v 0).length)

/-- A polynomial-time function of a width. -/
abbrev UFPN (f : ℕ → ℕ) : Prop := UFP 1 (fun v => f (v 0).length)

theorem DescN.at {C : ℕ → Circuit} (hC : DescN C) {k : ℕ} {e : (Fin k → Word) → ℕ}
    (he : UFP k e) : Desc k (fun v => C (e v)) :=
  (hC.comp (τ := fun _ v => unary (e v)) (fun _ => he)).congr (fun v => by simp)

theorem UFPN.at {f : ℕ → ℕ} (hf : UFPN f) {k : ℕ} {e : (Fin k → Word) → ℕ} (he : UFP k e) :
    UFP k (fun v => f (e v)) :=
  UFP.congr (UFP.comp hf (τ := fun _ v => unary (e v)) (fun _ => he)) (fun v => by simp)

theorem SrcFP.ite_le {k : ℕ} {a b : (Fin k → Word) → ℕ} (ha : UFP k a) (hb : UFP k b)
    {s₁ s₂ : (Fin k → Word) → Src} (h₁ : SrcFP k s₁) (h₂ : SrcFP k s₂) :
    SrcFP k (fun v => if a v ≤ b v then s₁ v else s₂ v) :=
  (SrcFP.ite_lt ha (UFP.add hb (UFP.const 1)) h₁ h₂).congr (fun v => by
    by_cases h : a v ≤ b v
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h])

/-! ## Selection pieces -/

theorem Desc.offS {k : ℕ} {o n : (Fin k → Word) → ℕ} (ho : UFP k o) (hn : UFP k n) :
    Desc k (fun v => Circuit.sel (Circuit.offS (o v) (n v))) :=
  Desc.sel (SL.ofRange (φ := fun v r => .inp (o v + r)) hn
    (SrcFP.inp (UFP.add (UFP.lift ho) (UFP.len 0))))

theorem Desc.repad {k : ℕ} {A B : (Fin k → Word) → ℕ} (hA : UFP k A) (hB : UFP k B) :
    Desc k (fun v => Circuit.repad (A v) (B v)) :=
  Desc.sel (SL.ofRange (φ := fun v i => if i < 2 * A v then .inp i else .lit false)
    (UFP.mul (UFP.const 2) hB) (SrcFP.ite_lt (UFP.len 0)
    (UFP.mul (UFP.const 2) (UFP.lift hA)) (SrcFP.inp (UFP.len 0)) (SrcFP.lit false)))

theorem descN_cons (b : Bool) : DescN (consC b) :=
  Desc.sel ((SL.single (SrcFP.lit true)).append ((SL.single (SrcFP.lit b)).append
    (SL.ofRange (φ := fun _ r => .inp r) (UFP.mul (UFP.const 2) (UFP.len 0))
      (SrcFP.inp (UFP.len 0))))) |>.congr (fun v => by simp [consC])

theorem descN_proj (k : ℕ) (i : Fin k) : DescN (projC k i) :=
  Desc.sel (SL.ofRange (φ := fun v r => .inp (2 * (v 0).length * i + r))
    (UFP.mul (UFP.const 2) (UFP.len 0)) (SrcFP.inp (UFP.add
    (UFP.mul (UFP.mul (UFP.const 2) (UFP.len 1)) (UFP.const i)) (UFP.len 0))))

/-! ## Smash -/

theorem descN_orAnd : DescN orAnd := by
  have hI : DescN (fun n => sel ((List.range (2 * n)).map .inp ++ [.lit false])) :=
    Desc.sel ((SL.ofRange (φ := fun _ r => .inp r) (UFP.mul (UFP.const 2) (UFP.len 0))
      (SrcFP.inp (UFP.len 0))).append (SL.single (SrcFP.lit false)))
  have hS : Desc 2 (fun w => orStage (w 1).length (w 0).length) :=
    (Desc.sel (SL.ofRange (φ := fun _ r => .inp r) (UFP.mul (UFP.const 2) (UFP.len 1))
      (SrcFP.inp (UFP.len 0)))).par
      ((Desc.sel ((SL.single (SrcFP.inp (UFP.mul (UFP.const 2) (UFP.len 0)))).append
        ((SL.single (SrcFP.inp (UFP.add (UFP.mul (UFP.const 2) (UFP.len 0)) (UFP.const 1)))).append
          (SL.single (SrcFP.inp (UFP.mul (UFP.const 2) (UFP.len 1))))))).seq (Desc.const andOr))
      |>.congr (fun w => by simp [orStage])
  have hit := Desc.iterSeq hI hS (UFP.len 0) (UFP.add (UFP.mul (UFP.const 2) (UFP.len 0))
    (UFP.const 8)) (UFP.add (UFP.mul (UFP.const 2) (UFP.len 0)) (UFP.const 1))
    (fun s v => by simp [orStage, andOr]) (fun s v => by simp [orStage, andOr])
  exact (hit.seq (Desc.sel ((SL.single (SrcFP.inp (UFP.mul (UFP.const 2) (UFP.len 0)))).append
    (SL.single (SrcFP.lit false))))).congr (fun v => by simp [orAnd])

theorem wf_orAnd (n : ℕ) : WF (orAnd n) := WF.seq (WF.sel _)

theorem outputs_orAnd (n : ℕ) : (orAnd n).outputs.length = 2 := by simp [orAnd, Circuit.seq]

theorem descN_smash : DescN smashC := by
  have hsel : Desc 2 (fun w => sel (smashSel (w 1).length (w 0).length)) := by
    -- sources in `(r, q, W)`
    have hr := UFP.len (k := 3) 0
    have hq := UFP.len (k := 3) 1
    have hW := UFP.len (k := 3) 2
    have ha := UFP.div hr (UFP.const 2)
    have hc := UFP.div (UFP.add (UFP.add hq ha) (UFP.const 1)) (UFP.add ha (UFP.const 1))
    refine (Desc.sel (SL.ofRange (φ := fun v r => if r % 2 = 0 then .inp r
      else if ((v 0).length + r / 2 + 1) / (r / 2 + 1) ≤ (v 1).length then
        .inp (2 * (v 1).length + 2 * (((v 0).length + r / 2 + 1) / (r / 2 + 1) - 1))
      else .lit false) (UFP.mul (UFP.const 2) (UFP.len 1)) ?_)).congr (fun v => by simp [smashSel])
    exact (SrcFP.ite_eq (UFP.mod hr (UFP.const 2)) (UFP.const 0) (SrcFP.inp hr)
      (SrcFP.ite_le hc hW (SrcFP.inp (UFP.add (UFP.mul (UFP.const 2) hW)
        (UFP.mul (UFP.const 2) (UFP.sub hc (UFP.const 1))))) (SrcFP.lit false))).congr
      (fun w => by simp)
  have hF : Desc 2 (fun w => seq (sel (smashSel (w 1).length (w 0).length)) (orAnd (w 1).length)) :=
    hsel.seq (descN_orAnd.at (UFP.len 1))
  refine (Desc.parN hF (UFP.mul (UFP.len 0) (UFP.len 0))
    (UFP.add (UFP.mul (UFP.const 2) (UFP.len 0)) (descN_orAnd.at (UFP.len 0)).ng) (UFP.const 2)
    (fun q v => by simp [smashSel]) (fun q v => by simp [Circuit.seq, outputs_orAnd])
    (fun q v => ?_)).congr (fun v => by simp [smashC])
  have := WF.seq (C₁ := sel (smashSel ((Fin.cons (unary q) v : Fin 2 → Word) 1).length
    (unary q).length)) (wf_orAnd ((Fin.cons (unary q) v : Fin 2 → Word) 1).length)
  intro o ho
  have h := this o (by simpa using ho)
  simpa [smashSel] using h

/-! ## Composition -/

theorem descN_comp {m : ℕ} {Cg : ℕ → Circuit} {Cs : Fin m → ℕ → Circuit} {oWs : Fin m → ℕ → ℕ}
    (hCg : DescN Cg) (hCs : ∀ i, DescN (Cs i)) (hoWs : ∀ i, UFPN (oWs i)) :
    DescN (compC Cg Cs oWs) :=
  ((Desc.parL_ofFn (fun i => (hCs i).seq (Desc.repad (hoWs i) (UFP.sum hoWs)))).seq
    (hCg.at (UFP.sum hoWs))).congr (fun _ => rfl)

/-! ## Limited recursion -/

@[simp] theorem gates_mux (n : ℕ) : ∀ i, (mux n i).gates.length = 7 * i
  | 0 => rfl
  | i + 1 => by rw [mux, gates_par, gates_mux n i]; simp [mux1]; ring

@[simp] theorem outputs_mux (n : ℕ) : ∀ i, (mux n i).outputs.length = i
  | 0 => rfl
  | i + 1 => by rw [mux, outputs_par, outputs_mux n i]; simp [mux1]

theorem Desc.hinS {k' : ℕ} (k : ℕ) {W A j : (Fin k' → Word) → ℕ} (hW : UFP k' W) (hA : UFP k' A)
    (hj : UFP k' j) : Desc k' (fun v => Circuit.sel (Circuit.hinS k (W v) (A v) (j v))) := by
  have hr := UFP.len (k := k' + 1) 0
  have hW' := UFP.lift hW
  have hA' := UFP.lift hA
  have hj' := UFP.lift hj
  have hWA := UFP.mul (UFP.const 2) (UFP.add hW' hA')
  have hx := UFP.add (UFP.mul (UFP.const 2) (UFP.add hj' (UFP.const 1))) hr
  refine (Desc.sel (((SL.ofRange (φ := fun v r => if 2 * (j v + 1) + r < 2 * W v then
      .inp (2 * (j v + 1) + r) else .lit false) (UFP.mul (UFP.const 2) (UFP.add hW hA))
      (SrcFP.ite_lt hx (UFP.mul (UFP.const 2) hW') (SrcFP.inp hx) (SrcFP.lit false))).append
    (SL.ofRange (φ := fun v r => if r < 2 * A v then .inp (2 * W v * (k + 1) + r) else .lit false)
      (UFP.mul (UFP.const 2) (UFP.add hW hA)) (SrcFP.ite_lt hr (UFP.mul (UFP.const 2) hA')
        (SrcFP.inp (UFP.add (UFP.mul (UFP.mul (UFP.const 2) hW') (UFP.const (k + 1))) hr))
        (SrcFP.lit false)))).append
    (SL.ofRange (φ := fun v r => if r % (2 * (W v + A v)) < 2 * W v then
        .inp (2 * W v * (r / (2 * (W v + A v)) + 1) + r % (2 * (W v + A v))) else .lit false)
      (UFP.mul (UFP.const k) (UFP.mul (UFP.const 2) (UFP.add hW hA)))
      (SrcFP.ite_lt (UFP.mod hr hWA) (UFP.mul (UFP.const 2) hW')
        (SrcFP.inp (UFP.add (UFP.mul (UFP.mul (UFP.const 2) hW')
          (UFP.add (UFP.div hr hWA) (UFP.const 1))) (UFP.mod hr hWA))) (SrcFP.lit false))))).congr
    (fun v => by simp [Circuit.hinS])

theorem Desc.stepC {k' : ℕ} (k : ℕ) {Ct Cf : (Fin k' → Word) → Circuit} (hCt : Desc k' Ct)
    (hCf : Desc k' Cf) {oT oF W A j : (Fin k' → Word) → ℕ} (hoT : UFP k' oT) (hoF : UFP k' oF)
    (hW : UFP k' W) (hA : UFP k' A) (hj : UFP k' j) :
    Desc k' (fun v => Circuit.stepC k (Ct v) (Cf v) (oT v) (oF v) (W v) (A v) (j v)) := by
  have hA2 := UFP.mul (UFP.const 2) hA
  have hmux := Desc.mux hA2 hA2
  have hin := Desc.hinS k hW hA hj
  exact (((Desc.sel (SL.single (SrcFP.inp (UFP.mul (UFP.const 2) hj)))).par
    ((((Desc.sel (SL.single (SrcFP.inp (UFP.add (UFP.mul (UFP.const 2) hj) (UFP.const 1))))).par
      ((hin.seq (hCt.seq (Desc.repad hoT hA))).par (hin.seq (hCf.seq (Desc.repad hoF hA))))).seq
        hmux).par (Desc.offS (UFP.mul (UFP.mul (UFP.const 2) hW) (UFP.const (k + 1))) hA2))).seq
    hmux).congr (fun v => rfl)

theorem descN_lrn (k : ℕ) {Cg Ct Cf : ℕ → Circuit} {oG oT oF oB : ℕ → ℕ} (hCg : DescN Cg)
    (hCt : DescN Ct) (hCf : DescN Cf) (hoG : UFPN oG) (hoT : UFPN oT) (hoF : UFPN oF)
    (hoB : UFPN oB) : DescN (lrnC k Cg Ct Cf oG oT oF oB) := by
  have hW := UFP.len (k := 1) 0
  have hLX := UFP.mul (UFP.mul (UFP.const 2) hW) (UFP.const (k + 1))
  have hInit : Desc 1 (fun v => initC k (Cg (v 0).length) (oG (v 0).length) (v 0).length
      (oB (v 0).length)) :=
    ((Desc.offS (UFP.const 0) hLX).par ((Desc.offS (UFP.mul (UFP.const 2) hW)
      (UFP.mul (UFP.const k) (UFP.mul (UFP.const 2) hW))).seq (hCg.seq
        (Desc.repad hoG hoB)))).congr (fun v => rfl)
  have hW2 := UFP.len (k := 2) 1
  have hB2 := hoB.at hW2
  have hWh := UFP.add hW2 hB2
  have hS : Desc 2 (fun w => stageC k (Ct ((w 1).length + oB (w 1).length))
      (Cf ((w 1).length + oB (w 1).length)) (oT ((w 1).length + oB (w 1).length))
      (oF ((w 1).length + oB (w 1).length)) (w 1).length (oB (w 1).length)
      ((w 1).length - 1 - (w 0).length)) :=
    ((Desc.offS (UFP.const 0) (UFP.mul (UFP.mul (UFP.const 2) hW2) (UFP.const (k + 1)))).par
      (Desc.stepC k (hCt.at hWh) (hCf.at hWh) (hoT.at hWh) (hoF.at hWh) hW2 hB2
        (UFP.sub (UFP.sub hW2 (UFP.const 1)) (UFP.len 0)))).congr (fun w => rfl)
  have hit := Desc.iterSeq hInit hS hW (UFP.at₁ hS.ng (UFP.const 0)) (UFP.at₁ hS.no (UFP.const 0))
    (fun s v => by simp [stageC, stepC, gates_par, gates_seq, Circuit.repad])
    (fun s v => by simp [stageC, stepC, Circuit.seq, Circuit.repad])
  refine (hit.seq (Desc.offS hLX (UFP.mul (UFP.const 2) hoB))).congr (fun v => ?_)
  simp [lrnC]

/-! ## The P-uniform compiler -/

/-- **The compiler, with polynomial-time descriptions.** -/
theorem compileD {k : ℕ} {g : (Fin k → Word) → Word} (hg : FP k g) :
    ∃ (C : ℕ → Circuit) (oW : ℕ → ℕ), Compiles g C oW ∧ PolyB (fun W => (C W).size) ∧
      DescN C ∧ UFPN oW := by
  induction hg with
  | nil =>
    exact ⟨_, _, compiles_nil, PolyB.of_le (PolyB.const 0) (fun W => by simp [size]),
      Desc.const _, UFP.const 0⟩
  | cons b =>
    exact ⟨_, _, compiles_cons b, PolyB.of_le (PolyB.mul (PolyB.const 2)
      (PolyB.add (PolyB.const 2) (PolyB.mul (PolyB.const 2) PolyB.id))) (fun W => by simp),
      descN_cons b, UFP.add (UFP.len 0) (UFP.const 1)⟩
  | proj i =>
    exact ⟨_, _, compiles_proj i, PolyB.of_le (PolyB.mul (PolyB.const 2)
      (PolyB.mul (PolyB.const 2) PolyB.id)) (fun W => by simp), descN_proj _ i, UFP.len 0⟩
  | smash =>
    refine ⟨_, _, compiles_smash, PolyB.of_le ?_ size_smashC_le, descN_smash,
      UFP.mul (UFP.len 0) (UFP.len 0)⟩
    have h2 := PolyB.mul (PolyB.const 2) (PolyB.mul (PolyB.const 2) PolyB.id)
    exact PolyB.mul (PolyB.mul PolyB.id PolyB.id) (PolyB.add h2 (PolyB.add (PolyB.add
      (PolyB.mul (PolyB.const 2) (PolyB.add (PolyB.mul (PolyB.const 2) PolyB.id) (PolyB.const 1)))
      (PolyB.mul PolyB.id (PolyB.add h2 (PolyB.const 9)))) (PolyB.const 4)))
  | comp _ _ ihg ihs =>
    obtain ⟨Cg, oWg, hcg, hsg, hdg, hog⟩ := ihg
    choose Cs oWs hcs hss hds hos using ihs
    refine ⟨compC Cg Cs oWs, _, compiles_comp hcg hcs, PolyB.of_le ?_ (size_compC_le Cg Cs oWs),
      descN_comp hdg hds hos, hog.at (UFP.sum hos)⟩
    have hoW : ∀ i, PolyB (oWs i) := fun i =>
      PolyB.of_le (hss i) (fun W => by have := (hcs i).oW_le W; omega)
    have hW' : PolyB (fun W => ∑ j, oWs j W) := PolyB.sum hoW
    exact PolyB.add (PolyB.sum fun i => PolyB.add (hss i) (PolyB.mul (PolyB.const 4) hW'))
      (PolyB.comp hsg hW')
  | @lrn kk _ _ _ f _ _ _ _ e0 e1 hbd ihg ih0 ih1 ihb =>
    obtain ⟨Cg, oG, hcg, hsg, hdg, hog⟩ := ihg
    obtain ⟨Cf, oF, hcf, hsf, hdf, hof⟩ := ih0
    obtain ⟨Ct, oT, hct, hst, hdt, hot⟩ := ih1
    obtain ⟨Cb, oB, hcb, hsb, -, hob⟩ := ihb
    refine ⟨_, _, compiles_lrn hcg hcf hct hcb e0 e1 hbd,
      PolyB.of_le ?_ (size_lrnC_le _ _ _ _ _ _ _ _), descN_lrn kk hdg hdt hdf hog hot hof hob,
      hob⟩
    have hB : PolyB oB := PolyB.of_le hsb (fun W => by have := hcb.oW_le W; omega)
    have hWB : PolyB (fun W => W + oB W) := PolyB.add PolyB.id hB
    have hk1 : PolyB (fun W => 4 * (W * (kk + 1))) :=
      PolyB.mul (PolyB.const 4) (PolyB.mul PolyB.id (PolyB.const (kk + 1)))
    have hX := PolyB.mul PolyB.id (PolyB.add (PolyB.add (PolyB.add (PolyB.add (PolyB.add hk1
        (PolyB.const 4)) (PolyB.mul (PolyB.const 8) (PolyB.mul (PolyB.const (kk + 2)) hWB)))
        (PolyB.comp hst hWB)) (PolyB.comp hsf hWB)) (PolyB.mul (PolyB.const 44) hB))
    exact PolyB.add (PolyB.add (PolyB.add (PolyB.add (PolyB.add hk1
      (PolyB.mul (PolyB.const 4) (PolyB.mul (PolyB.const kk) PolyB.id))) hsg)
      (PolyB.mul (PolyB.const 4) hB)) hX) (PolyB.mul (PolyB.const 4) hB)

/-! ## Hard-wiring the first argument -/

/-- Lay out `u` (as constants) and the input `padCode N y` at width `|u| + N`. -/
def hwSel (u : Word) (N : ℕ) : List Src :=
  (List.range (2 * (u.length + N))).map (fun r =>
      if r % 2 = 0 then .lit (decide (r / 2 < u.length)) else .lit (u.getD (r / 2) false)) ++
    (List.range (2 * (u.length + N))).map (fun r => if r < 2 * N then .inp r else .lit false)

theorem eval_hwSel (u : Word) {N : ℕ} {y : Word} (hy : y.length ≤ N) :
    (sel (hwSel u N)).eval (padCode N y) =
      padCode (u.length + N) u ++ padCode (u.length + N) y := by
  rw [hwSel, eval_sel, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply eq_padCode (by simp) (by omega)
    intro i hi
    rw [getD_map_range hi]
    obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ i = 2 * j + c :=
      ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 2).symm⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [Nat.add_zero, Nat.mul_mod_right, if_true, Function.comp_apply,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), getD_encodeIn_even, Src.val]
    · have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1) / 2 = j := by omega
      simp only [Function.comp_apply, e1, e2, one_ne_zero, if_false, getD_encodeIn_odd, Src.val]
  · apply eq_padCode (by simp) (by omega)
    intro r hr
    rw [getD_map_range hr]
    simp only [Function.comp_apply]
    split_ifs with h
    · simp only [Src.val, getD_padCode]
    · simp only [Src.val]; rw [getD_encodeIn_of_le (by omega)]

theorem take_drop_eq_true_iff : ∀ (u : Word) (i : ℕ),
    (u.drop i).take 1 = [true] ↔ u.getD i false = true
  | [], i => by simp
  | b :: u, 0 => by simp
  | b :: u, i + 1 => by simpa using take_drop_eq_true_iff u i

theorem desc_hwSel : Desc 2 (fun v => sel (hwSel (v 0) (v 1).length)) := by
  have hr := UFP.len (k := 3) 0
  have hu := UFP.len (k := 3) 1
  have hn := UFP.len (k := 3) 2
  have hhalf := UFP.div hr (UFP.const 2)
  have hbit : UFP 3 (fun w => if (w 1).getD ((w 0).length / 2) false then 1 else 0) :=
    FP.congr (comp₁ isTrue₁ (comp₂ dropU hhalf (FP.proj 1))) (fun w => by
      simp only [length_unary, chi, take_drop_eq_true_iff]
      split_ifs <;> rfl)
  have hlt : UFP 3 (fun w => if decide ((w 0).length / 2 < (w 1).length) then 1 else 0) :=
    UFP.congr (UFP.ite_lt hhalf hu (UFP.const 1) (UFP.const 0)) (fun w => by simp)
  refine (Desc.sel ((SL.ofRange (φ := fun v r => if r % 2 = 0 then .lit (decide (r / 2 <
      (v 0).length)) else .lit ((v 0).getD (r / 2) false)) (UFP.mul (UFP.const 2)
      (UFP.add (UFP.len 0) (UFP.len 1)))
      (SrcFP.ite_eq (UFP.mod hr (UFP.const 2)) (UFP.const 0) (SrcFP.litU hlt)
        (SrcFP.litU hbit))).append
    (SL.ofRange (φ := fun v r => if r < 2 * (v 1).length then .inp r else .lit false)
      (UFP.mul (UFP.const 2) (UFP.add (UFP.len 0) (UFP.len 1)))
      (SrcFP.ite_lt hr (UFP.mul (UFP.const 2) hn) (SrcFP.inp hr) (SrcFP.lit false))))).congr
    (fun v => by simp [hwSel])

end Circuit

/-- **P-uniform circuits (word semantics).** For `g ∈ FP₂` there is a polynomial-time builder
`B` such that `B(u, 1^N)` is the code of a circuit of size polynomial in `|u| + N` that computes
`y ↦ g u y` on every `y` with `|y| ≤ N`. -/
theorem uniform_circuits_of_fp {g : Word → Word → Word} (hg : FP₂ g) :
    ∃ (B : Word → Word → Word) (e : ℕ), FP₂ B ∧ ∀ (u : Word) (N : ℕ),
      (Circuit.decode (B u (unary N))).size ≤ (u.length + N + 2) ^ e ∧
        ∀ y : Word, y.length ≤ N → (Circuit.decode (B u (unary N))).run y = g u y := by
  obtain ⟨C, oW, hc, ⟨e, he⟩, hD, -⟩ := Circuit.compileD hg
  set F : (Fin 2 → Word) → Circuit := fun v =>
    Circuit.seq (Circuit.sel (Circuit.hwSel (v 0) (v 1).length)) (C ((v 0).length + (v 1).length))
    with hFdef
  have hF : Circuit.Desc 2 F :=
    Circuit.desc_hwSel.seq (hD.at (UFP.add (UFP.len 0) (UFP.len 1)))
  refine ⟨fun u w => (F ![u, w]).code, e + 3, FP.congr hF.code (fun v => ?_), fun u N => ?_⟩
  · have : (![v 0, v 1] : Fin 2 → Word) = v := by funext i; fin_cases i <;> rfl
    simp only [this]
  · simp only [Circuit.decode_code]
    refine ⟨?_, fun y hy => ?_⟩
    · have h1 := Circuit.size_seq_le (Circuit.sel (Circuit.hwSel u N)) (C (u.length + N))
      have h3 : (C (u.length + N)).size ≤ (u.length + N + 2) ^ e := he _
      simp only [hFdef, Matrix.cons_val_zero, Matrix.cons_val_one, length_unary]
      have hlen : (Circuit.hwSel u N).length = 4 * (u.length + N) := by
        simp [Circuit.hwSel]; ring
      rw [Circuit.size_sel, hlen] at h1
      generalize u.length + N = W at h1 h3 ⊢
      have hX := Circuit.PolyB.le_pow_add_two W e
      have hc3 : 12 * W + 8 ≤ (W + 2) ^ 3 := by
        have : (W + 2) ^ 3 = (W + 2) * (W + 2) * (W + 2) := by ring
        rw [this]; nlinarith [Nat.zero_le (W * W * W), Nat.zero_le (W * W)]
      calc _ ≤ (W + 2) ^ e + 8 * W := by omega
        _ ≤ (W + 2) ^ e * (W + 2) ^ 3 := by nlinarith [Nat.mul_le_mul hX hc3]
        _ = (W + 2) ^ (e + 3) := by ring
    · have hv : ∀ i, (![u, y] i).length ≤ u.length + N := by
        intro i; fin_cases i
        · simp
        · simp; omega
      obtain ⟨h1, h2⟩ := hc (u.length + N) ![u, y] hv
      have hin : Circuit.inCode (u.length + N) ![u, y] =
          Circuit.padCode (u.length + N) u ++ Circuit.padCode (u.length + N) y := by
        simp [Circuit.inCode, List.ofFn_succ]
      apply Circuit.run_of_eval_padCode (L := N) (M := oW (u.length + N))
      simp only [hFdef, Matrix.cons_val_zero, Matrix.cons_val_one, length_unary]
      rw [Circuit.eval_seq, Circuit.eval_hwSel u hy, ← hin]
      exact h2

end OwfProvability
