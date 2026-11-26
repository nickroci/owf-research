/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.FPLib
import OwfProvability.Circuit

/-!
# Circuit evaluation is polynomial-time

The universal evaluator `(w, y) ↦ (Circuit.decode w).run y` is in FP, jointly in the circuit
code `w` and the input `y`. Gates are read one at a time from the code (`FP.foldItems`); a wire
or input bit is looked up by its binary index, which is first capped by the number of wires
(`FP.binU`), so no binary value is ever iterated over.
-/

namespace OwfProvability

theorem headD_eq_true_iff (u : Word) : u.headD false = true ↔ u.take 1 = [true] := by
  cases u <;> simp

/-- Map as a left fold that appends. -/
theorem foldl_append_map {α : Type*} (g : α → Bool) : ∀ (l : List α) (acc : Word),
    l.foldl (fun acc a => acc ++ [g a]) acc = acc ++ l.map g
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, foldl_append_map g l]; simp

/-- One step of the pair decoder: header `00` expect a tag, `10` expect a bit, `11` done. -/
def pairStep (b : Bool) (s : Word) : Word :=
  if s.take 2 = [false, false] then (if b then [true, false] else [true, true]) ++ s.drop 2
  else if s.take 2 = [true, false] then [false, false] ++ (s.drop 2 ++ [b])
  else s

theorem foldl_pairStep_done (acc : Word) : ∀ q : Word,
    q.foldl (fun s b => pairStep b s) (true :: true :: acc) = true :: true :: acc
  | [] => rfl
  | b :: q => by
    rw [List.foldl_cons, show pairStep b (true :: true :: acc) = true :: true :: acc by
      simp [pairStep], foldl_pairStep_done acc q]

theorem foldl_pairStep : ∀ (p acc : Word),
    (p.foldl (fun s b => pairStep b s) (false :: false :: acc)).drop 2 =
      acc ++ Circuit.decodePairs p
  | [], acc => by simp [Circuit.decodePairs]
  | [true], acc => by simp [pairStep, Circuit.decodePairs]
  | [false], acc => by simp [pairStep, Circuit.decodePairs]
  | false :: c :: rest, acc => by
    rw [List.foldl_cons, List.foldl_cons,
      show pairStep false (false :: false :: acc) = true :: true :: acc by simp [pairStep],
      show pairStep c (true :: true :: acc) = true :: true :: acc by simp [pairStep],
      foldl_pairStep_done]
    simp [Circuit.decodePairs]
  | true :: b :: rest, acc => by
    rw [List.foldl_cons, List.foldl_cons,
      show pairStep true (false :: false :: acc) = true :: false :: acc by simp [pairStep],
      show pairStep b (true :: false :: acc) = false :: false :: (acc ++ [b]) by simp [pairStep],
      foldl_pairStep rest]
    simp [Circuit.decodePairs]

theorem length_pairStep (b : Bool) (s : Word) : (pairStep b s).length ≤ s.length + 1 := by
  unfold pairStep
  have h2 : ∀ x y : Bool, s.take 2 = [x, y] → (s.drop 2).length + 2 = s.length := by
    intro x y h
    have := congrArg List.length h
    simp only [List.length_take, List.length_cons, List.length_nil] at this
    simp only [List.length_drop]; omega
  by_cases ha : s.take 2 = [false, false]
  · rw [if_pos ha]; have := h2 _ _ ha; cases b <;> simp <;> omega
  rw [if_neg ha]
  by_cases hb : s.take 2 = [true, false]
  · rw [if_pos hb]; have := h2 _ _ hb; simp; omega
  rw [if_neg hb]; omega

theorem length_foldl_pairStep : ∀ (p s : Word),
    (p.foldl (fun s b => pairStep b s) s).length ≤ s.length + p.length
  | [], s => by simp
  | b :: p, s => by
    rw [List.foldl_cons]
    have := length_foldl_pairStep p (pairStep b s)
    have := length_pairStep b s
    simp only [List.length_cons]; omega

namespace FP

/-- Bit lookup by a binary index: `(xs, i) ↦ [xs.getD (bin i) false]`. -/
theorem getBin : FP₂ (fun xs iw : Word => [xs.getD (ofBin iw) false]) := by
  have hm : FP 2 (fun v => (v 0).drop (min (ofBin (v 1)) (v 0).length)) :=
    FP.congr (comp₂ dropU (comp₂ binU (FP.proj 1) (FP.proj 0)) (FP.proj 0)) (fun v => by simp)
  refine FP.congr (ite' (Pred.eq hm (FP.const 2 [])) (FP.const 2 [false])
    (comp₁ hd₁ hm)) (fun v => ?_)
  by_cases h : ofBin (v 1) < (v 0).length
  · rw [min_eq_left h.le]
    simp only [List.drop_eq_nil_iff, List.getD_eq_getElem?_getD]
    rw [if_neg (by omega)]
    simp only [List.getElem?_eq_getElem h, Option.getD_some]
    rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  · rw [min_eq_right (by omega), List.drop_length]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (v 0).length ≤ ofBin (v 1))]

theorem notB : FP₁ (fun u : Word => [!(u.headD false)]) :=
  FP.congr (ite' isTrue₁ (const₁ [false]) (const₁ [true]))
    (fun v => by rcases v 0 with _ | ⟨a, x⟩ <;> (try cases a) <;> simp)

theorem andB : FP₂ (fun u v : Word => [u.headD false && v.headD false]) := by
  have p0 : Pred 2 (fun v => (v 0).take 1 = [true]) := comp₁ isTrue₁ (FP.proj 0)
  have p1 : Pred 2 (fun v => (v 1).take 1 = [true]) := comp₁ isTrue₁ (FP.proj 1)
  exact FP.congr (ite' (p0.and p1) (FP.const 2 [true]) (FP.const 2 [false])) (fun v => by
    rcases v 0 with _ | ⟨a, x⟩ <;> rcases v 1 with _ | ⟨b, y⟩ <;> (try cases a) <;>
      (try cases b) <;> simp)

theorem orB : FP₂ (fun u v : Word => [u.headD false || v.headD false]) := by
  have p0 : Pred 2 (fun v => (v 0).take 1 = [true]) := comp₁ isTrue₁ (FP.proj 0)
  have p1 : Pred 2 (fun v => (v 1).take 1 = [true]) := comp₁ isTrue₁ (FP.proj 1)
  exact FP.congr (ite' (p0.or p1) (FP.const 2 [true]) (FP.const 2 [false])) (fun v => by
    rcases v 0 with _ | ⟨a, x⟩ <;> rcases v 1 with _ | ⟨b, y⟩ <;> (try cases a) <;>
      (try cases b) <;> simp)

/-- The value of a decoded gate, as a one-bit word. -/
theorem gateEval : FP₃ (fun x vals gc : Word => [(Gate.decode gc).eval x vals]) := by
  have ht : FP 3 (fun v => unary (min (ofBin (field (v 2) 0)) [true, true, true, true].length)) :=
    comp₂ binU (comp₁ (field₁ 0) (FP.proj 2)) (FP.const 3 _)
  have h1 : FP 3 (fun v => field (v 2) 1) := comp₁ (field₁ 1) (FP.proj 2)
  have h2 : FP 3 (fun v => field (v 2) 2) := comp₁ (field₁ 2) (FP.proj 2)
  have hv1 := comp₂ getBin (FP.proj 1) h1
  have hv2 := comp₂ getBin (FP.proj 1) h2
  refine FP.congr (ite' (Pred.eqU ht (FP.const 3 []))
    (comp₂ getBin (FP.proj 0) h1)
    (ite' (Pred.eqU ht (FP.const 3 [true]))
      (ite' (comp₁ isTrue₁ h1 : Pred 3 _) (FP.const 3 [true]) (FP.const 3 [false]))
      (ite' (Pred.eqU ht (FP.const 3 [true, true])) (comp₁ notB hv1)
        (ite' (Pred.eqU ht (FP.const 3 [true, true, true])) (comp₂ andB hv1 hv2)
          (comp₂ orB hv1 hv2))))) (fun v => ?_)
  simp only [length_unary, List.length_cons, List.length_nil]
  unfold Gate.decode
  generalize ofBin (field (v 2) 0) = t
  rcases t with _ | _ | _ | _ | t
  · simp [Gate.eval]
  · rcases hf : field (v 2) 1 with _ | ⟨a, x⟩ <;> (try cases a) <;> simp [Gate.eval]
  · simp [Gate.eval]
  · simp [Gate.eval]
  · simp [Gate.eval]

/-- Item count of a code, in unary. -/
theorem numItems : FP₁ (fun w => unary (decList w).length) := by
  have h := foldItems (S := fun _ acc _ => true :: acc) (I := fun _ => [])
    (comp₁ (cons₁ true) (FP.proj 1)) (const₁ _) (fun _ _ _ => by simp)
  refine FP.congr (comp₂ h (FP.proj 0) (FP.proj 0)) (fun v => ?_)
  have : ∀ (l : List Word) (acc : Word), l.foldl (fun acc _ => true :: acc) acc =
      unary l.length ++ acc := by
    intro l
    induction l with
    | nil => simp [unary]
    | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp [unary, List.replicate_succ']
  simp [this]

/-- Size of a decoded circuit, in unary. -/
theorem circuitSize : FP₁ (fun w => unary (Circuit.decode w).size) :=
  FP.congr (comp₂ append₂ (comp₁ numItems (comp₁ (field₁ 0) (FP.proj 0)))
    (comp₁ numItems (comp₁ (field₁ 1) (FP.proj 0))))
    (fun v => by simp [Circuit.size, Circuit.decode, unary])

/-- The wire values of a decoded circuit. -/
theorem wires : FP₂ (fun w x => (Circuit.decode w).wires x) := by
  have h := foldItems (S := fun x vals gc => vals ++ [(Gate.decode gc).eval x vals])
    (I := fun _ => []) (comp₂ append₂ (FP.proj 1) gateEval) (const₁ _) (fun _ _ _ => by simp)
  exact FP.congr (comp₂ h (FP.proj 1) (comp₁ (field₁ 0) (FP.proj 0)))
    (fun v => by simp [Circuit.wires, Circuit.decode, List.foldl_map])

/-- Bit semantics of a decoded circuit. -/
theorem eval : FP₂ (fun w x => (Circuit.decode w).eval x) := by
  have h := foldItems (S := fun ws acc oc => acc ++ [ws.getD (ofBin oc) false])
    (I := fun _ => []) (comp₂ append₂ (FP.proj 1) (comp₂ getBin (FP.proj 0) (FP.proj 2)))
    (const₁ _) (fun _ _ _ => by simp)
  exact FP.congr (comp₂ h wires (comp₁ (field₁ 1) (FP.proj 0)))
    (fun v => by
      simp only [Circuit.eval, Circuit.decode]
      rw [foldl_append_map]
      simp [List.map_map, Function.comp_def])

theorem encodeIn₁ : FP₁ Circuit.encodeIn :=
  rec₁ (c := []) (H := fun b _ p => true :: b :: p)
    (B := fun x => List.replicate (x.length * [true, true].length) false)
    (fun b => comp₁ (cons₁ true) (comp₁ (cons₁ b) proj₂₁)) (comp₂ smash₂ FP.id₁ (const₁ _))
    rfl (fun b x => by simp [Circuit.encodeIn]) (fun x => by
      induction x with
      | nil => simp [Circuit.encodeIn]
      | cons b x ih => simp [Circuit.encodeIn] at ih ⊢; omega)

theorem decodePairs₁ : FP₁ Circuit.decodePairs := by
  have hS : ∀ b, FP₂ (fun (_ s : Word) => pairStep b s) := by
    intro b
    have hh : FP 2 (fun v => (v 1).take 2) := comp₂ takeU (FP.const 2 [true, true]) (FP.proj 1)
    have hd : FP 2 (fun v => (v 1).drop 2) := comp₂ dropU (FP.const 2 [true, true]) (FP.proj 1)
    exact ite' (Pred.eq hh (FP.const 2 _)) (comp₂ append₂ (FP.const 2 _) hd)
      (ite' (Pred.eq hh (FP.const 2 _)) (comp₂ append₂ (FP.const 2 _)
        (comp₂ append₂ hd (FP.const 2 _))) (FP.proj 1))
  have h := foldB (S := fun b _ s => pairStep b s) (I := fun _ => [false, false])
    (B := fun _ p => true :: true :: p) hS (const₁ _)
    (comp₁ (cons₁ true) (comp₁ (cons₁ true) proj₂₁))
    (fun u p => by have := length_foldl_pairStep p [false, false]; simp at this ⊢; omega)
  exact FP.congr (comp₂ dropU (FP.const 1 [true, true]) (comp₂ h (FP.proj 0) (FP.proj 0)))
    (fun v => by simpa using foldl_pairStep (v 0) [])

/-- **The universal evaluator**: `(w, y) ↦ (decode w).run y` is polynomial-time. -/
theorem run : FP₂ (fun w y => (Circuit.decode w).run y) :=
  FP.congr (comp₁ decodePairs₁ (comp₂ eval (FP.proj 0) (comp₁ encodeIn₁ (FP.proj 1))))
    (fun _ => rfl)

end FP

end OwfProvability
