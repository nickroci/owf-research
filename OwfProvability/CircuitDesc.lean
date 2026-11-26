/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.CircuitCompile
import OwfProvability.FPLib

/-!
# Polynomial-time circuit builders

A family of circuits `C v`, indexed by a tuple of words `v`, is *described* (`Circuit.Desc`) when
its gate count, output count, each gate and each output wire are computable in polynomial time
from `v` and the index, with all numbers in unary. Gates are given by three numbers
(`gtag`, `garg1`, `garg2`). A described family has a polynomial-time code (`Circuit.Desc.code`).

Unary arithmetic (`UFP`) is closed under the operations the compiler uses: sums, differences,
products, quotients, remainders and definitions by cases; so the descriptions of composite circuits
are polynomial-time by composition, without any parsing of circuit codes.
-/

namespace OwfProvability

open FP

/-! ## Unary arithmetic -/

/-- A natural-number valued function of words that is polynomial-time with unary output. -/
def UFP (k : ℕ) (a : (Fin k → Word) → ℕ) : Prop := FP k (fun v => unary (a v))

namespace UFP

variable {k : ℕ} {a b c d : (Fin k → Word) → ℕ}

theorem congr (ha : UFP k a) (e : ∀ v, a v = b v) : UFP k b := FP.congr ha (fun v => by rw [e])

theorem len (i : Fin k) : UFP k (fun v => (v i).length) := comp₁ unary₁ (FP.proj i)

theorem const (n : ℕ) : UFP k (fun _ => n) := FP.const k _

theorem ofFP {f : (Fin k → Word) → Word} (hf : FP k f) : UFP k (fun v => (f v).length) :=
  comp₁ unary₁ hf

theorem add (ha : UFP k a) (hb : UFP k b) : UFP k (fun v => a v + b v) :=
  FP.congr (comp₂ append₂ ha hb) (fun v => by simp [unary])

theorem sub (ha : UFP k a) (hb : UFP k b) : UFP k (fun v => a v - b v) :=
  FP.congr (comp₂ dropU hb ha) (fun v => by simp [unary, List.drop_replicate])

theorem mul (ha : UFP k a) (hb : UFP k b) : UFP k (fun v => a v * b v) :=
  FP.congr (comp₁ unary₁ (comp₂ smash₂ ha hb)) (fun v => by simp)

theorem div (ha : UFP k a) (hb : UFP k b) : UFP k (fun v => a v / b v) :=
  FP.congr (comp₂ divU ha hb) (fun v => by simp)

theorem mod (ha : UFP k a) (hb : UFP k b) : UFP k (fun v => a v % b v) :=
  (ha.sub (hb.mul (ha.div hb))).congr (fun _ => (Nat.mod_eq_sub_mul_div).symm)

theorem ite_lt (ha : UFP k a) (hb : UFP k b) (hc : UFP k c) (hd : UFP k d) :
    UFP k (fun v => if a v < b v then c v else d v) :=
  FP.congr (ite' (Pred.ltU ha hb) hc hd) (fun v => by simp only [length_unary]; split_ifs <;> rfl)

theorem ite_eq (ha : UFP k a) (hb : UFP k b) (hc : UFP k c) (hd : UFP k d) :
    UFP k (fun v => if a v = b v then c v else d v) :=
  FP.congr (ite' (Pred.eqU ha hb) hc hd) (fun v => by simp only [length_unary]; split_ifs <;> rfl)

theorem ite_le (ha : UFP k a) (hb : UFP k b) (hc : UFP k c) (hd : UFP k d) :
    UFP k (fun v => if a v ≤ b v then c v else d v) :=
  (ite_lt hb ha hd hc).congr (fun v => by
    by_cases h : a v ≤ b v
    · rw [if_neg (by omega), if_pos h]
    · rw [if_pos (by omega), if_neg h])

/-- Substitution of polynomial-time words for the arguments. -/
theorem comp {m : ℕ} {G : (Fin m → Word) → ℕ} (hG : UFP m G) {τ : Fin m → (Fin k → Word) → Word}
    (hτ : ∀ i, FP k (τ i)) : UFP k (fun v => G (fun i => τ i v)) := FP.comp hG hτ

/-- Plugging a unary index in front of the arguments. -/
theorem at₁ {F : (Fin (k + 1) → Word) → ℕ} (hF : UFP (k + 1) F) (hJ : UFP k a) :
    UFP k (fun v => F (Fin.cons (unary (a v)) v)) := by
  refine (comp hF (τ := Fin.cons (fun v => unary (a v)) (fun i v => v i))
    (fun i => Fin.cases hJ (fun i => FP.proj i) i)).congr (fun v => ?_)
  congr 1
  funext i
  refine Fin.cases rfl (fun i => rfl) i

/-- Plugging two unary indices in front of the arguments. -/
theorem at₂ {F : (Fin (k + 2) → Word) → ℕ} (hF : UFP (k + 2) F) (hJ : UFP k a) (hQ : UFP k b) :
    UFP k (fun v => F (Fin.cons (unary (a v)) (Fin.cons (unary (b v)) v))) := by
  refine (comp hF (τ := Fin.cons (fun v => unary (a v)) (Fin.cons (fun v => unary (b v))
    (fun i v => v i))) (fun i => Fin.cases hJ (fun i => Fin.cases hQ (fun i => FP.proj i) i) i))
    |>.congr
    (fun v => ?_)
  congr 1
  funext i
  refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i

/-- Ignoring a new first argument. -/
theorem lift (ha : UFP k a) : UFP (k + 1) (fun w => a (fun i => w i.succ)) :=
  comp ha (fun i => FP.proj i.succ)

end UFP

/-! ## Helpers for arguments -/

namespace FP

/-- Substituting a new first argument and the old arguments. -/
theorem consArg {k m : ℕ} {F : (Fin (k + 1) → Word) → Word} (hF : FP (k + 1) F)
    {J : (Fin m → Word) → Word} (hJ : FP m J) {τ : Fin k → (Fin m → Word) → Word}
    (hτ : ∀ i, FP m (τ i)) : FP m (fun u => F (Fin.cons (J u) (fun i => τ i u))) := by
  refine FP.congr (FP.comp hF (hs := Fin.cons J τ) (fun i => Fin.cases hJ hτ i)) (fun u => ?_)
  congr 1
  funext i
  refine Fin.cases rfl (fun i => rfl) i

/-- All arguments concatenated. -/
theorem flattenAll : ∀ k : ℕ, FP k (fun v => (List.ofFn v).flatten)
  | 0 => FP.congr (FP.const 0 []) (fun v => by simp)
  | k + 1 => FP.congr (comp₂ append₂ (FP.proj 0)
      (FP.comp (flattenAll k) (hs := fun i v => v i.succ) (fun i => FP.proj i.succ)))
      (fun v => by simp [List.ofFn_succ])

theorem length_flattenAll {k : ℕ} (v : Fin k → Word) :
    (List.ofFn v).flatten.length = ∑ i, (v i).length := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl

theorem length_flatten_map_range_le (f : ℕ → Word) (M : ℕ) : ∀ n, (∀ j < n, (f j).length ≤ M) →
    ((List.range n).map f).flatten.length ≤ n * M
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append]
    have := length_flatten_map_range_le f M n (fun j hj => h j (by omega))
    have := h n (by omega)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Nat.succ_mul]; omega

theorem length_encWord (w : Word) : (encWord w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [encWord, bitPair] at ih ⊢; omega

/-- `encWord`s of `F(j, v)` for `j < n(v)`, concatenated. -/
theorem encRange {k : ℕ} {F : (Fin (k + 1) → Word) → Word} (hF : FP (k + 1) F)
    {n : (Fin k → Word) → ℕ} (hn : UFP k n) :
    FP k (fun v =>
      ((List.range (n v)).map fun j => encWord (F (Fin.cons (unary j) v))).flatten) := by
  obtain ⟨p, hp⟩ := FP.length_le hF
  set S : ℕ → (Fin k → Word) → Word → Word :=
    fun j v acc => acc ++ encWord (F (Fin.cons (unary j) v)) with hSdef
  have key : ∀ m v, loopN S (fun _ => []) m v =
      ((List.range m).map fun j => encWord (F (Fin.cons (unary j) v))).flatten := by
    intro m v
    induction m with
    | zero => rfl
    | succ m ih => rw [loopN, ih, List.range_succ]; simp [hSdef]
  -- the bound
  set T : (Fin (k + 1) → Word) → Word := fun w =>
    powW p (w 0 ++ (List.ofFn fun i => w i.succ).flatten ++ [true, true]) with hT
  have hTfp : FP (k + 1) T := comp₁ (powW₁ p) (comp₂ append₂ (comp₂ append₂ (FP.proj 0)
    (FP.comp (flattenAll k) (hs := fun i w => w i.succ) (fun i => FP.proj i.succ)))
    (FP.const _ _))
  have hL := loop (k := k) (S := S) (I := fun _ => [])
    (B := fun w => List.replicate ((w 0).length * (T w ++ T w ++ [true, true]).length) false)
    (FP.const k []) (comp₂ append₂ (FP.proj 1) (comp₁ encWord₁ (consArg hF
      (comp₁ unary₁ (FP.proj 0)) (fun i => FP.proj i.succ.succ))))
    (comp₂ smash₂ (FP.proj 0) (comp₂ append₂ (comp₂ append₂ hTfp hTfp) (FP.const _ _)))
    (fun w => by
      rw [key, List.length_replicate]
      apply length_flatten_map_range_le
      intro j hj
      rw [length_encWord]
      have h1 := hp (Fin.cons (unary j) fun i => w i.succ)
      rw [Fin.sum_univ_succ] at h1
      simp only [Fin.cons_zero, length_unary, Fin.cons_succ] at h1
      have h2 : (T w).length = ((w 0).length + ∑ i : Fin k, (w i.succ).length + 2) ^ p := by
        simp only [hT, length_powW, List.length_append, length_flattenAll, List.length_cons,
          List.length_nil]
      have h3 : (j + ∑ i : Fin k, (w i.succ).length + 2) ^ p ≤
          ((w 0).length + ∑ i : Fin k, (w i.succ).length + 2) ^ p :=
        Nat.pow_le_pow_left (by omega) _
      simp only [List.length_append, h2, List.length_cons, List.length_nil]
      omega)
  refine FP.congr (consArg hL hn (fun i => FP.proj i)) (fun v => ?_)
  simp only [Fin.cons_zero, length_unary, Fin.cons_succ]
  exact key _ _

end FP

/-! ## Gate triples and described families -/

namespace Circuit

/-- The kind of a gate. -/
def gtag : Gate → ℕ
  | .inp _ => 0
  | .const _ => 1
  | .not _ => 2
  | .and _ _ => 3
  | .or _ _ => 4

/-- The first argument of a gate (`1`/`0` for a constant). -/
def garg1 : Gate → ℕ
  | .inp i => i
  | .const b => if b then 1 else 0
  | .not a => a
  | .and a _ => a
  | .or a _ => a

/-- The second argument of a gate (`0` if none). -/
def garg2 : Gate → ℕ
  | .and _ b => b
  | .or _ b => b
  | _ => 0

/-- The gate with a given triple. -/
def ugate (t a b : ℕ) : Gate :=
  match t with
  | 0 => .inp a
  | 1 => .const (decide (a = 1))
  | 2 => .not a
  | 3 => .and a b
  | _ => .or a b

theorem ugate_triple (g : Gate) : ugate (gtag g) (garg1 g) (garg2 g) = g := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

/-- The default gate, read beyond the end of a gate list. -/
abbrev dflt : Gate := .const false

/-- A polynomial-time gate-valued function: its triple is polynomial-time. -/
structure GateFP (k : ℕ) (G : (Fin k → Word) → Gate) : Prop where
  tag : UFP k (fun v => gtag (G v))
  a1 : UFP k (fun v => garg1 (G v))
  a2 : UFP k (fun v => garg2 (G v))

/-- **Described family**: gate count, gates, output count and outputs are polynomial-time in the
parameters and the (unary) index. -/
structure Desc (k : ℕ) (C : (Fin k → Word) → Circuit) : Prop where
  ng : UFP k (fun v => (C v).gates.length)
  gate : GateFP (k + 1) (fun w => (C (fun i => w i.succ)).gates.getD (w 0).length dflt)
  no : UFP k (fun v => (C v).outputs.length)
  out : UFP (k + 1) (fun w => (C (fun i => w i.succ)).outputs.getD (w 0).length 0)

theorem gate_decode_code (g : Gate) : Gate.decode g.code = g := by
  cases g <;> simp [Gate.code, Gate.decode, ofBin_natBin]

theorem decode_code (C : Circuit) : Circuit.decode C.code = C := by
  cases C with
  | mk gs os =>
    simp only [Circuit.decode, Circuit.code, field_encList, List.getD_cons_zero,
      List.getD_cons_succ, decList_encList, List.map_map]
    congr 1
    · conv_rhs => rw [← List.map_id gs]
      exact List.map_congr_left (fun g _ => gate_decode_code g)
    · conv_rhs => rw [← List.map_id os]
      exact List.map_congr_left (fun o _ => ofBin_natBin o)

/-- The code of the gate with a given triple is polynomial-time. -/
theorem fp_code_ugate : FP 3 (fun u => (ugate (u 0).length (u 1).length (u 2).length).code) := by
  have e2 : ∀ {f g : (Fin 3 → Word) → Word}, FP 3 f → FP 3 g → FP 3 (fun u => encList [f u, g u]) :=
    fun hf hg => FP.congr (comp₂ append₂ (comp₁ encWord₁ hf) (comp₁ encWord₁ hg))
      (fun u => by simp [encList])
  have e3 : ∀ {f g h : (Fin 3 → Word) → Word}, FP 3 f → FP 3 g → FP 3 h →
      FP 3 (fun u => encList [f u, g u, h u]) :=
    fun hf hg hh => FP.congr (comp₂ append₂ (comp₁ encWord₁ hf) (comp₂ append₂
      (comp₁ encWord₁ hg) (comp₁ encWord₁ hh))) (fun u => by simp [encList])
  have nb : ∀ i : Fin 3, FP 3 (fun u => natBin (u i).length) := fun i => comp₁ natBinU (FP.proj i)
  have isn : ∀ c : ℕ, Pred 3 (fun u => (u 0).length = (unary c).length) := fun c =>
    Pred.eqU (FP.proj 0) (FP.const 3 _)
  refine FP.congr (ite' (isn 0) (e2 (FP.const 3 (natBin 0)) (nb 1))
    (ite' (isn 1) (e2 (FP.const 3 (natBin 1)) (ite' (Pred.eqU (FP.proj 1) (FP.const 3 (unary 1)))
      (FP.const 3 [true]) (FP.const 3 [false])))
    (ite' (isn 2) (e2 (FP.const 3 (natBin 2)) (nb 1))
    (ite' (isn 3) (e3 (FP.const 3 (natBin 3)) (nb 1) (nb 2))
      (e3 (FP.const 3 (natBin 4)) (nb 1) (nb 2)))))) (fun u => ?_)
  simp only [length_unary]
  generalize (u 0).length = t
  generalize (u 1).length = a
  rcases t with _ | _ | _ | _ | t
  · simp [ugate, Gate.code]
  · by_cases ha : a = 1 <;> simp [ugate, Gate.code, ha]
  · simp [ugate, Gate.code]
  · simp [ugate, Gate.code]
  · simp [ugate, Gate.code]

theorem map_eq_range_getD {α β : Type*} (l : List α) (d : α) (f : α → β) :
    l.map f = (List.range l.length).map (fun j => f (l.getD j d)) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]

/-- **A described family has polynomial-time codes.** -/
theorem Desc.code {k : ℕ} {C : (Fin k → Word) → Circuit} (hC : Desc k C) :
    FP k (fun v => (C v).code) := by
  have hg : FP (k + 1) (fun w => ((C (fun i => w i.succ)).gates.getD (w 0).length dflt).code) :=
    FP.congr (compV₃ fp_code_ugate hC.gate.tag hC.gate.a1 hC.gate.a2)
      (fun w => by simp [ugate_triple])
  have ho : FP (k + 1) (fun w => natBin ((C (fun i => w i.succ)).outputs.getD (w 0).length 0)) :=
    FP.congr (comp₁ natBinU hC.out) (fun w => by simp)
  have h1 := FP.encRange hg hC.ng
  have h2 := FP.encRange ho hC.no
  refine FP.congr (comp₂ append₂ (comp₁ encWord₁ h1) (comp₁ encWord₁ h2)) (fun v => ?_)
  simp only [Fin.cons_zero, length_unary, Fin.cons_succ]
  rw [Circuit.code, encList, encList, encList, map_eq_range_getD (C v).gates dflt,
    map_eq_range_getD (C v).outputs 0]
  simp [List.map_map, Function.comp_def]

/-! ## Reparametrization -/

theorem UFP.reidx {m k : ℕ} {G : (Fin (m + 1) → Word) → ℕ} (hG : UFP (m + 1) G)
    {τ : Fin m → (Fin k → Word) → Word} (hτ : ∀ i, FP k (τ i)) :
    UFP (k + 1) (fun w => G (Fin.cons (w 0) (fun i => τ i (fun j => w j.succ)))) :=
  FP.consArg (F := fun w => unary (G w)) hG (FP.proj 0)
    (fun i => FP.comp (hτ i) (hs := fun j w => w j.succ) (fun j => FP.proj j.succ))

/-- A new index, the same parameters. -/
theorem UFP.reindex {k : ℕ} {G : (Fin (k + 1) → Word) → ℕ} (hG : UFP (k + 1) G)
    {J : (Fin (k + 1) → Word) → ℕ} (hJ : UFP (k + 1) J) :
    UFP (k + 1) (fun w => G (Fin.cons (unary (J w)) (fun i => w i.succ))) :=
  FP.consArg (F := fun w => unary (G w)) hG hJ (fun i => FP.proj i.succ)

/-- Two new indices in front of the parameters. -/
theorem UFP.reindex₂ {k : ℕ} {G : (Fin (k + 2) → Word) → ℕ} (hG : UFP (k + 2) G)
    {R Q : (Fin (k + 1) → Word) → ℕ} (hR : UFP (k + 1) R) (hQ : UFP (k + 1) Q) :
    UFP (k + 1)
      (fun w => G (Fin.cons (unary (R w)) (Fin.cons (unary (Q w)) (fun i => w i.succ)))) := by
  refine (UFP.comp hG (τ := Fin.cons (fun w => unary (R w)) (Fin.cons (fun w => unary (Q w))
    (fun i w => w i.succ))) (fun i => Fin.cases hR (fun i => Fin.cases hQ
    (fun i => FP.proj i.succ) i) i)).congr (fun w => ?_)
  congr 1
  funext i
  refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i

namespace GateFP

variable {k : ℕ}

theorem congr {G G' : (Fin k → Word) → Gate} (hG : GateFP k G) (e : ∀ v, G v = G' v) :
    GateFP k G' :=
  ⟨UFP.congr hG.tag (fun v => by rw [e]), UFP.congr hG.a1 (fun v => by rw [e]),
    UFP.congr hG.a2 (fun v => by rw [e])⟩

theorem reidx {m : ℕ} {G : (Fin (m + 1) → Word) → Gate} (hG : GateFP (m + 1) G)
    {τ : Fin m → (Fin k → Word) → Word} (hτ : ∀ i, FP k (τ i)) :
    GateFP (k + 1) (fun w => G (Fin.cons (w 0) (fun i => τ i (fun j => w j.succ)))) :=
  ⟨UFP.reidx hG.tag hτ, UFP.reidx hG.a1 hτ, UFP.reidx hG.a2 hτ⟩

theorem reindex {G : (Fin (k + 1) → Word) → Gate} (hG : GateFP (k + 1) G)
    {J : (Fin (k + 1) → Word) → ℕ} (hJ : UFP (k + 1) J) :
    GateFP (k + 1) (fun w => G (Fin.cons (unary (J w)) (fun i => w i.succ))) :=
  ⟨UFP.reindex hG.tag hJ, UFP.reindex hG.a1 hJ, UFP.reindex hG.a2 hJ⟩

theorem reindex₂ {G : (Fin (k + 2) → Word) → Gate} (hG : GateFP (k + 2) G)
    {R Q : (Fin (k + 1) → Word) → ℕ} (hR : UFP (k + 1) R) (hQ : UFP (k + 1) Q) :
    GateFP (k + 1)
      (fun w => G (Fin.cons (unary (R w)) (Fin.cons (unary (Q w)) (fun i => w i.succ)))) :=
  ⟨UFP.reindex₂ hG.tag hR hQ, UFP.reindex₂ hG.a1 hR hQ, UFP.reindex₂ hG.a2 hR hQ⟩

theorem ite_lt {a b : (Fin k → Word) → ℕ} (ha : UFP k a) (hb : UFP k b)
    {G₁ G₂ : (Fin k → Word) → Gate} (h₁ : GateFP k G₁) (h₂ : GateFP k G₂) :
    GateFP k (fun v => if a v < b v then G₁ v else G₂ v) :=
  ⟨UFP.congr (UFP.ite_lt ha hb h₁.tag h₂.tag) (fun v => by split_ifs <;> rfl),
    UFP.congr (UFP.ite_lt ha hb h₁.a1 h₂.a1) (fun v => by split_ifs <;> rfl),
    UFP.congr (UFP.ite_lt ha hb h₁.a2 h₂.a2) (fun v => by split_ifs <;> rfl)⟩

/-- A gate given by polynomial-time triple components. -/
theorem ofTriple {t a b : (Fin k → Word) → ℕ} (ht : UFP k t) (ha : UFP k a) (hb : UFP k b)
    {G : (Fin k → Word) → Gate} (hG : ∀ v, gtag (G v) = t v ∧ garg1 (G v) = a v ∧
      garg2 (G v) = b v) : GateFP k G :=
  ⟨UFP.congr ht (fun v => (hG v).1.symm), UFP.congr ha (fun v => (hG v).2.1.symm),
    UFP.congr hb (fun v => (hG v).2.2.symm)⟩

/-- Shifting the wire references. -/
theorem shiftW {G : (Fin k → Word) → Gate} (hG : GateFP k G) {n : (Fin k → Word) → ℕ}
    (hn : UFP k n) : GateFP k (fun v => Circuit.shiftW (n v) (G v)) :=
  ofTriple hG.tag (UFP.ite_le (UFP.const 2) hG.tag (UFP.add hG.a1 hn) hG.a1)
    (UFP.ite_le (UFP.const 3) hG.tag (UFP.add hG.a2 hn) hG.a2) (fun v => by
      cases G v <;> simp [Circuit.shiftW, gtag, garg1, garg2])

end GateFP

theorem Desc.comp {m k : ℕ} {C : (Fin m → Word) → Circuit} (hC : Desc m C)
    {τ : Fin m → (Fin k → Word) → Word} (hτ : ∀ i, FP k (τ i)) :
    Desc k (fun v => C (fun i => τ i v)) :=
  ⟨UFP.comp hC.ng hτ, (hC.gate.reidx hτ).congr (fun w => by simp),
    UFP.comp hC.no hτ, UFP.congr (UFP.reidx hC.out hτ) (fun w => by simp)⟩

/-! ## Lists by entries -/

theorem getD_append_cond {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ) :
    (l₁ ++ l₂).getD j d = if j < l₁.length then l₁.getD j d else l₂.getD (j - l₁.length) d := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

theorem getD_map_of_default {α β : Type*} (l : List α) (d : α) (f : α → β) (j : ℕ) :
    (l.map f).getD j (f d) = f (l.getD j d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem getD_map_cond {α β : Type*} (l : List α) (d : α) (e : β) (f : α → β) (j : ℕ) :
    (l.map f).getD j e = if j < l.length then f (l.getD j d) else e := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem getD_range_map {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (j : ℕ) :
    ((List.range n).map f).getD j d = if j < n then f j else d := by
  rw [getD_map_cond _ 0]
  simp only [List.length_range]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range]
  · rfl

theorem getD_range (n j : ℕ) : (List.range n).getD j 0 = if j < n then j else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-! ## Selection circuits -/

/-- The kind of a source: `0` input, `1` constant. -/
def stag : Src → ℕ
  | .inp _ => 0
  | .lit _ => 1

/-- The value of a source: the input position, or `1`/`0`. -/
def sval : Src → ℕ
  | .inp i => i
  | .lit b => if b then 1 else 0

/-- The default source. -/
abbrev dsrc : Src := .lit false

/-- A polynomial-time source. -/
structure SrcFP (k : ℕ) (s : (Fin k → Word) → Src) : Prop where
  tag : UFP k (fun v => stag (s v))
  val : UFP k (fun v => sval (s v))

namespace SrcFP

variable {k : ℕ}

theorem congr {s s' : (Fin k → Word) → Src} (h : SrcFP k s) (e : ∀ v, s v = s' v) : SrcFP k s' :=
  ⟨UFP.congr h.tag (fun v => by rw [e]), UFP.congr h.val (fun v => by rw [e])⟩

theorem inp {a : (Fin k → Word) → ℕ} (ha : UFP k a) : SrcFP k (fun v => .inp (a v)) :=
  ⟨UFP.const 0, ha⟩

theorem lit (b : Bool) : SrcFP k (fun _ => .lit b) := ⟨UFP.const 1, UFP.const _⟩

theorem litU {b : (Fin k → Word) → Bool} (hb : UFP k (fun v => if b v then 1 else 0)) :
    SrcFP k (fun v => .lit (b v)) := ⟨UFP.const 1, hb⟩

theorem ite_lt {a b : (Fin k → Word) → ℕ} (ha : UFP k a) (hb : UFP k b)
    {s₁ s₂ : (Fin k → Word) → Src} (h₁ : SrcFP k s₁) (h₂ : SrcFP k s₂) :
    SrcFP k (fun v => if a v < b v then s₁ v else s₂ v) :=
  ⟨UFP.congr (UFP.ite_lt ha hb h₁.tag h₂.tag) (fun v => by split_ifs <;> rfl),
    UFP.congr (UFP.ite_lt ha hb h₁.val h₂.val) (fun v => by split_ifs <;> rfl)⟩

theorem ite_eq {a b : (Fin k → Word) → ℕ} (ha : UFP k a) (hb : UFP k b)
    {s₁ s₂ : (Fin k → Word) → Src} (h₁ : SrcFP k s₁) (h₂ : SrcFP k s₂) :
    SrcFP k (fun v => if a v = b v then s₁ v else s₂ v) :=
  ⟨UFP.congr (UFP.ite_eq ha hb h₁.tag h₂.tag) (fun v => by split_ifs <;> rfl),
    UFP.congr (UFP.ite_eq ha hb h₁.val h₂.val) (fun v => by split_ifs <;> rfl)⟩

end SrcFP

/-- A polynomial-time list of sources. -/
structure SL (k : ℕ) (L : (Fin k → Word) → List Src) : Prop where
  len : UFP k (fun v => (L v).length)
  src : SrcFP (k + 1) (fun w => (L (fun i => w i.succ)).getD (w 0).length dsrc)

namespace SL

variable {k : ℕ}

theorem ofRange {n : (Fin k → Word) → ℕ} (hn : UFP k n) {φ : (Fin k → Word) → ℕ → Src}
    (hφ : SrcFP (k + 1) (fun w => φ (fun i => w i.succ) (w 0).length)) :
    SL k (fun v => (List.range (n v)).map (φ v)) :=
  ⟨UFP.congr hn (fun v => by simp), (SrcFP.ite_lt (UFP.len 0) (UFP.lift hn) hφ
    (SrcFP.lit false)).congr (fun w => by rw [getD_range_map])⟩

theorem append {L₁ L₂ : (Fin k → Word) → List Src} (h₁ : SL k L₁) (h₂ : SL k L₂) :
    SL k (fun v => L₁ v ++ L₂ v) :=
  ⟨UFP.congr (UFP.add h₁.len h₂.len) (fun v => by simp),
    (SrcFP.ite_lt (UFP.len 0) (UFP.lift h₁.len) h₁.src
      ⟨UFP.reindex h₂.src.tag (UFP.sub (UFP.len 0) (UFP.lift h₁.len)),
        UFP.reindex h₂.src.val (UFP.sub (UFP.len 0) (UFP.lift h₁.len))⟩).congr
      (fun w => by rw [getD_append_cond]; simp)⟩

theorem single {s : (Fin k → Word) → Src} (hs : SrcFP k s) : SL k (fun v => [s v]) :=
  ⟨UFP.const 1, (SrcFP.ite_lt (UFP.len 0) (UFP.const 1)
    ⟨UFP.lift hs.tag, UFP.lift hs.val⟩ (SrcFP.lit false)).congr (fun w => by
      split_ifs with h
      · rw [show (w 0).length = 0 by omega]; rfl
      · rw [List.getD_eq_default _ _ (by simp; omega)])⟩

end SL

theorem Src.gate_triple (s : Src) :
    gtag (Src.gate s) = stag s ∧ garg1 (Src.gate s) = sval s ∧ garg2 (Src.gate s) = 0 := by
  cases s <;> simp [Src.gate, gtag, garg1, garg2, stag, sval]

theorem Desc.sel {k : ℕ} {L : (Fin k → Word) → List Src} (hL : SL k L) :
    Desc k (fun v => sel (L v)) :=
  ⟨UFP.congr hL.len (fun v => by simp),
    GateFP.ofTriple hL.src.tag hL.src.val (UFP.const 0) (fun w => by
      simp only [Circuit.sel]
      rw [show (dflt : Gate) = Src.gate dsrc from rfl, getD_map_of_default]
      exact Src.gate_triple _),
    UFP.congr hL.len (fun v => by simp),
    UFP.congr (UFP.ite_lt (UFP.len 0) (UFP.lift hL.len) (UFP.len 0) (UFP.const 0))
      (fun w => by simp only [Circuit.sel]; rw [getD_range])⟩

theorem GateFP.fixed {k : ℕ} : ∀ gs : List Gate, GateFP (k + 1) (fun w => gs.getD (w 0).length dflt)
  | [] => GateFP.ofTriple (UFP.const 1) (UFP.const 0) (UFP.const 0)
      (fun w => by simp [gtag, garg1, garg2])
  | g :: gs => (GateFP.ite_lt (UFP.len 0) (UFP.const 1)
      (GateFP.ofTriple (UFP.const (gtag g)) (UFP.const (garg1 g)) (UFP.const (garg2 g))
        (G := fun _ => g) (fun _ => ⟨rfl, rfl, rfl⟩))
      ((GateFP.fixed gs).reindex (UFP.sub (UFP.len 0) (UFP.const 1)))).congr (fun w => by
        split_ifs with h
        · rw [show (w 0).length = 0 by omega]; rfl
        · simp only [Fin.cons_zero, length_unary]
          rw [show (w 0).length = (w 0).length - 1 + 1 by omega, List.getD_cons_succ]
          rfl)

theorem UFP.fixed {k : ℕ} : ∀ os : List ℕ, UFP (k + 1) (fun w => os.getD (w 0).length 0)
  | [] => UFP.congr (UFP.const 0) (fun w => by simp)
  | o :: os => UFP.congr (UFP.ite_lt (UFP.len 0) (UFP.const 1) (UFP.const o)
      (UFP.reindex (UFP.fixed os) (UFP.sub (UFP.len 0) (UFP.const 1)))) (fun w => by
        split_ifs with h
        · rw [show (w 0).length = 0 by omega]; rfl
        · simp only [Fin.cons_zero, length_unary]
          rw [show (w 0).length = (w 0).length - 1 + 1 by omega, List.getD_cons_succ]
          simp)

/-- A fixed circuit. -/
theorem Desc.const {k : ℕ} (C : Circuit) : Desc k (fun _ => C) :=
  ⟨UFP.const _, GateFP.fixed C.gates, UFP.const _, UFP.fixed C.outputs⟩

/-! ## Parallel and sequential composition -/

@[simp] theorem gates_par (C₁ C₂ : Circuit) :
    (par C₁ C₂).gates.length = C₁.gates.length + C₂.gates.length := by simp [par]

@[simp] theorem outputs_par (C₁ C₂ : Circuit) :
    (par C₁ C₂).outputs.length = C₁.outputs.length + C₂.outputs.length := by simp [par]

@[simp] theorem gates_seq (C₁ C₂ : Circuit) :
    (seq C₁ C₂).gates.length = C₁.gates.length + C₂.gates.length := by simp [seq]

theorem shiftW_dflt (n : ℕ) : shiftW n dflt = dflt := rfl

theorem relabel_dflt (C : Circuit) : relabel C dflt = dflt := rfl

theorem par_gates_getD (C₁ C₂ : Circuit) (j : ℕ) :
    (par C₁ C₂).gates.getD j dflt = if j < C₁.gates.length then C₁.gates.getD j dflt
      else shiftW C₁.gates.length (C₂.gates.getD (j - C₁.gates.length) dflt) := by
  simp only [par]
  have := getD_map_of_default C₂.gates dflt (shiftW C₁.gates.length) (j - C₁.gates.length)
  rw [shiftW_dflt] at this
  rw [getD_append_cond, this]

theorem par_outputs_getD (C₁ C₂ : Circuit) (j : ℕ) :
    (par C₁ C₂).outputs.getD j 0 = if j < C₁.outputs.length then
      (if C₁.outputs.getD j 0 < C₁.gates.length then C₁.outputs.getD j 0
        else C₁.gates.length + C₂.gates.length)
      else if j - C₁.outputs.length < C₂.outputs.length then
        C₂.outputs.getD (j - C₁.outputs.length) 0 + C₁.gates.length else 0 := by
  simp only [par]
  rw [getD_append_cond]
  simp only [List.length_map]
  split_ifs <;> simp_all

theorem seq_gates_getD (C₁ C₂ : Circuit) (j : ℕ) :
    (seq C₁ C₂).gates.getD j dflt = if j < C₁.gates.length then C₁.gates.getD j dflt
      else relabel C₁ (C₂.gates.getD (j - C₁.gates.length) dflt) := by
  simp only [seq]
  have := getD_map_of_default C₂.gates dflt (relabel C₁) (j - C₁.gates.length)
  rw [relabel_dflt] at this
  rw [getD_append_cond, this]

theorem seq_outputs_getD (C₁ C₂ : Circuit) (j : ℕ) :
    (seq C₁ C₂).outputs.getD j 0 = if j < C₂.outputs.length then
      C₂.outputs.getD j 0 + C₁.gates.length else 0 := by
  simp only [seq]
  rw [getD_map_cond (d := 0)]

theorem relabel_triple (C₁ : Circuit) (g : Gate) :
    let o := C₁.outputs.getD (garg1 g) 0
    let c := if garg1 g < C₁.outputs.length then (if o < C₁.gates.length then 1 else 0) else 0
    gtag (relabel C₁ g) = (if gtag g = 0 then (if c = 1 then 4 else 1) else gtag g) ∧
    garg1 (relabel C₁ g) = (if gtag g = 0 then (if c = 1 then o else 0) else
      if 2 ≤ gtag g then garg1 g + C₁.gates.length else garg1 g) ∧
    garg2 (relabel C₁ g) = (if gtag g = 0 then (if c = 1 then o else 0) else
      if 3 ≤ gtag g then garg2 g + C₁.gates.length else garg2 g) := by
  intro o c
  cases g with
  | inp i =>
    simp only [relabel, gtag, garg1, garg2, if_true, o, c]
    by_cases hi : i < C₁.outputs.length
    · rw [List.getElem?_eq_getElem hi]
      simp only [if_pos hi, List.getD_eq_getElem _ _ hi]
      split_ifs <;> simp_all
    · rw [List.getElem?_eq_none (by omega)]
      simp [hi]
  | const b => cases b <;> simp [relabel, gtag, garg1, garg2]
  | «not» a => simp [relabel, gtag, garg1, garg2]
  | and a b => simp [relabel, gtag, garg1, garg2]
  | or a b => simp [relabel, gtag, garg1, garg2]

/-- Relabelling a polynomial-time gate against a polynomial-time circuit. -/
theorem GateFP.relabel {k : ℕ} {C₁ : (Fin k → Word) → Circuit} {G : (Fin k → Word) → Gate}
    (hn : UFP k (fun v => (C₁ v).gates.length)) (hno : UFP k (fun v => (C₁ v).outputs.length))
    (hG : GateFP k G) (ho : UFP k (fun v => (C₁ v).outputs.getD (garg1 (G v)) 0)) :
    GateFP k (fun v => Circuit.relabel (C₁ v) (G v)) := by
  have hc := UFP.ite_lt hG.a1 hno (UFP.ite_lt ho hn (UFP.const 1) (UFP.const 0)) (UFP.const 0)
  refine GateFP.ofTriple
    (UFP.ite_eq hG.tag (UFP.const 0) (UFP.ite_eq hc (UFP.const 1) (UFP.const 4) (UFP.const 1))
      hG.tag)
    (UFP.ite_eq hG.tag (UFP.const 0) (UFP.ite_eq hc (UFP.const 1) ho (UFP.const 0))
      (UFP.ite_le (UFP.const 2) hG.tag (UFP.add hG.a1 hn) hG.a1))
    (UFP.ite_eq hG.tag (UFP.const 0) (UFP.ite_eq hc (UFP.const 1) ho (UFP.const 0))
      (UFP.ite_le (UFP.const 3) hG.tag (UFP.add hG.a2 hn) hG.a2)) (fun v => ?_)
  exact relabel_triple (C₁ v) (G v)

theorem Desc.par {k : ℕ} {C₁ C₂ : (Fin k → Word) → Circuit} (h₁ : Desc k C₁) (h₂ : Desc k C₂) :
    Desc k (fun v => par (C₁ v) (C₂ v)) := by
  have hj := UFP.sub (UFP.len 0) (UFP.lift h₁.ng)
  have hjo := UFP.sub (UFP.len 0) (UFP.lift h₁.no)
  refine ⟨UFP.congr (UFP.add h₁.ng h₂.ng) (fun v => by simp),
    (GateFP.ite_lt (UFP.len 0) (UFP.lift h₁.ng) h₁.gate
      ((h₂.gate.reindex hj).shiftW (UFP.lift h₁.ng))).congr (fun w => ?_),
    UFP.congr (UFP.add h₁.no h₂.no) (fun v => by simp),
    UFP.congr (UFP.ite_lt (UFP.len 0) (UFP.lift h₁.no)
      (UFP.ite_lt h₁.out (UFP.lift h₁.ng) h₁.out (UFP.add (UFP.lift h₁.ng) (UFP.lift h₂.ng)))
      (UFP.ite_lt hjo (UFP.lift h₂.no) (UFP.add (UFP.reindex h₂.out hjo) (UFP.lift h₁.ng))
        (UFP.const 0))) (fun w => ?_)⟩
  · rw [par_gates_getD]; simp
  · rw [par_outputs_getD]; simp

theorem Desc.seq {k : ℕ} {C₁ C₂ : (Fin k → Word) → Circuit} (h₁ : Desc k C₁) (h₂ : Desc k C₂) :
    Desc k (fun v => seq (C₁ v) (C₂ v)) := by
  have hj := UFP.sub (UFP.len 0) (UFP.lift h₁.ng)
  have hG := h₂.gate.reindex hj
  refine ⟨UFP.congr (UFP.add h₁.ng h₂.ng) (fun v => by simp),
    (GateFP.ite_lt (UFP.len 0) (UFP.lift h₁.ng) h₁.gate
      (GateFP.relabel (C₁ := fun w => C₁ (fun i => w i.succ)) (UFP.lift h₁.ng) (UFP.lift h₁.no) hG
        (UFP.congr (UFP.reindex h₁.out hG.a1) (fun w => by simp)))).congr (fun w => ?_),
    UFP.congr h₂.no (fun v => by simp [Circuit.seq]),
    UFP.congr (UFP.ite_lt (UFP.len 0) (UFP.lift h₂.no) (UFP.add h₂.out (UFP.lift h₁.ng))
      (UFP.const 0)) (fun w => ?_)⟩
  · rw [seq_gates_getD]; simp
  · rw [seq_outputs_getD]

/-! ## Iterated composition -/

theorem parN_closed (F : ℕ → Circuit) (nF nO : ℕ) (hg : ∀ q, (F q).gates.length = nF)
    (ho : ∀ q, (F q).outputs.length = nO) (hwf : ∀ q, ∀ o ∈ (F q).outputs, o < nF) : ∀ m,
    (parN F m).gates.length = m * nF ∧ (parN F m).outputs.length = m * nO ∧
    (∀ o ∈ (parN F m).outputs, o < m * nF) ∧
    (∀ j, (parN F m).gates.getD j dflt = if j < m * nF then
      shiftW (j / nF * nF) ((F (j / nF)).gates.getD (j % nF) dflt) else dflt) ∧
    (∀ j, (parN F m).outputs.getD j 0 = if j < m * nO then
      (F (j / nO)).outputs.getD (j % nO) 0 + j / nO * nF else 0)
  | 0 => by simp [parN]
  | m + 1 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := parN_closed F nF nO hg ho hwf m
    refine ⟨by simp [parN, h1, hg]; ring, by simp [parN, h2, ho]; ring, ?_, ?_, ?_⟩
    · intro o hmem
      simp only [parN, par, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨o', ho', rfl⟩ | ⟨o', ho', rfl⟩
      · have := h3 o' ho'
        rw [if_pos (by rw [h1]; exact this)]
        nlinarith
      · have := hwf m o' ho'
        rw [h1]; nlinarith
    · intro j
      rw [parN, par_gates_getD, h1, h4]
      by_cases hj : j < m * nF
      · rw [if_pos hj, if_pos hj, if_pos (by nlinarith)]
      · rw [if_neg hj]
        by_cases hj' : j < (m + 1) * nF
        · rw [if_pos hj']
          have hq : j / nF = m := Nat.div_eq_of_lt_le (by omega) hj'
          have hr : j % nF = j - m * nF := by
            rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
          rw [hq, hr]
        · rw [if_neg hj', List.getD_eq_default _ _ (by rw [hg]; rw [Nat.succ_mul] at hj'; omega)]
          rfl
    · intro j
      rw [parN, par_outputs_getD, h1, h2, ho, hg]
      by_cases hj : j < m * nO
      · have hmem : (parN F m).outputs.getD j 0 ∈ (parN F m).outputs := by
          rw [List.getD_eq_getElem _ _ (by rw [h2]; exact hj)]; exact List.getElem_mem _
        rw [if_pos hj, if_pos (h3 _ hmem), h5, if_pos hj, if_pos (by nlinarith)]
      · rw [if_neg hj]
        by_cases hj' : j < (m + 1) * nO
        · rw [if_pos (by rw [Nat.succ_mul] at hj'; omega), if_pos hj']
          have hq : j / nO = m := Nat.div_eq_of_lt_le (by omega) hj'
          have hr : j % nO = j - m * nO := by
            rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
          rw [hq, hr]
        · rw [if_neg (by rw [Nat.succ_mul] at hj'; omega), if_neg hj']

theorem iterSeq_closed (I : Circuit) (S : ℕ → Circuit) (nS nO : ℕ)
    (hg : ∀ s, (S s).gates.length = nS) (ho : ∀ s, (S s).outputs.length = nO) : ∀ t,
    (iterSeq I S t).gates.length = I.gates.length + t * nS ∧
    (iterSeq I S t).outputs.length = (if t = 0 then I.outputs.length else nO) ∧
    (∀ i, (iterSeq I S t).outputs.getD i 0 = if t = 0 then I.outputs.getD i 0 else
      if i < nO then (S (t - 1)).outputs.getD i 0 + (I.gates.length + (t - 1) * nS) else 0) ∧
    (∀ j, (iterSeq I S t).gates.getD j dflt = if j < I.gates.length then I.gates.getD j dflt
      else if j - I.gates.length < t * nS then
        relabel (iterSeq I S ((j - I.gates.length) / nS))
          ((S ((j - I.gates.length) / nS)).gates.getD ((j - I.gates.length) % nS) dflt)
      else dflt)
  | 0 => by
    refine ⟨by simp [iterSeq], by simp [iterSeq], fun i => by simp [iterSeq], fun j => ?_⟩
    simp only [iterSeq, Nat.zero_mul, Nat.not_lt_zero, if_false]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  | t + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := iterSeq_closed I S nS nO hg ho t
    refine ⟨by simp [iterSeq, h1, hg]; ring, by simp [iterSeq, ho], fun i => ?_, fun j => ?_⟩
    · rw [iterSeq, seq_outputs_getD, ho, h1]
      simp
    · rw [iterSeq, seq_gates_getD, h1, h4]
      by_cases hj : j < I.gates.length
      · rw [if_pos (by omega), if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]
        by_cases hj2 : j < I.gates.length + t * nS
        · rw [if_pos hj2, if_pos (by omega), if_pos (by rw [Nat.succ_mul]; omega)]
        · rw [if_neg hj2]
          by_cases hj3 : j - I.gates.length < (t + 1) * nS
          · rw [if_pos hj3]
            have hq : (j - I.gates.length) / nS = t := Nat.div_eq_of_lt_le (by omega) hj3
            have hr : (j - I.gates.length) % nS = j - (I.gates.length + t * nS) := by
              rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]; omega
            rw [hq, hr]
          · rw [if_neg hj3, List.getD_eq_default _ _ (by rw [hg]; rw [Nat.succ_mul] at hj3; omega)]
            rfl

theorem GateFP.dflt' {k : ℕ} : GateFP k (fun _ => dflt) :=
  GateFP.ofTriple (UFP.const 1) (UFP.const 0) (UFP.const 0) (fun _ => ⟨rfl, rfl, rfl⟩)

theorem Desc.parN {k : ℕ} {F : (Fin (k + 1) → Word) → Circuit} (hF : Desc (k + 1) F)
    {m nF nO : (Fin k → Word) → ℕ} (hm : UFP k m) (hnF : UFP k nF) (hnO : UFP k nO)
    (hg : ∀ q v, (F (Fin.cons (unary q) v)).gates.length = nF v)
    (ho : ∀ q v, (F (Fin.cons (unary q) v)).outputs.length = nO v)
    (hwf : ∀ q v, ∀ o ∈ (F (Fin.cons (unary q) v)).outputs, o < nF v) :
    Desc k (fun v => Circuit.parN (fun q => F (Fin.cons (unary q) v)) (m v)) := by
  have P := fun v => parN_closed (fun q => F (Fin.cons (unary q) v)) (nF v) (nO v)
    (fun q => hg q v) (fun q => ho q v) (fun q => hwf q v) (m v)
  have hQ := UFP.div (UFP.len 0) (UFP.lift hnF)
  have hR := UFP.mod (UFP.len 0) (UFP.lift hnF)
  have hQ' := UFP.div (UFP.len 0) (UFP.lift hnO)
  have hR' := UFP.mod (UFP.len 0) (UFP.lift hnO)
  refine ⟨UFP.congr (UFP.mul hm hnF) (fun v => (P v).1.symm),
    (GateFP.ite_lt (UFP.len 0) (UFP.lift (UFP.mul hm hnF))
      ((hF.gate.reindex₂ hR hQ).shiftW (UFP.mul hQ (UFP.lift hnF))) GateFP.dflt').congr
      (fun w => ?_),
    UFP.congr (UFP.mul hm hnO) (fun v => (P v).2.1.symm),
    UFP.congr (UFP.ite_lt (UFP.len 0) (UFP.lift (UFP.mul hm hnO))
      (UFP.add (UFP.reindex₂ hF.out hR' hQ') (UFP.mul hQ' (UFP.lift hnF))) (UFP.const 0))
      (fun w => ?_)⟩
  · rw [(P _).2.2.2.1]; simp
  · rw [(P _).2.2.2.2]; simp

theorem Desc.iterSeq {k : ℕ} {I : (Fin k → Word) → Circuit} (hI : Desc k I)
    {S : (Fin (k + 1) → Word) → Circuit} (hS : Desc (k + 1) S)
    {t nS nO : (Fin k → Word) → ℕ} (ht : UFP k t) (hnS : UFP k nS) (hnO : UFP k nO)
    (hg : ∀ s v, (S (Fin.cons (unary s) v)).gates.length = nS v)
    (ho : ∀ s v, (S (Fin.cons (unary s) v)).outputs.length = nO v) :
    Desc k (fun v => Circuit.iterSeq (I v) (fun s => S (Fin.cons (unary s) v)) (t v)) := by
  have P := fun v => iterSeq_closed (I v) (fun s => S (Fin.cons (unary s) v)) (nS v) (nO v)
    (fun s => hg s v) (fun s => ho s v)
  have hd := UFP.sub (UFP.len 0) (UFP.lift hI.ng)
  have hQ := UFP.div hd (UFP.lift hnS)
  have hR := UFP.mod hd (UFP.lift hnS)
  have hG := hS.gate.reindex₂ hR hQ
  have hQ1 := UFP.sub hQ (UFP.const 1)
  have hrel := GateFP.relabel
    (C₁ := fun w => Circuit.iterSeq (I (fun i => w i.succ)) (fun s => S (Fin.cons (unary s)
      (fun i => w i.succ))) (((w 0).length - (I (fun i => w i.succ)).gates.length) /
        nS (fun i => w i.succ)))
    (UFP.congr (UFP.add (UFP.lift hI.ng) (UFP.mul hQ (UFP.lift hnS)))
      (fun w => ((P _ _).1).symm))
    (UFP.congr (UFP.ite_eq hQ (UFP.const 0) (UFP.lift hI.no) (UFP.lift hnO))
      (fun w => ((P _ _).2.1).symm)) hG
    (UFP.congr (UFP.ite_eq hQ (UFP.const 0) (UFP.reindex hI.out hG.a1)
      (UFP.ite_lt hG.a1 (UFP.lift hnO) (UFP.add (UFP.reindex₂ hS.out hG.a1 hQ1)
        (UFP.add (UFP.lift hI.ng) (UFP.mul hQ1 (UFP.lift hnS)))) (UFP.const 0)))
      (fun w => by rw [(P _ _).2.2.1]; simp))
  refine ⟨UFP.congr (UFP.add hI.ng (UFP.mul ht hnS)) (fun v => ((P v _).1).symm),
    (GateFP.ite_lt (UFP.len 0) (UFP.lift hI.ng) hI.gate
      (GateFP.ite_lt hd (UFP.lift (UFP.mul ht hnS)) hrel GateFP.dflt')).congr (fun w => ?_),
    UFP.congr (UFP.ite_eq ht (UFP.const 0) hI.no hnO) (fun v => ((P v _).2.1).symm),
    UFP.congr (UFP.ite_eq (UFP.lift ht) (UFP.const 0) hI.out
      (UFP.ite_lt (UFP.len 0) (UFP.lift hnO) (UFP.add (UFP.reindex₂ hS.out (UFP.len 0)
        (UFP.sub (UFP.lift ht) (UFP.const 1))) (UFP.add (UFP.lift hI.ng)
          (UFP.mul (UFP.sub (UFP.lift ht) (UFP.const 1)) (UFP.lift hnS)))) (UFP.const 0)))
      (fun w => ?_)⟩
  · rw [(P _ _).2.2.2]; simp
  · rw [(P _ _).2.2.1]; simp

/-! ## More closure facts -/

theorem Desc.congr {k : ℕ} {C C' : (Fin k → Word) → Circuit} (h : Desc k C) (e : ∀ v, C v = C' v) :
    Desc k C' := by
  have : C = C' := funext e
  exact this ▸ h

theorem SL.congr {k : ℕ} {L L' : (Fin k → Word) → List Src} (h : SL k L) (e : ∀ v, L v = L' v) :
    SL k L' := by
  have : L = L' := funext e
  exact this ▸ h

theorem UFP.sum {k m : ℕ} {f : Fin m → (Fin k → Word) → ℕ} (hf : ∀ i, UFP k (f i)) :
    UFP k (fun v => ∑ i, f i v) := by
  induction m with
  | zero => exact UFP.congr (UFP.const 0) (fun v => by simp)
  | succ m ih =>
    exact UFP.congr (UFP.add (hf 0) (ih (fun i => hf i.succ)))
      (fun v => by rw [Fin.sum_univ_succ])

theorem Desc.parL_ofFn {k : ℕ} : ∀ {m : ℕ} {D : Fin m → (Fin k → Word) → Circuit},
    (∀ i, Desc k (D i)) → Desc k (fun v => parL (List.ofFn fun i => D i v))
  | 0, _, _ => (Desc.const (k := k) ⟨[], []⟩).congr (fun v => by simp [parL])
  | _ + 1, D, hD =>
    ((hD 0).par (Desc.parL_ofFn (D := fun i => D i.succ) (fun i => hD i.succ))).congr
      (fun v => by simp [List.ofFn_succ, parL])

/-- Every output names an existing wire. -/
def WF (C : Circuit) : Prop := ∀ o ∈ C.outputs, o < C.gates.length

theorem WF.sel (ins : List Src) : WF (sel ins) := by
  intro o ho; simpa [Circuit.sel] using ho

theorem WF.seq {C₁ C₂ : Circuit} (h : WF C₂) : WF (seq C₁ C₂) := by
  intro o ho
  simp only [Circuit.seq, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  have := h o' ho'
  simp; omega

/-- One multiplexer bit, as a described family in `(i, n)`. -/
theorem Desc.mux1 {k : ℕ} {n : (Fin k → Word) → ℕ} (hn : UFP k n) :
    Desc (k + 1) (fun w => mux1 (n (fun i => w i.succ)) (w 0).length) := by
  have hi : UFP (k + 2) (fun w => (w 1).length) := UFP.len 1
  have hn' : UFP (k + 2) (fun w => n (fun i => w i.succ.succ)) :=
    UFP.comp hn (fun i => FP.proj i.succ.succ)
  have hinp : ∀ {a : (Fin (k + 2) → Word) → ℕ}, UFP (k + 2) a →
      GateFP (k + 2) (fun w => Gate.inp (a w)) := fun ha =>
    GateFP.ofTriple (UFP.const 0) ha (UFP.const 0) (fun _ => ⟨rfl, rfl, rfl⟩)
  refine ⟨UFP.const 7, ?_, UFP.const 1, UFP.congr (UFP.fixed [6]) (fun w => rfl)⟩
  refine (GateFP.ite_lt (UFP.len 0) (UFP.const 1) (hinp (UFP.const 0))
    (GateFP.ite_lt (UFP.len 0) (UFP.const 2) (hinp (UFP.add (UFP.const 1) hi))
    (GateFP.ite_lt (UFP.len 0) (UFP.const 3) (hinp (UFP.add (UFP.add (UFP.const 1) hn') hi))
      ((GateFP.fixed [.not 0, .and 0 1, .and 3 2, .or 4 5]).reindex
        (UFP.sub (UFP.len 0) (UFP.const 3)))))).congr (fun w => ?_)
  simp only [Circuit.mux1, Fin.cons_zero, length_unary]
  generalize (w 0).length = j
  rcases j with _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · simp only [show ¬ j + 3 < 1 by omega, show ¬ j + 3 < 2 by omega, show ¬ j + 3 < 3 by omega,
      if_false]
    rfl

theorem Desc.mux {k : ℕ} {n i : (Fin k → Word) → ℕ} (hn : UFP k n) (hi : UFP k i) :
    Desc k (fun v => mux (n v) (i v)) :=
  (Desc.parN (Desc.mux1 hn) hi (UFP.const 7) (UFP.const 1) (fun _ _ => by simp [Circuit.mux1])
    (fun _ _ => by simp [Circuit.mux1]) (fun q v o ho => by
      simp [Circuit.mux1] at ho; omega)).congr (fun v => by simp [mux_eq_parN])

end Circuit

end OwfProvability
