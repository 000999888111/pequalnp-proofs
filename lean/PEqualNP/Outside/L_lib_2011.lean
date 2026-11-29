import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2011_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def evalW (x : List Bool) (gs : List Gate) (w : ℕ) : Bool :=
  ((⟨gs, 0⟩ : Circuit).wires x).getD w false

lemma wires_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g], 0⟩ : Circuit).wires x =
      (⟨gs, 0⟩ : Circuit).wires x ++
        [g.op.eval (g.inputs.map fun i => ((⟨gs, 0⟩ : Circuit).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_len (x : List Bool) (gs : List Gate) :
    ((⟨gs, 0⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_snoc, List.length_append, ih]
    simp [Nat.add_assoc]

lemma wires_prefix_list (x : List Bool) (gs1 gs2 : List Gate) :
    (⟨gs1, 0⟩ : Circuit).wires x <+: (⟨gs1 ++ gs2, 0⟩ : Circuit).wires x := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, wires_snoc]
    exact ih.trans (List.prefix_append _ _)

lemma evalW_prefix (x : List Bool) {gs1 gs2 : List Gate} (hp : gs1 <+: gs2)
    {w : ℕ} (hw : w < x.length + gs1.length) :
    evalW x gs2 w = evalW x gs1 w := by
  obtain ⟨extra, rfl⟩ := hp
  obtain ⟨rest, hrest⟩ := wires_prefix_list x gs1 extra
  unfold evalW
  rw [← hrest]
  have hlen : ((⟨gs1, 0⟩ : Circuit).wires x).length = x.length + gs1.length := wires_len x gs1
  have hw' : w < ((⟨gs1, 0⟩ : Circuit).wires x).length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw']

lemma evalW_nil (x : List Bool) (w : ℕ) : evalW x [] w = x.getD w false := by
  simp [evalW, Circuit.wires]

lemma evalW_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    evalW x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map fun i => evalW x gs i) := by
  unfold evalW
  rw [wires_snoc]
  have hlen : ((⟨gs, 0⟩ : Circuit).wires x).length = x.length + gs.length := wires_len x gs
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

lemma evalW_snoc_and (x : List Bool) (gs : List Gate) (w1 w2 : ℕ) :
    evalW x (gs ++ [⟨GateOp.and, [w1, w2]⟩]) (x.length + gs.length) =
      (evalW x gs w1 && evalW x gs w2) := by
  rw [evalW_snoc]; simp [GateOp.eval]

lemma evalW_snoc_or (x : List Bool) (gs : List Gate) (w1 w2 : ℕ) :
    evalW x (gs ++ [⟨GateOp.or, [w1, w2]⟩]) (x.length + gs.length) =
      (evalW x gs w1 || evalW x gs w2) := by
  rw [evalW_snoc]; simp [GateOp.eval]

def ValidMono (I : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j (hj : j < gs.length), ∀ w ∈ gs[j].inputs, w < I + j)

lemma validMono_nil (I : ℕ) : ValidMono I [] :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

lemma validMono_to_readsBack {I : ℕ} {gs : List Gate} (hv : ValidMono I gs) (out : ℕ) :
    ReadsBack I ⟨gs, out⟩ := by
  intro j hj w hw
  have hgate : gateAt ⟨gs, out⟩ j = gs[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate] at hw
  exact hv.2 j hj w hw

lemma validMono_snoc {I : ℕ} {gs : List Gate} (hv : ValidMono I gs)
    {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {w1 w2 : ℕ} (h1 : w1 < I + gs.length) (h2 : w2 < I + gs.length) :
    ValidMono I (gs ++ [⟨op, [w1, w2]⟩]) := by
  constructor
  · intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hv.1 g hg
    · exact ⟨hop, by simp⟩
  · intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt] at hw
      exact hv.2 j hlt w hw
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)] at hw
      simp only [Nat.sub_self, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption

def mkAnd (I : ℕ) (gs : List Gate) (w1 w2 : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.and, [w1, w2]⟩], I + gs.length)

def mkOr (I : ℕ) (gs : List Gate) (w1 w2 : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.or, [w1, w2]⟩], I + gs.length)

def mkAndList (I : ℕ) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: rest =>
    let s := mkAnd I gs acc w
    mkAndList I s.1 s.2 rest

lemma mkAndList_spec (I : ℕ) (gs : List Gate) (hv : ValidMono I gs)
    (acc : ℕ) (hacc : acc < I + gs.length) (ws : List ℕ) (hws : ∀ w ∈ ws, w < I + gs.length) :
    let r := mkAndList I gs acc ws
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length = gs.length + ws.length ∧
    r.2 < I + r.1.length ∧
    ∀ x : List Bool, x.length = I →
      evalW x r.1 r.2 = (evalW x gs acc && ws.all (fun w => evalW x gs w)) := by
  induction ws generalizing gs acc with
  | nil =>
    exact ⟨hv, List.prefix_refl _, by simp [mkAndList], hacc, fun x _ => by simp [mkAndList]⟩
  | cons w rest ih =>
    have hw : w < I + gs.length := hws w List.mem_cons_self
    let gs1 := gs ++ [⟨GateOp.and, [acc, w]⟩]
    let w1 := I + gs.length
    have hv1 : ValidMono I gs1 := validMono_snoc hv (Or.inl rfl) hacc hw
    have hpre1 : gs <+: gs1 := List.prefix_append _ _
    have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
    have hw1 : w1 < I + gs1.length := by omega
    have hrest : ∀ u ∈ rest, u < I + gs1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    obtain ⟨hv2, hpre2, hlen2, hlt2, hev2⟩ := ih gs1 hv1 w1 hw1 hrest
    refine ⟨hv2, hpre1.trans hpre2, ?_, hlt2, fun x hx => ?_⟩
    · change (mkAndList I gs1 w1 rest).1.length = gs.length + (w :: rest).length
      rw [hlen2, hlen1]; simp; omega
    · change evalW x (mkAndList I gs1 w1 rest).1 (mkAndList I gs1 w1 rest).2 = _
      rw [hev2 x hx]
      have hev1 : evalW x gs1 w1 = (evalW x gs acc && evalW x gs w) := by
        dsimp only [gs1, w1]; rw [← hx, evalW_snoc_and]
      have hall : rest.all (fun u => evalW x gs1 u) = rest.all (fun u => evalW x gs u) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        constructor
        · intro h u hu
          have hlt := hws u (List.mem_cons_of_mem _ hu)
          rw [← evalW_prefix x hpre1 (by omega)]
          exact h u hu
        · intro h u hu
          have hlt := hws u (List.mem_cons_of_mem _ hu)
          rw [evalW_prefix x hpre1 (by omega)]
          exact h u hu
      rw [hev1, hall, List.all_cons, Bool.and_assoc]

def foldFin {α : Type*} : (k : ℕ) → List Gate → (Fin k → List Gate → List Gate × α) → List Gate × (Fin k → α)
  | 0, gs, _ => (gs, Fin.elim0)
  | k + 1, gs, step =>
    let r1 := foldFin k gs (fun i => step i.castSucc)
    let r2 := step (Fin.last k) r1.1
    (r2.1, Fin.snoc r1.2 r2.2)

lemma foldFin_spec {α : Type*} (I : ℕ) (k : ℕ) (gs : List Gate) (hv : ValidMono I gs)
    (step : Fin k → List Gate → List Gate × α)
    (bound : Fin k → ℕ)
    (spec : Fin k → List Gate → α → Prop)
    (hmono : ∀ i gs1 gs2 a, gs1 <+: gs2 → spec i gs1 a → spec i gs2 a)
    (hstep : ∀ i gs0, ValidMono I gs0 → gs <+: gs0 →
      let r := step i gs0
      ValidMono I r.1 ∧ gs0 <+: r.1 ∧ r.1.length ≤ gs0.length + bound i ∧ spec i r.1 r.2) :
    let r := foldFin k gs step
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length ≤ gs.length + ∑ i : Fin k, bound i ∧
    ∀ i : Fin k, spec i r.1 (r.2 i) := by
  induction k with
  | zero =>
    exact ⟨hv, List.prefix_refl _, by simp [foldFin], fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hih := ih (fun i => step i.castSucc) (fun i => bound i.castSucc)
      (fun i => spec i.castSucc) (fun i => hmono i.castSucc) (fun i => hstep i.castSucc)
    set r1 := foldFin k gs (fun i => step i.castSucc)
    obtain ⟨hv1, hpre1, hlen1, hsp1⟩ := hih
    obtain ⟨hv2, hpre2, hlen2, hsp2⟩ := hstep (Fin.last k) r1.1 hv1 hpre1
    refine ⟨hv2, hpre1.trans hpre2, ?_, ?_⟩
    · change (step (Fin.last k) r1.1).1.length ≤ gs.length + ∑ i : Fin (k + 1), bound i
      rw [Fin.sum_univ_castSucc]
      omega
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [foldFin, Fin.snoc_last]; exact hsp2
      · intro j
        simp only [foldFin, Fin.snoc_castSucc]
        exact hmono j.castSucc r1.1 _ (r1.2 j) hpre2 (hsp1 j)

lemma flatMap_ofFn_len {α : Type*} (l : List α) (f : α → Fin 3 → Bool) :
    (l.flatMap (fun a => List.ofFn (f a))).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

lemma flatMap_ofFn_getD {α : Type*} (l : List α) (f : α → Fin 3 → Bool)
    (i : ℕ) (hi : i < l.length) (c : Fin 3) :
    (l.flatMap (fun a => List.ofFn (f a))).getD (3 * i + c.val) false = f (l[i]) c := by
  induction l generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have hc : c.val < (List.ofFn (f a)).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc, List.getElem?_ofFn]
      simp
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (List.ofFn (f a)).length = 3 := by simp
      have hge : (List.ofFn (f a)).length ≤ 3 * (i' + 1) + c.val := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen]
      have hsub : 3 * (i' + 1) + c.val - 3 = 3 * i' + c.val := by omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih i' (by simp at hi; omega)

def inp {n : ℕ} (A : Fin n → Fin 3 → Bool) : List Bool :=
  ((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false, true]

lemma inp_len {n : ℕ} (A : Fin n → Fin 3 → Bool) : (inp A).length = 3 * n + 2 := by
  simp [inp, flatMap_ofFn_len]; omega

lemma inp_getD_bit {n : ℕ} (A : Fin n → Fin 3 → Bool) (v : Fin n) (c : Fin 3) :
    (inp A).getD (3 * v.val + c.val) false = A v c := by
  unfold inp
  have hlen : ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3 * n := by
    rw [flatMap_ofFn_len, List.length_finRange]
  have hlt : 3 * v.val + c.val < ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length := by
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  have hv : v.val < (List.finRange n).length := by simp
  rw [flatMap_ofFn_getD (List.finRange n) A v.val hv c]
  simp

lemma inp_getD_false {n : ℕ} (A : Fin n → Fin 3 → Bool) :
    (inp A).getD (3 * n) false = false := by
  unfold inp
  have hlen : ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3 * n := by
    rw [flatMap_ofFn_len, List.length_finRange]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

lemma inp_getD_true {n : ℕ} (A : Fin n → Fin 3 → Bool) :
    (inp A).getD (3 * n + 1) false = true := by
  unfold inp
  have hlen : ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3 * n := by
    rw [flatMap_ofFn_len, List.length_finRange]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  have hsub : 3 * n + 1 - 3 * n = 1 := by omega
  rw [hsub]
  simp

def litIdx {n : ℕ} (v : Fin n) (c : Fin 3) (s : Bool) : Fin (6 * n) :=
  ⟨6 * v.val + 2 * c.val + (if s then 0 else 1), by have := v.isLt; have := c.isLt; cases s <;> dsimp <;> omega⟩

def negLit {n : ℕ} (x : Fin (6 * n)) : Fin (6 * n) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩

def litVar {n : ℕ} (x : Fin (6 * n)) : Fin n :=
  ⟨x.val / 6, by have := x.isLt; omega⟩

def litCol {n : ℕ} (x : Fin (6 * n)) : Fin 3 :=
  ⟨(x.val % 6) / 2, by have := x.isLt; omega⟩

def litPol {n : ℕ} (x : Fin (6 * n)) : Bool :=
  decide (x.val % 2 = 0)

def otherCol (c1 c2 : Fin 3) : Fin 3 :=
  ⟨(3 - (c1.val + c2.val)) % 3, by omega⟩

lemma negLit_invol {n : ℕ} (x : Fin (6 * n)) : negLit (negLit x) = x := by
  ext; dsimp [negLit]; split_ifs <;> omega

lemma litVar_neg {n : ℕ} (x : Fin (6 * n)) : litVar (negLit x) = litVar x := by
  ext; dsimp [litVar, negLit]; split_ifs <;> omega

lemma litCol_neg {n : ℕ} (x : Fin (6 * n)) : litCol (negLit x) = litCol x := by
  ext; dsimp [litCol, negLit]; split_ifs <;> omega

lemma litPol_neg {n : ℕ} (x : Fin (6 * n)) : litPol (negLit x) = !litPol x := by
  dsimp only [litPol, negLit]
  by_cases h : x.val % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

lemma litIdx_var {n : ℕ} (v : Fin n) (c : Fin 3) (s : Bool) : litVar (litIdx v c s) = v := by
  ext; have := c.isLt; cases s <;> (dsimp [litVar, litIdx]; omega)

lemma litIdx_col {n : ℕ} (v : Fin n) (c : Fin 3) (s : Bool) : litCol (litIdx v c s) = c := by
  ext; have := c.isLt; cases s <;> (dsimp [litCol, litIdx]; omega)

lemma litIdx_pol {n : ℕ} (v : Fin n) (c : Fin 3) (s : Bool) : litPol (litIdx v c s) = s := by
  cases s
  · dsimp [litPol, litIdx]; rw [decide_eq_false_iff_not]; omega
  · dsimp [litPol, litIdx]; rw [decide_eq_true_eq]; omega

lemma litIdx_neg {n : ℕ} (v : Fin n) (c : Fin 3) (s : Bool) : negLit (litIdx v c s) = litIdx v c (!s) := by
  ext; cases s <;> (dsimp [negLit, litIdx]; split_ifs <;> omega)

lemma lit_eta {n : ℕ} (x : Fin (6 * n)) : litIdx (litVar x) (litCol x) (litPol x) = x := by
  ext; dsimp [litIdx, litVar, litCol, litPol]
  by_cases h : x.val % 2 = 0 <;> simp [h] <;> omega

lemma otherCol_comm (c1 c2 : Fin 3) : otherCol c1 c2 = otherCol c2 c1 := by
  ext; dsimp [otherCol]; rw [Nat.add_comm]

lemma otherCol_tri {c0 c1 c2 : Fin 3} (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    otherCol c1 c2 = c0 := by
  ext
  have a : c0.val ≠ c1.val := fun h => h01 (Fin.ext h)
  have b : c0.val ≠ c2.val := fun h => h02 (Fin.ext h)
  have c : c1.val ≠ c2.val := fun h => h12 (Fin.ext h)
  dsimp [otherCol]; omega

abbrev hasEdge {n : ℕ} (edge : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  edge u v ∨ edge v u

lemma hasEdge_symm {n : ℕ} (edge : Fin n → Fin n → Prop) {u v : Fin n} :
    hasEdge edge u v ↔ hasEdge edge v u := by
  unfold hasEdge; exact or_comm

def noEdgeWire {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (x y : Fin (6 * n)) : ℕ :=
  let v1 := litVar x
  let c1 := litCol x
  let s1 := litPol x
  let v2 := litVar y
  let c2 := litCol y
  let s2 := litPol y
  if x = y then 3 * n
  else if s1 = true ∧ s2 = false then
    if c1 = c2 ∧ hasEdge edge v1 v2 then 3 * n
    else if v1 = v2 ∧ c1 ≠ c2 then 3 * n
    else if v1 = v2 ∧ c1 = c2 then 3 * v1.val + c1.val
    else 3 * n + 1
  else if s1 = false ∧ s2 = true ∧ v1 = v2 ∧ c1 ≠ c2 then
    3 * v1.val + (otherCol c1 c2).val
  else 3 * n + 1

lemma noEdgeWire_lt {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (x y : Fin (6 * n)) : noEdgeWire edge x y < 3 * n + 2 := by
  have h1 := (litVar x).isLt
  have h2 := (litCol x).isLt
  have h3 := (otherCol (litCol x) (litCol y)).isLt
  unfold noEdgeWire; dsimp only; split_ifs <;> omega

lemma noEdgeWire_skew {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (x y : Fin (6 * n)) : noEdgeWire edge (negLit y) (negLit x) = noEdgeWire edge x y := by
  unfold noEdgeWire; dsimp only
  simp only [litVar_neg, litCol_neg, litPol_neg]
  have hxy : (negLit y = negLit x) ↔ (x = y) := by
    constructor
    · intro h; have := congrArg negLit h; simp only [negLit_invol] at this; exact this.symm
    · intro h; subst h; rfl
  have hedge : hasEdge edge (litVar y) (litVar x) ↔ hasEdge edge (litVar x) (litVar y) :=
    hasEdge_symm edge
  by_cases h1 : x = y
  · rw [if_pos (hxy.2 h1), if_pos h1]
  · rw [if_neg (fun h => h1 (hxy.1 h)), if_neg h1]
    cases hs1 : litPol x <;> cases hs2 : litPol y
    · simp
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and, and_true, ↓reduceIte]
      by_cases hv : litVar x = litVar y
      · by_cases hc : litCol x = litCol y
        · simp [hv, hc]
        · rw [if_pos (⟨hv.symm, Ne.symm hc⟩ : litVar y = litVar x ∧ litCol y ≠ litCol x),
            if_pos (⟨hv, hc⟩ : litVar x = litVar y ∧ litCol x ≠ litCol y), hv, otherCol_comm]
      · simp [hv, Ne.symm hv]
    · simp only [Bool.not_true, Bool.not_false, true_and, and_true, ↓reduceIte]
      by_cases hhe : litCol x = litCol y ∧ hasEdge edge (litVar x) (litVar y)
      · rw [if_pos ⟨hhe.1.symm, hedge.2 hhe.2⟩, if_pos hhe]
      · have hhe' : ¬(litCol y = litCol x ∧ hasEdge edge (litVar y) (litVar x)) := by
          rintro ⟨a, b⟩; exact hhe ⟨a.symm, hedge.1 b⟩
        rw [if_neg hhe', if_neg hhe]
        by_cases hv : litVar x = litVar y
        · by_cases hc : litCol x = litCol y
          · simp [hv, hc]
          · simp [hv, hc, Ne.symm hc]
        · simp [hv, Ne.symm hv]
    · simp

def impEdge {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (x y : Fin (6 * n)) : Prop :=
  x ≠ y ∧ (inp A).getD (noEdgeWire edge x y) false = false

lemma impEdge_skew {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (x y : Fin (6 * n)) :
    impEdge edge A (negLit y) (negLit x) ↔ impEdge edge A x y := by
  unfold impEdge
  rw [noEdgeWire_skew]
  constructor
  · rintro ⟨hne, h⟩; exact ⟨fun he => hne (by rw [he]), h⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (by have := congrArg negLit he; simp only [negLit_invol] at this; exact this.symm), h⟩

def Reach {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) : Fin (6 * n) → Fin (6 * n) → Prop :=
  Relation.ReflTransGen (impEdge edge A)

lemma Reach_skew {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) {x y : Fin (6 * n)}
    (h : Reach edge A x y) : Reach edge A (negLit y) (negLit x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ((impEdge_skew edge A _ _).2 hstep) ih

def evalLit {n : ℕ} (τ : Fin n → Fin 3 → Bool) (x : Fin (6 * n)) : Bool :=
  if litPol x then τ (litVar x) (litCol x) else !(τ (litVar x) (litCol x))

lemma evalLit_neg {n : ℕ} (τ : Fin n → Fin 3 → Bool) (x : Fin (6 * n)) :
    evalLit τ (negLit x) = !(evalLit τ x) := by
  unfold evalLit; rw [litVar_neg, litCol_neg, litPol_neg]; cases litPol x <;> simp

lemma evalLit_idx {n : ℕ} (τ : Fin n → Fin 3 → Bool) (v : Fin n) (c : Fin 3) (s : Bool) :
    evalLit τ (litIdx v c s) = if s then τ v c else !(τ v c) := by
  unfold evalLit; rw [litIdx_var, litIdx_col, litIdx_pol]

lemma twoSat_extend {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (S : Finset (Fin (6 * n)))
    (hBase : ∀ x : Fin (6 * n), ¬(Reach edge A x (negLit x) ∧ Reach edge A (negLit x) x))
    (hPins : ∀ x ∈ S, ∀ y ∈ S, ¬Reach edge A x (negLit y)) :
    ∃ τ : Fin n → Fin 3 → Bool,
      (∀ x y : Fin (6 * n), impEdge edge A x y → evalLit τ x = true → evalLit τ y = true) ∧
      (∀ x ∈ S, evalLit τ x = true) := by
  classical
  let R := Reach edge A
  let U0 : Finset (Fin (6 * n)) := Finset.univ.filter (fun x => R (negLit x) x)
  let U1 : Finset (Fin (6 * n)) :=
    Finset.univ.filter (fun x => R (negLit x) x ∨ ∃ s ∈ S, R s x)
  have hU1_sub : U0 ⊆ U1 := by
    intro x hx
    simp only [U0, U1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Or.inl hx
  have hS_sub : S ⊆ U1 := by
    intro s hs
    simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨s, hs, Relation.ReflTransGen.refl⟩
  have hU1_closed : ∀ x ∈ U1, ∀ y, R x y → y ∈ U1 := by
    intro x hx y hxy
    simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with h0 | ⟨s, hs, hsx⟩
    · exact Or.inl ((Reach_skew edge A hxy).trans (h0.trans hxy))
    · exact Or.inr ⟨s, hs, hsx.trans hxy⟩
  have hU1_cons : ∀ x ∈ U1, negLit x ∉ U1 := by
    intro x hx hnx
    simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, negLit_invol] at hx hnx
    rcases hx with hx0 | ⟨s1, hs1, h1⟩
    · rcases hnx with hnx0 | ⟨s2, hs2, h2⟩
      · exact hBase x ⟨hnx0, hx0⟩
      · have h2' : R x (negLit s2) := by
          have := Reach_skew edge A h2; rwa [negLit_invol] at this
        exact hPins s2 hs2 s2 hs2 ((h2.trans hx0).trans h2')
    · rcases hnx with hnx0 | ⟨s2, hs2, h2⟩
      · have h1' : R (negLit x) (negLit s1) := Reach_skew edge A h1
        exact hPins s1 hs1 s1 hs1 ((h1.trans hnx0).trans h1')
      · have h2' : R x (negLit s2) := by
          have := Reach_skew edge A h2; rwa [negLit_invol] at this
        exact hPins s1 hs1 s2 hs2 (h1.trans h2')
  have hext : ∀ k : ℕ, ∀ U : Finset (Fin (6 * n)),
      Fintype.card (Fin (6 * n)) - U.card ≤ k →
      U0 ⊆ U →
      (∀ x ∈ U, negLit x ∉ U) →
      (∀ x ∈ U, ∀ y, R x y → y ∈ U) →
      ∃ V : Finset (Fin (6 * n)), U ⊆ V ∧
        (∀ x ∈ V, negLit x ∉ V) ∧
        (∀ x ∈ V, ∀ y, R x y → y ∈ V) ∧
        (∀ x : Fin (6 * n), x ∈ V ∨ negLit x ∈ V) := by
    intro k
    induction k with
    | zero =>
      intro U hcard _ hcons hclosed
      have hfull : U.card = Fintype.card (Fin (6 * n)) := by
        have hle : U.card ≤ Fintype.card (Fin (6 * n)) := Finset.card_le_univ U; omega
      have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hfull
      exact ⟨U, Finset.Subset.refl _, hcons, hclosed, fun x => Or.inl (by rw [hU_univ]; exact Finset.mem_univ x)⟩
    | succ k ih =>
      intro U hcard hU0 hcons hclosed
      by_cases htot : ∀ x : Fin (6 * n), x ∈ U ∨ negLit x ∈ U
      · exact ⟨U, Finset.Subset.refl _, hcons, hclosed, htot⟩
      · have hex : ∃ p : Fin (6 * n), p ∉ U ∧ negLit p ∉ U := by
          by_contra h; apply htot; intro x
          by_cases hx : x ∈ U
          · exact Or.inl hx
          · right; by_contra hnx; exact h ⟨x, hx, hnx⟩
        obtain ⟨p, hpNot, hnpNot⟩ := hex
        let U' : Finset (Fin (6 * n)) := U ∪ Finset.univ.filter (fun q => R p q)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hp_in : p ∈ U' := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ p, Relation.ReflTransGen.refl⟩)
        have hcard_lt : U.card < U'.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU_sub, fun h => hpNot (h ▸ hp_in)⟩)
        have hcard' : Fintype.card (Fin (6 * n)) - U'.card ≤ k := by omega
        have hcons' : ∀ r ∈ U', negLit r ∉ U' := by
          intro r hr hnr
          simp only [U', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr hnr
          rcases hr with hrU | hpr
          · rcases hnr with hnrU | hpnr
            · exact hcons r hrU hnrU
            · have hrnp : R r (negLit p) := by
                have := Reach_skew edge A hpnr; rwa [negLit_invol] at this
              exact hnpNot (hclosed r hrU (negLit p) hrnp)
          · rcases hnr with hnrU | hpnr
            · exact hnpNot (hclosed (negLit r) hnrU (negLit p) (Reach_skew edge A hpr))
            · have hrnp : R r (negLit p) := by
                have := Reach_skew edge A hpnr; rwa [negLit_invol] at this
              have hnpU0 : negLit p ∈ U0 := by
                simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, negLit_invol]
                exact hpr.trans hrnp
              exact hnpNot (hU0 hnpU0)
        have hclosed' : ∀ x ∈ U', ∀ y, R x y → y ∈ U' := by
          intro x hx y hxy
          simp only [U', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with hxU | hpx
          · exact Or.inl (hclosed x hxU y hxy)
          · exact Or.inr (hpx.trans hxy)
        obtain ⟨V, hUV, hVcons, hVclosed, hVtot⟩ := ih U' hcard' (hU0.trans hU_sub) hcons' hclosed'
        exact ⟨V, hU_sub.trans hUV, hVcons, hVclosed, hVtot⟩
  obtain ⟨V, hU1V, hVcons, hVclosed, hVtot⟩ :=
    hext (Fintype.card (Fin (6 * n))) U1 (Nat.sub_le _ _) hU1_sub hU1_cons hU1_closed
  let τ : Fin n → Fin 3 → Bool := fun v c => decide (litIdx v c true ∈ V)
  have heval_iff : ∀ x : Fin (6 * n), evalLit τ x = true ↔ x ∈ V := by
    intro x
    have hx_eq := lit_eta x
    have hneg_eq : litIdx (litVar x) (litCol x) false = negLit (litIdx (litVar x) (litCol x) true) := by
      rw [litIdx_neg]; rfl
    unfold evalLit
    cases hp : litPol x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', τ, decide_eq_false_iff_not]
      have hx' : x = negLit (litIdx (litVar x) (litCol x) true) := by
        rw [← hneg_eq, ← hp, hx_eq]
      constructor
      · intro hnot
        rcases hVtot (litIdx (litVar x) (litCol x) true) with h | h
        · exact (hnot h).elim
        · rwa [hx']
      · intro hxV hpos; rw [hx'] at hxV; exact hVcons _ hpos hxV
    · simp only [↓reduceIte, τ, decide_eq_true_eq]
      have hx' : x = litIdx (litVar x) (litCol x) true := by rw [← hp, hx_eq]
      rw [← hx']
  refine ⟨τ, ?_, ?_⟩
  · intro x y hxy hx
    rw [heval_iff] at hx ⊢
    exact hVclosed x hx y (Relation.ReflTransGen.single hxy)
  · intro s hs; rw [heval_iff]; exact hU1V (hS_sub hs)

lemma impEdge_of_edge {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) {u v : Fin n} (huv : edge u v) (c : Fin 3) :
    impEdge edge A (litIdx u c true) (litIdx v c false) := by
  have hne : litIdx u c true ≠ litIdx v c false := by
    intro h; have := congrArg litPol h; simp [litIdx_pol] at this
  refine ⟨hne, ?_⟩
  unfold noEdgeWire; dsimp only
  rw [if_neg hne]
  simp only [litIdx_var, litIdx_col, litIdx_pol, true_and, and_true, ↓reduceIte]
  rw [if_pos (Or.inl huv : hasEdge edge u v)]
  exact inp_getD_false A

lemma impEdge_atMostOne {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (v : Fin n) {c1 c2 : Fin 3} (hc : c1 ≠ c2) :
    impEdge edge A (litIdx v c1 true) (litIdx v c2 false) := by
  have hne : litIdx v c1 true ≠ litIdx v c2 false := by
    intro h; have := congrArg litPol h; simp [litIdx_pol] at this
  refine ⟨hne, ?_⟩
  unfold noEdgeWire; dsimp only
  rw [if_neg hne]
  simp only [litIdx_var, litIdx_col, litIdx_pol, true_and, and_true, ↓reduceIte, hc, not_false_eq_true]
  split_ifs
  · exact inp_getD_false A
  · exact inp_getD_false A

lemma impEdge_negUnit {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (v : Fin n) (c : Fin 3) (hA : A v c = false) :
    impEdge edge A (litIdx v c true) (litIdx v c false) := by
  have hne : litIdx v c true ≠ litIdx v c false := by
    intro h; have := congrArg litPol h; simp [litIdx_pol] at this
  refine ⟨hne, ?_⟩
  unfold noEdgeWire; dsimp only
  rw [if_neg hne]
  simp only [litIdx_var, litIdx_col, litIdx_pol, true_and, and_true, ↓reduceIte, ne_eq, not_true_eq_false]
  split_ifs
  · exact inp_getD_false A
  · rw [inp_getD_bit, hA]

lemma impEdge_binary {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (v : Fin n) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (hA : A v c0 = false) :
    impEdge edge A (litIdx v c1 false) (litIdx v c2 true) := by
  have hne : litIdx v c1 false ≠ litIdx v c2 true := by
    intro h; have := congrArg litPol h; simp [litIdx_pol] at this
  refine ⟨hne, ?_⟩
  unfold noEdgeWire; dsimp only
  rw [if_neg hne]
  simp only [litIdx_var, litIdx_col, litIdx_pol, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, ↓reduceIte]
  rw [if_pos h12, otherCol_tri h01 h02 h12, inp_getD_bit, hA]

lemma coloring_satisfies_impEdge {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3)
    (hA : ∀ v, A v (f v) = true) (hE : ∀ u v, edge u v → f u ≠ f v) :
    let τ : Fin n → Fin 3 → Bool := fun v c => decide (f v = c)
    ∀ x y : Fin (6 * n), impEdge edge A x y → evalLit τ x = true → evalLit τ y = true := by
  intro τ x y ⟨hne, hfalse⟩ hx
  unfold noEdgeWire at hfalse
  rw [if_neg hne] at hfalse
  by_cases h1 : litPol x = true ∧ litPol y = false
  · rw [if_pos h1] at hfalse
    have hfx : f (litVar x) = litCol x := by
      unfold evalLit at hx; rw [h1.1] at hx; simpa [τ] using hx
    have hgoal : f (litVar y) ≠ litCol y := by
      by_cases ha : litCol x = litCol y ∧ hasEdge edge (litVar x) (litVar y)
      · intro hfy
        rcases ha.2 with he | he
        · exact hE _ _ he (by rw [hfx, hfy, ha.1])
        · exact hE _ _ he (by rw [hfx, hfy, ha.1])
      · rw [if_neg ha] at hfalse
        by_cases hb : litVar x = litVar y ∧ litCol x ≠ litCol y
        · intro hfy; rw [← hb.1, hfx] at hfy; exact hb.2 hfy
        · rw [if_neg hb] at hfalse
          by_cases hc : litVar x = litVar y ∧ litCol x = litCol y
          · rw [if_pos hc, inp_getD_bit] at hfalse
            have htrue := hA (litVar x); rw [hfx] at htrue; rw [htrue] at hfalse; cases hfalse
          · rw [if_neg hc, inp_getD_true] at hfalse; cases hfalse
    unfold evalLit; rw [h1.2]; simpa [τ] using hgoal
  · rw [if_neg h1] at hfalse
    by_cases h2 : litPol x = false ∧ litPol y = true ∧ litVar x = litVar y ∧ litCol x ≠ litCol y
    · rw [if_pos h2, inp_getD_bit] at hfalse
      have hfx : f (litVar x) ≠ litCol x := by
        unfold evalLit at hx; rw [h2.1] at hx; simpa [τ] using hx
      have hne_oth : f (litVar x) ≠ otherCol (litCol x) (litCol y) := by
        intro heq; have ht := hA (litVar x); rw [heq, hfalse] at ht; cases ht
      have hfy : f (litVar y) = litCol y := by
        rw [← h2.2.2.1]
        have h1v : (f (litVar x)).val ≠ (litCol x).val := fun h => hfx (Fin.ext h)
        have h2v : (f (litVar x)).val ≠ (otherCol (litCol x) (litCol y)).val := fun h => hne_oth (Fin.ext h)
        have h3v : (litCol x).val ≠ (litCol y).val := fun h => h2.2.2.2 (Fin.ext h)
        ext; dsimp [otherCol] at h2v; omega
      unfold evalLit; rw [h2.2.1]; simpa [τ] using hfy
    · rw [if_neg h2, inp_getD_true] at hfalse; cases hfalse

lemma reach_preserves_evalLit {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (τ : Fin n → Fin 3 → Bool)
    (hsat : ∀ x y : Fin (6 * n), impEdge edge A x y → evalLit τ x = true → evalLit τ y = true)
    {x y : Fin (6 * n)} (hr : Reach edge A x y) :
    evalLit τ x = true → evalLit τ y = true := by
  induction hr with
  | refl => exact id
  | tail _ hstep ih => intro hx; exact hsat _ _ hstep (ih hx)

lemma coloring_from_tau {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (A : Fin n → Fin 3 → Bool) (Fset : Finset (Fin n))
    (hcov : ∀ v, (∀ c, A v c = true) → v ∈ Fset)
    (ext pins : List (Fin n × Fin 3))
    (hext : ext.map Prod.fst = Fset.toList)
    (τ : Fin n → Fin 3 → Bool)
    (hsat : ∀ x y : Fin (6 * n), impEdge edge A x y → evalLit τ x = true → evalLit τ y = true)
    (hS : ∀ p ∈ ext ++ pins, evalLit τ (litIdx p.1 p.2 true) = true) :
    ∃ f : Fin n → Fin 3,
      ((∀ v, A v (f v) = true) ∧ ∀ u v, edge u v → f u ≠ f v) ∧
      ∀ p ∈ pins, f p.1 = p.2 := by
  have hex_col : ∀ v : Fin n, ∃ c : Fin 3, τ v c = true := by
    intro v
    by_cases hv : v ∈ Fset
    · have hv_list : v ∈ ext.map Prod.fst := by rw [hext]; exact Finset.mem_toList.2 hv
      rw [List.mem_map] at hv_list
      obtain ⟨⟨v', c⟩, hmem, hvf⟩ := hv_list
      dsimp only at hvf; subst hvf
      refine ⟨c, ?_⟩
      have h := hS (v', c) (List.mem_append_left _ hmem)
      simpa [evalLit_idx] using h
    · have hnotall : ¬(∀ c, A v c = true) := fun hall => hv (hcov v hall)
      have hfalse : ∃ c0 : Fin 3, A v c0 = false := by
        by_contra h; apply hnotall; intro c
        cases hAc : A v c
        · exfalso; exact h ⟨c, hAc⟩
        · rfl
      obtain ⟨c0, hAc0⟩ := hfalse
      let c1 : Fin 3 := ⟨(c0.val + 1) % 3, by omega⟩
      let c2 : Fin 3 := ⟨(c0.val + 2) % 3, by omega⟩
      have h01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp [c1] at this; omega
      have h02 : c0 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp [c2] at this; omega
      have h12 : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
      cases h1 : τ v c1
      · have hbin := impEdge_binary edge A v h01 h02 h12 hAc0
        have h2 := hsat _ _ hbin (by simp [evalLit_idx, h1])
        exact ⟨c2, by simpa [evalLit_idx] using h2⟩
      · exact ⟨c1, h1⟩
  let f : Fin n → Fin 3 := fun v => Classical.choose (hex_col v)
  have hf_true : ∀ v, τ v (f v) = true := fun v => Classical.choose_spec (hex_col v)
  have hf_uniq : ∀ v c, τ v c = true → f v = c := by
    intro v c hc
    by_contra hne
    have hamo := impEdge_atMostOne edge A v hne
    have hres := hsat _ _ hamo (by simp [evalLit_idx, hf_true v])
    simp [evalLit_idx, hc] at hres
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro v
    cases hAv : A v (f v)
    · exfalso
      have hnu := impEdge_negUnit edge A v (f v) hAv
      have hres := hsat _ _ hnu (by simp [evalLit_idx, hf_true v])
      simp [evalLit_idx, hf_true v] at hres
    · rfl
  · intro u v huv heq
    have hedge := impEdge_of_edge edge A huv (f u)
    have hres := hsat _ _ hedge (by simp [evalLit_idx, hf_true u])
    rw [heq] at hres
    simp [evalLit_idx, hf_true v] at hres
  · intro p hp
    have h := hS p (List.mem_append_right _ hp)
    exact hf_uniq p.1 p.2 (by simpa [evalLit_idx] using h)

def ReachK {N : ℕ} (R : Fin N → Fin N → Prop) : ℕ → Fin N → Fin N → Prop
  | 0, u, v => u = v ∨ R u v
  | k + 1, u, v => ReachK R k u v ∨ (∃ hk : k < N, ReachK R k u ⟨k, hk⟩ ∧ ReachK R k ⟨k, hk⟩ v)

lemma ReachK_mono {N : ℕ} (R : Fin N → Fin N → Prop) {k1 k2 : ℕ} (hle : k1 ≤ k2)
    {u v : Fin N} (h : ReachK R k1 u v) : ReachK R k2 u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma ReachK_sound {N : ℕ} (R : Fin N → Fin N → Prop) (k : ℕ) {u v : Fin N}
    (h : ReachK R k u v) : Relation.ReflTransGen R u v := by
  induction k generalizing u v with
  | zero =>
    rcases h with rfl | hr
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hr
  | succ k ih =>
    rcases h with h1 | ⟨_, h1, h2⟩
    · exact ih h1
    · exact (ih h1).trans (ih h2)

lemma ReachK_trans_lt {N : ℕ} (R : Fin N → Fin N → Prop) (k : ℕ) :
    ∀ {a b c : Fin N}, b.val < k → ReachK R k a b → ReachK R k b c → ReachK R k a c := by
  induction k with
  | zero => intro a b c hb; omega
  | succ k ih =>
    intro a b c hb hab hbc
    by_cases hbk : b.val = k
    · have hkN : k < N := hbk ▸ b.isLt
      have hbeq : b = ⟨k, hkN⟩ := Fin.ext hbk
      subst hbeq
      have hab' : ReachK R k a ⟨k, hkN⟩ := by rcases hab with h | ⟨_, h, _⟩ <;> exact h
      have hbc' : ReachK R k ⟨k, hkN⟩ c := by rcases hbc with h | ⟨_, _, h⟩ <;> exact h
      exact Or.inr ⟨hkN, hab', hbc'⟩
    · have hblt : b.val < k := by omega
      rcases hab with hab1 | ⟨hk, hak, hkb⟩
      · rcases hbc with hbc1 | ⟨hk, hbk', hkc⟩
        · exact Or.inl (ih hblt hab1 hbc1)
        · exact Or.inr ⟨hk, ih hblt hab1 hbk', hkc⟩
      · rcases hbc with hbc1 | ⟨hk', hbk', hkc⟩
        · exact Or.inr ⟨hk, hak, ih hblt hkb hbc1⟩
        · exact Or.inr ⟨hk, hak, hkc⟩

lemma ReachK_complete {N : ℕ} (R : Fin N → Fin N → Prop) {u v : Fin N}
    (h : Relation.ReflTransGen R u v) : ReachK R N u v := by
  induction h with
  | refl => exact ReachK_mono R (Nat.zero_le N) (Or.inl rfl)
  | @tail mid _ _ hstep ih =>
    exact ReachK_trans_lt R N mid.isLt ih (ReachK_mono R (Nat.zero_le N) (Or.inr hstep))

lemma ReachK_iff {N : ℕ} (R : Fin N → Fin N → Prop) (u v : Fin N) :
    ReachK R N u v ↔ Relation.ReflTransGen R u v :=
  ⟨ReachK_sound R N, ReachK_complete R⟩

def mkFwStep (I N : ℕ) (gs : List Gate) (tbl : Fin N → Fin N → ℕ) (k : Fin N) :
    List Gate × (Fin N → Fin N → ℕ) :=
  foldFin N gs (fun u gs0 =>
    foldFin N gs0 (fun v gs1 =>
      let s1 := mkOr I gs1 (tbl u k) (tbl k v)
      mkAnd I s1.1 (tbl u v) s1.2))

lemma mkFwStep_spec (I N : ℕ) (gs : List Gate) (hv : ValidMono I gs)
    (tbl : Fin N → Fin N → ℕ) (htbl : ∀ u v, tbl u v < I + gs.length) (k : Fin N) :
    let r := mkFwStep I N gs tbl k
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length ≤ gs.length + 2 * N * N ∧
    (∀ u v, r.2 u v < I + r.1.length) ∧
    (∀ x : List Bool, x.length = I → ∀ u v,
      evalW x r.1 (r.2 u v) =
        (evalW x gs (tbl u v) && (evalW x gs (tbl u k) || evalW x gs (tbl k v)))) := by
  let rowSpec : Fin N → List Gate → (Fin N → ℕ) → Prop := fun u gs' row =>
    ∀ v, row v < I + gs'.length ∧
      ∀ x : List Bool, x.length = I →
        evalW x gs' (row v) =
          (evalW x gs (tbl u v) && (evalW x gs (tbl u k) || evalW x gs (tbl k v)))
  have houter := foldFin_spec I N gs hv
    (fun u gs0 => foldFin N gs0 (fun v gs1 =>
      let s1 := mkOr I gs1 (tbl u k) (tbl k v)
      mkAnd I s1.1 (tbl u v) s1.2))
    (fun _ => 2 * N)
    rowSpec
    (fun u gs1 gs2 row hpre hsp v =>
      ⟨by have := (hsp v).1; have := hpre.length_le; omega,
       fun x hx => by
         rw [evalW_prefix x hpre (by have := (hsp v).1; omega)]
         exact (hsp v).2 x hx⟩)
    (fun u gs0 hv0 hpre0 => by
      let cellSpec : Fin N → List Gate → ℕ → Prop := fun v gs' w =>
        w < I + gs'.length ∧
        ∀ x : List Bool, x.length = I →
          evalW x gs' w =
            (evalW x gs (tbl u v) && (evalW x gs (tbl u k) || evalW x gs (tbl k v)))
      have hinner := foldFin_spec I N gs0 hv0
        (fun v gs1 =>
          let s1 := mkOr I gs1 (tbl u k) (tbl k v)
          mkAnd I s1.1 (tbl u v) s1.2)
        (fun _ => 2)
        cellSpec
        (fun v gs1 gs2 w hpre hsp =>
          ⟨by have := hsp.1; have := hpre.length_le; omega,
           fun x hx => by
             rw [evalW_prefix x hpre (by have := hsp.1; omega)]
             exact hsp.2 x hx⟩)
        (fun v gs1 hv1 hpre1 => by
          have hpre_all : gs <+: gs1 := hpre0.trans hpre1
          have hlen_all : gs.length ≤ gs1.length := hpre_all.length_le
          have huk : tbl u k < I + gs1.length := by have := htbl u k; omega
          have hkv : tbl k v < I + gs1.length := by have := htbl k v; omega
          have huv0 : tbl u v < I + gs1.length := by have := htbl u v; omega
          let gs2 := gs1 ++ [⟨GateOp.or, [tbl u k, tbl k v]⟩]
          have hv2 : ValidMono I gs2 := validMono_snoc hv1 (Or.inr rfl) huk hkv
          have hpre12 : gs1 <+: gs2 := List.prefix_append _ _
          have hlen2 : gs2.length = gs1.length + 1 := by simp [gs2]
          have huv2 : tbl u v < I + gs2.length := by omega
          have hor2 : I + gs1.length < I + gs2.length := by omega
          let gs3 := gs2 ++ [⟨GateOp.and, [tbl u v, I + gs1.length]⟩]
          have hv3 : ValidMono I gs3 := validMono_snoc hv2 (Or.inl rfl) huv2 hor2
          have hpre23 : gs2 <+: gs3 := List.prefix_append _ _
          have hlen3 : gs3.length = gs1.length + 2 := by simp [gs3, gs2]
          refine ⟨hv3, hpre12.trans hpre23, by simp [mkOr, mkAnd, gs3, gs2], ?_, ?_⟩
          · simp [mkOr, mkAnd, gs3, gs2]
          · intro x hx
            change evalW x gs3 (I + gs2.length) = _
            rw [← hx, evalW_snoc_and, evalW_prefix x (hpre_all.trans hpre12) (by have := htbl u v; omega)]
            have h1 : evalW x gs2 (I + gs1.length) = (evalW x gs1 (tbl u k) || evalW x gs1 (tbl k v)) := by
              rw [← hx]; dsimp only [gs2]; exact evalW_snoc_or x gs1 (tbl u k) (tbl k v)
            rw [h1, evalW_prefix x hpre_all (by have := htbl u k; omega),
              evalW_prefix x hpre_all (by have := htbl k v; omega)])
      obtain ⟨hva, hprea, hlena, hspa⟩ := hinner
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlena
      have hm2 : N * 2 = 2 * N := by ring
      exact ⟨hva, hprea, by dsimp only at hlena ⊢; omega, hspa⟩)
  obtain ⟨hv', hpre', hlen', hsp'⟩ := houter
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlen'
  have hmul : N * (2 * N) = 2 * N * N := by ring
  exact ⟨hv', hpre', by dsimp only [mkFwStep] at hlen' ⊢; omega, fun u v => (hsp' u v).1, fun x hx u v => (hsp' u v).2 x hx⟩

def mkFwLoop (I N : ℕ) (gs : List Gate) (tbl0 : Fin N → Fin N → ℕ) :
    (k : ℕ) → k ≤ N → List Gate × (Fin N → Fin N → ℕ)
  | 0, _ => (gs, tbl0)
  | k + 1, hk =>
    let r1 := mkFwLoop I N gs tbl0 k (by omega)
    mkFwStep I N r1.1 r1.2 ⟨k, by omega⟩

lemma mkFwLoop_spec (I N : ℕ) (gs : List Gate) (hv : ValidMono I gs)
    (tbl0 : Fin N → Fin N → ℕ) (htbl0 : ∀ u v, tbl0 u v < I + gs.length)
    (k : ℕ) (hk : k ≤ N) :
    let r := mkFwLoop I N gs tbl0 k hk
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length ≤ gs.length + k * (2 * N * N) ∧
    (∀ u v, r.2 u v < I + r.1.length) ∧
    (∀ x : List Bool, x.length = I → ∀ R : Fin N → Fin N → Prop,
      (∀ u v, evalW x gs (tbl0 u v) = true ↔ ¬(u = v ∨ R u v)) →
      ∀ u v, evalW x r.1 (r.2 u v) = true ↔ ¬ReachK R k u v) := by
  induction k with
  | zero =>
    exact ⟨hv, List.prefix_refl _, by simp [mkFwLoop], htbl0, fun x _ R hR u v => hR u v⟩
  | succ k ih =>
    set r1 := mkFwLoop I N gs tbl0 k (by omega)
    obtain ⟨hv1, hpre1, hlen1, hlt1, hsp1⟩ := ih (by omega)
    obtain ⟨hv2, hpre2, hlen2, hlt2, hsp2⟩ := mkFwStep_spec I N r1.1 hv1 r1.2 hlt1 ⟨k, by omega⟩
    have hmul : (k + 1) * (2 * N * N) = k * (2 * N * N) + 2 * N * N := by ring
    refine ⟨hv2, hpre1.trans hpre2, ?_, hlt2, ?_⟩
    · change (mkFwStep I N r1.1 r1.2 ⟨k, by omega⟩).1.length ≤ _
      dsimp only [r1] at hlen1 hlen2 ⊢
      omega
    · intro x hx R hR u v
      change evalW x (mkFwStep I N r1.1 r1.2 ⟨k, by omega⟩).1 ((mkFwStep I N r1.1 r1.2 ⟨k, by omega⟩).2 u v) = true ↔ _
      rw [hsp2 x hx u v]
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      rw [hsp1 x hx R hR u v, hsp1 x hx R hR u ⟨k, by omega⟩, hsp1 x hx R hR ⟨k, by omega⟩ v]
      change _ ↔ ¬(ReachK R k u v ∨ ∃ hk : k < N, ReachK R k u ⟨k, hk⟩ ∧ ReachK R k ⟨k, hk⟩ v)
      constructor
      · rintro ⟨h1, h2⟩ (ha | ⟨_, hb, hc⟩)
        · exact h1 ha
        · rcases h2 with h2 | h2
          · exact h2 hb
          · exact h2 hc
      · intro hnot
        refine ⟨fun h => hnot (Or.inl h), ?_⟩
        by_cases h1 : ReachK R k u ⟨k, by omega⟩
        · exact Or.inr (fun h2 => hnot (Or.inr ⟨by omega, h1, h2⟩))
        · exact Or.inl h1

def mkBaseOk (I N : ℕ) (wTrue : ℕ) (gs : List Gate)
    (tbl : Fin N → Fin N → ℕ) (neg : Fin N → Fin N) : List Gate × ℕ :=
  let ors := foldFin N gs (fun u gs0 => mkOr I gs0 (tbl u (neg u)) (tbl (neg u) u))
  mkAndList I ors.1 wTrue ((List.finRange N).map ors.2)

lemma mkBaseOk_spec (I N : ℕ) (wTrue : ℕ) (hwT : wTrue < I)
    (gs : List Gate) (hv : ValidMono I gs)
    (tbl : Fin N → Fin N → ℕ) (htbl : ∀ u v, tbl u v < I + gs.length) (neg : Fin N → Fin N) :
    let r := mkBaseOk I N wTrue gs tbl neg
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length ≤ gs.length + 2 * N ∧
    r.2 < I + r.1.length ∧
    (∀ x : List Bool, x.length = I → evalW x gs wTrue = true →
      (evalW x r.1 r.2 = true ↔
        ∀ u : Fin N, evalW x gs (tbl u (neg u)) = true ∨ evalW x gs (tbl (neg u) u) = true)) := by
  let orSpec : Fin N → List Gate → ℕ → Prop := fun u gs' w =>
    w < I + gs'.length ∧
    ∀ x : List Bool, x.length = I →
      evalW x gs' w = (evalW x gs (tbl u (neg u)) || evalW x gs (tbl (neg u) u))
  have hors := foldFin_spec I N gs hv
    (fun u gs0 => mkOr I gs0 (tbl u (neg u)) (tbl (neg u) u))
    (fun _ => 1)
    orSpec
    (fun u gs1 gs2 w hpre hsp =>
      ⟨by have := hsp.1; have := hpre.length_le; omega,
       fun x hx => by rw [evalW_prefix x hpre (by have := hsp.1; omega)]; exact hsp.2 x hx⟩)
    (fun u gs0 hv0 hpre0 => by
      have hlen : gs.length ≤ gs0.length := hpre0.length_le
      have h1 : tbl u (neg u) < I + gs0.length := by have := htbl u (neg u); omega
      have h2 : tbl (neg u) u < I + gs0.length := by have := htbl (neg u) u; omega
      refine ⟨validMono_snoc hv0 (Or.inr rfl) h1 h2, List.prefix_append _ _, by simp [mkOr], ?_, ?_⟩
      · simp [mkOr]
      · intro x hx
        change evalW x (gs0 ++ [⟨GateOp.or, [tbl u (neg u), tbl (neg u) u]⟩]) (I + gs0.length) = _
        rw [← hx, evalW_snoc_or, evalW_prefix x hpre0 (by have := htbl u (neg u); omega),
          evalW_prefix x hpre0 (by have := htbl (neg u) u; omega)])
  set ors := foldFin N gs (fun u gs0 => mkOr I gs0 (tbl u (neg u)) (tbl (neg u) u))
  obtain ⟨hv1, hpre1, hlen1, hsp1⟩ := hors
  set ws := (List.finRange N).map ors.2
  have hws : ∀ w ∈ ws, w < I + ors.1.length := by
    intro w hw; rw [List.mem_map] at hw; obtain ⟨u, _, rfl⟩ := hw; exact (hsp1 u).1
  obtain ⟨hv2, hpre2, hlen2, hlt2, hev2⟩ := mkAndList_spec I ors.1 hv1 wTrue (by omega) ws hws
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlen1
  have hws_len : ws.length = N := by simp [ws]
  refine ⟨hv2, hpre1.trans hpre2, ?_, hlt2, ?_⟩
  · change (mkAndList I ors.1 wTrue ws).1.length ≤ gs.length + 2 * N; omega
  intro x hx hwTe
  change evalW x (mkAndList I ors.1 wTrue ws).1 (mkAndList I ors.1 wTrue ws).2 = true ↔ _
  rw [hev2 x hx, evalW_prefix x hpre1 (by omega), hwTe, Bool.true_and, List.all_eq_true]
  constructor
  · intro hall u
    have hmem : ors.2 u ∈ ws := List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩
    have hev := hall (ors.2 u) hmem
    rw [(hsp1 u).2 x hx, Bool.or_eq_true] at hev
    exact hev
  · intro hall w hw
    rw [List.mem_map] at hw; obtain ⟨u, _, rfl⟩ := hw
    rw [(hsp1 u).2 x hx, Bool.or_eq_true]
    exact hall u

lemma flatMap_map_len {α β γ : Type*} (l1 : List α) (l2 : List β) (f : α → β → γ) :
    (l1.flatMap (fun a => l2.map (fun b => f a b))).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

def mkAssigns (I n : ℕ) (wBase : ℕ) (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) :
    List (Fin n) → List (Fin n × Fin 3) → List Gate → List Gate × ℕ
  | [], pins, gs =>
    let pairs := pins.flatMap (fun p1 => pins.map (fun p2 => tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)))
    mkAndList I gs wBase pairs
  | v :: rest, pins, gs =>
    let r0 := mkAssigns I n wBase tbl rest ((v, 0) :: pins) gs
    let r1 := mkAssigns I n wBase tbl rest ((v, 1) :: pins) r0.1
    let r2 := mkAssigns I n wBase tbl rest ((v, 2) :: pins) r1.1
    let s1 := mkOr I r2.1 r0.2 r1.2
    mkOr I s1.1 s1.2 r2.2

lemma mkAssigns_spec (I n : ℕ) (gsBase : List Gate) (wBase : ℕ) (hwB : wBase < I + gsBase.length)
    (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) (htbl : ∀ u v, tbl u v < I + gsBase.length)
    (vs : List (Fin n)) (pins : List (Fin n × Fin 3))
    (gs : List Gate) (hv : ValidMono I gs) (hpre : gsBase <+: gs) :
    let r := mkAssigns I n wBase tbl vs pins gs
    ValidMono I r.1 ∧ gs <+: r.1 ∧
    r.1.length + 1 ≤ gs.length + 3 ^ vs.length * ((vs.length + pins.length) ^ 2 + 2) ∧
    r.2 < I + r.1.length ∧
    ∀ x : List Bool, x.length = I →
      (evalW x r.1 r.2 = true ↔
        ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = vs ∧
          evalW x gsBase wBase = true ∧
          ∀ p1 ∈ ext ++ pins, ∀ p2 ∈ ext ++ pins,
            evalW x gsBase (tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true) := by
  induction vs generalizing pins gs with
  | nil =>
    let pairs := pins.flatMap (fun p1 => pins.map (fun p2 => tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)))
    have hlen : gsBase.length ≤ gs.length := hpre.length_le
    have hwB' : wBase < I + gs.length := by omega
    have hpairs : ∀ w ∈ pairs, w < I + gs.length := by
      intro w hw
      simp only [pairs, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨p1, _, p2, _, rfl⟩ := hw
      have := htbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false); omega
    obtain ⟨hv1, hpre1, hlen1, hlt1, hev1⟩ := mkAndList_spec I gs hv wBase hwB' pairs hpairs
    have hplen : pairs.length = pins.length ^ 2 := by
      rw [flatMap_map_len]; ring
    refine ⟨hv1, hpre1, ?_, hlt1, ?_⟩
    · change (mkAndList I gs wBase pairs).1.length + 1 ≤ _
      simp only [List.length_nil, pow_zero, Nat.zero_add, one_mul]; omega
    · intro x hx
      change evalW x (mkAndList I gs wBase pairs).1 (mkAndList I gs wBase pairs).2 = true ↔ _
      rw [hev1 x hx, evalW_prefix x hpre (by omega)]
      simp only [Bool.and_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨hB, hall⟩
        refine ⟨[], rfl, hB, fun p1 hp1 p2 hp2 => ?_⟩
        simp only [List.nil_append] at hp1 hp2
        have hmem : tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_map]; exact ⟨p1, hp1, p2, hp2, rfl⟩
        have hev := hall _ hmem
        rwa [evalW_prefix x hpre (by have := htbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false); omega)] at hev
      · rintro ⟨ext, hm, hB, hall⟩
        have hext : ext = [] := by cases ext <;> simp at hm; rfl
        subst hext
        refine ⟨hB, fun w hw => ?_⟩
        simp only [pairs, List.mem_flatMap, List.mem_map] at hw
        obtain ⟨p1, hp1, p2, hp2, rfl⟩ := hw
        rw [evalW_prefix x hpre (by have := htbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false); omega)]
        exact hall p1 hp1 p2 hp2
  | cons v rest ih =>
    set r0 := mkAssigns I n wBase tbl rest ((v, 0) :: pins) gs
    obtain ⟨hv0, hpre0, hlen0, hlt0, hev0⟩ := ih ((v, 0) :: pins) gs hv hpre
    set r1 := mkAssigns I n wBase tbl rest ((v, 1) :: pins) r0.1
    obtain ⟨hv1, hpre1, hlen1, hlt1, hev1⟩ := ih ((v, 1) :: pins) r0.1 hv0 (hpre.trans hpre0)
    set r2 := mkAssigns I n wBase tbl rest ((v, 2) :: pins) r1.1
    obtain ⟨hv2, hpre2, hlen2, hlt2, hev2⟩ := ih ((v, 2) :: pins) r1.1 hv1 ((hpre.trans hpre0).trans hpre1)
    have hlt0' : r0.2 < I + r2.1.length := by
      have h1 := hpre1.length_le; have h2 := hpre2.length_le
      dsimp only [r0, r1, r2] at hlt0 h1 h2 ⊢; omega
    have hlt1' : r1.2 < I + r2.1.length := by
      have h2 := hpre2.length_le
      dsimp only [r1, r2] at hlt1 h2 ⊢; omega
    set s1 := mkOr I r2.1 r0.2 r1.2
    have hvs1 : ValidMono I s1.1 := validMono_snoc hv2 (Or.inr rfl) hlt0' hlt1'
    have hpres1 : r2.1 <+: s1.1 := List.prefix_append _ _
    have hlens1 : s1.1.length = r2.1.length + 1 := by simp [s1, mkOr]
    have hlts1 : s1.2 < I + s1.1.length := by simp [s1, mkOr]
    have hlt2' : r2.2 < I + s1.1.length := by dsimp only [r2] at hlt2 hlens1 ⊢; omega
    set s2 := mkOr I s1.1 s1.2 r2.2
    have hvs2 : ValidMono I s2.1 := validMono_snoc hvs1 (Or.inr rfl) hlts1 hlt2'
    have hpres2 : s1.1 <+: s2.1 := List.prefix_append _ _
    have hlens2 : s2.1.length = s1.1.length + 1 := by simp [s2, mkOr]
    have hlts2 : s2.2 < I + s2.1.length := by simp [s2, mkOr]
    refine ⟨hvs2, (((hpre0.trans hpre1).trans hpre2).trans hpres1).trans hpres2, ?_, hlts2, ?_⟩
    · simp only [List.length_cons] at hlen0 hlen1 hlen2 ⊢
      have hpow : 3 ^ (rest.length + 1) = 3 * 3 ^ rest.length := by ring
      have hsq : rest.length + (pins.length + 1) = rest.length + 1 + pins.length := by omega
      rw [hsq] at hlen0 hlen1 hlen2
      change s2.1.length + 1 ≤ _
      rw [hpow]
      dsimp only [r0, r1, r2] at hlen0 hlen1 hlen2 hlens1 hlens2 ⊢
      nlinarith only [hlen0, hlen1, hlen2, hlens1, hlens2]
    · intro x hx
      change evalW x s2.1 s2.2 = true ↔ _
      have hevs2 : evalW x s2.1 s2.2 = (evalW x s1.1 s1.2 || evalW x s1.1 r2.2) := by
        dsimp only [s2, mkOr]; rw [← hx, evalW_snoc_or]
      have hevs1 : evalW x s1.1 s1.2 = (evalW x r2.1 r0.2 || evalW x r2.1 r1.2) := by
        dsimp only [s1, mkOr]; rw [← hx, evalW_snoc_or]
      rw [hevs2, hevs1,
        evalW_prefix x (hpre1.trans hpre2) (by dsimp only [r0] at hlt0 ⊢; omega),
        evalW_prefix x hpre2 (by dsimp only [r1] at hlt1 ⊢; omega),
        evalW_prefix x hpres1 (by dsimp only [r2] at hlt2 ⊢; omega)]
      simp only [Bool.or_eq_true]
      rw [hev0 x hx, hev1 x hx, hev2 x hx]
      have hmem_iff : ∀ (c : Fin 3) (ext' : List (Fin n × Fin 3)) (p : Fin n × Fin 3),
          p ∈ ext' ++ (v, c) :: pins ↔ p ∈ ((v, c) :: ext') ++ pins := by
        intro c ext' p; simp only [List.mem_append, List.mem_cons]; tauto
      constructor
      · rintro ((⟨ext', hm, hB, hall⟩ | ⟨ext', hm, hB, hall⟩) | ⟨ext', hm, hB, hall⟩)
        · exact ⟨(v, 0) :: ext', by simp [hm], hB, fun p1 hp1 p2 hp2 =>
            hall p1 ((hmem_iff 0 ext' p1).2 hp1) p2 ((hmem_iff 0 ext' p2).2 hp2)⟩
        · exact ⟨(v, 1) :: ext', by simp [hm], hB, fun p1 hp1 p2 hp2 =>
            hall p1 ((hmem_iff 1 ext' p1).2 hp1) p2 ((hmem_iff 1 ext' p2).2 hp2)⟩
        · exact ⟨(v, 2) :: ext', by simp [hm], hB, fun p1 hp1 p2 hp2 =>
            hall p1 ((hmem_iff 2 ext' p1).2 hp1) p2 ((hmem_iff 2 ext' p2).2 hp2)⟩
      · rintro ⟨ext, hm, hB, hall⟩
        cases ext with
        | nil => simp at hm
        | cons hd tl =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rcases hd with ⟨v', c⟩
          dsimp only at hm
          rcases hm with ⟨rfl, hm'⟩
          have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by
            rcases c with ⟨cv, hcv⟩
            have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          rcases hc3 with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨tl, hm', hB, fun p1 hp1 p2 hp2 =>
              hall p1 ((hmem_iff 0 tl p1).1 hp1) p2 ((hmem_iff 0 tl p2).1 hp2)⟩)
          · exact Or.inl (Or.inr ⟨tl, hm', hB, fun p1 hp1 p2 hp2 =>
              hall p1 ((hmem_iff 1 tl p1).1 hp1) p2 ((hmem_iff 1 tl p2).1 hp2)⟩)
          · exact Or.inr ⟨tl, hm', hB, fun p1 hp1 p2 hp2 =>
              hall p1 ((hmem_iff 2 tl p1).1 hp1) p2 ((hmem_iff 2 tl p2).1 hp2)⟩

noncomputable def mkQuery (I n m : ℕ) (F : Fin m → Finset (Fin n)) (wTrue wBase : ℕ)
    (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) (pins : List (Fin n × Fin 3)) (gs : List Gate) :
    List Gate × ℕ :=
  let fam := foldFin m gs (fun j gs0 => mkAssigns I n wBase tbl (F j).toList pins gs0)
  mkAndList I fam.1 wTrue ((List.finRange m).map fam.2)

lemma mkQuery_spec (I n m : ℕ) (F : Fin m → Finset (Fin n))
    (gsBase : List Gate) (wTrue : ℕ) (hwT : wTrue < I)
    (wBase : ℕ) (hwB : wBase < I + gsBase.length)
    (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) (htbl : ∀ u v, tbl u v < I + gsBase.length)
    (pins : List (Fin n × Fin 3)) (hpins : pins.length ≤ 2)
    (gs : List Gate) (hv : ValidMono I gs) (hpre : gsBase <+: gs) :
    let r := mkQuery I n m F wTrue wBase tbl pins gs
    ValidMono I r.1 ∧ gs <+: r.1 ∧
    r.1.length ≤ gs.length + 3 * ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card ∧
    r.2 < I + r.1.length ∧
    ∀ x : List Bool, x.length = I → evalW x gsBase wTrue = true →
      (evalW x r.1 r.2 = true ↔
        ∀ j : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F j).toList ∧
          evalW x gsBase wBase = true ∧
          ∀ p1 ∈ ext ++ pins, ∀ p2 ∈ ext ++ pins,
            evalW x gsBase (tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true) := by
  let famSpec : Fin m → List Gate → ℕ → Prop := fun j gs' w =>
    w < I + gs'.length ∧
    ∀ x : List Bool, x.length = I →
      (evalW x gs' w = true ↔
        ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F j).toList ∧
          evalW x gsBase wBase = true ∧
          ∀ p1 ∈ ext ++ pins, ∀ p2 ∈ ext ++ pins,
            evalW x gsBase (tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true)
  have hfam := foldFin_spec I m gs hv
    (fun j gs0 => mkAssigns I n wBase tbl (F j).toList pins gs0)
    (fun j => 2 * (F j).card.succ.succ ^ 2 * 3 ^ (F j).card)
    famSpec
    (fun j gs1 gs2 w hpre12 hsp =>
      ⟨by have := hsp.1; have := hpre12.length_le; omega,
       fun x hx => by rw [evalW_prefix x hpre12 (by have := hsp.1; omega)]; exact hsp.2 x hx⟩)
    (fun j gs0 hv0 hpre0 => by
      obtain ⟨hva, hprea, hlena, hlta, heva⟩ :=
        mkAssigns_spec I n gsBase wBase hwB tbl htbl (F j).toList pins gs0 hv0 (hpre.trans hpre0)
      have hlen_t : (F j).toList.length = (F j).card := Finset.length_toList (F j)
      rw [hlen_t] at hlena
      have hsq : ((F j).card + pins.length) ^ 2 + 2 ≤ 2 * (F j).card.succ.succ ^ 2 := by
        have ha : (F j).card + pins.length ≤ (F j).card.succ.succ := by omega
        have hb : ((F j).card + pins.length) ^ 2 ≤ (F j).card.succ.succ ^ 2 := Nat.pow_le_pow_left ha 2
        have hc : 2 ≤ (F j).card.succ.succ ^ 2 := by
          have : 2 ≤ (F j).card.succ.succ := by omega
          nlinarith only [this]
        omega
      have hmul : 3 ^ (F j).card * (((F j).card + pins.length) ^ 2 + 2) ≤
          2 * (F j).card.succ.succ ^ 2 * 3 ^ (F j).card := by
        calc 3 ^ (F j).card * (((F j).card + pins.length) ^ 2 + 2)
            ≤ 3 ^ (F j).card * (2 * (F j).card.succ.succ ^ 2) := Nat.mul_le_mul_left _ hsq
          _ = 2 * (F j).card.succ.succ ^ 2 * 3 ^ (F j).card := by ring
      exact ⟨hva, hprea, by omega, hlta, heva⟩)
  set fam := foldFin m gs (fun j gs0 => mkAssigns I n wBase tbl (F j).toList pins gs0)
  obtain ⟨hv1, hpre1, hlen1, hsp1⟩ := hfam
  set ws := (List.finRange m).map fam.2
  have hws : ∀ w ∈ ws, w < I + fam.1.length := by
    intro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw; exact (hsp1 j).1
  obtain ⟨hv2, hpre2, hlen2, hlt2, hev2⟩ := mkAndList_spec I fam.1 hv1 wTrue (by omega) ws hws
  have hws_len : ws.length = m := by simp [ws]
  have hm_le : m ≤ ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card := by
    calc m = ∑ _j : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card := by
        apply Finset.sum_le_sum; intro j _
        have h3 : 1 ≤ 3 ^ (F j).card := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ (F j).card.succ.succ := by omega
        have h4 : 1 ≤ (F j).card.succ.succ ^ 2 := by nlinarith only [h2]
        nlinarith only [h3, h4]
  have hsum2 : (∑ j : Fin m, 2 * (F j).card.succ.succ ^ 2 * 3 ^ (F j).card) =
      2 * ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  refine ⟨hv2, hpre1.trans hpre2, ?_, hlt2, ?_⟩
  · change (mkAndList I fam.1 wTrue ws).1.length ≤ _; omega
  intro x hx hwTe
  change evalW x (mkAndList I fam.1 wTrue ws).1 (mkAndList I fam.1 wTrue ws).2 = true ↔ _
  rw [hev2 x hx, evalW_prefix x (hpre.trans hpre1) (by omega), hwTe, Bool.true_and, List.all_eq_true]
  constructor
  · intro hall j
    have hmem : fam.2 j ∈ ws := List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
    exact ((hsp1 j).2 x hx).1 (hall (fam.2 j) hmem)
  · intro hall w hw
    rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw
    exact ((hsp1 j).2 x hx).2 (hall j)

def decTapIdx (n : ℕ) (q : Fin (9 * n * n)) : (Fin n × Fin 3) × (Fin n × Fin 3) :=
  let p1 := q.val / (3 * n)
  let p2 := q.val % (3 * n)
  have hpos : 0 < 3 * n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hq := q.isLt
    have hzero : 9 * n * n = 0 := by rw [hn0]
    omega
  have h1 : p1 < 3 * n := Nat.div_lt_of_lt_mul (by have := q.isLt; nlinarith)
  have h2 : p2 < 3 * n := Nat.mod_lt _ hpos
  ((⟨p1 / 3, by omega⟩, ⟨p1 % 3, by omega⟩), (⟨p2 / 3, by omega⟩, ⟨p2 % 3, by omega⟩))

def encTapIdx {n : ℕ} (i : Fin n) (a : Fin 3) (j : Fin n) (b : Fin 3) : Fin (9 * n * n) :=
  ⟨(3 * i.val + a.val) * (3 * n) + (3 * j.val + b.val), by
    have hi := i.isLt; have ha := a.isLt; have hj := j.isLt; have hb := b.isLt
    have h1 : 3 * i.val + a.val + 1 ≤ 3 * n := by omega
    have h2 : 3 * j.val + b.val < 3 * n := by omega
    nlinarith only [h1, h2]⟩

lemma decTapIdx_encTapIdx {n : ℕ} (i : Fin n) (a : Fin 3) (j : Fin n) (b : Fin 3) :
    decTapIdx n (encTapIdx i a j b) = ((i, a), (j, b)) := by
  have hi := i.isLt; have ha := a.isLt; have hj := j.isLt; have hb := b.isLt
  have hpos : 0 < 3 * n := by omega
  have hlt2 : 3 * j.val + b.val < 3 * n := by omega
  have hdiv : ((3 * i.val + a.val) * (3 * n) + (3 * j.val + b.val)) / (3 * n) = 3 * i.val + a.val := by
    rw [Nat.mul_comm (3 * i.val + a.val) (3 * n), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, add_zero]
  have hmod : ((3 * i.val + a.val) * (3 * n) + (3 * j.val + b.val)) % (3 * n) = 3 * j.val + b.val := by
    rw [Nat.mul_comm (3 * i.val + a.val) (3 * n), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  dsimp only [decTapIdx, encTapIdx]
  simp only [hdiv, hmod]
  ext <;> dsimp only <;> omega

noncomputable def mkAllTaps (I n m : ℕ) (F : Fin m → Finset (Fin n)) (wTrue wBase : ℕ)
    (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) (gs : List Gate) :
    List Gate × (Fin n → Fin 3 → Fin n → Fin 3 → ℕ) :=
  let built := foldFin (9 * n * n) gs (fun q gs0 =>
    let pair := decTapIdx n q
    mkQuery I n m F wTrue wBase tbl [pair.1, pair.2] gs0)
  (built.1, fun i a j b => built.2 (encTapIdx i a j b))

lemma mkAllTaps_spec (I n m : ℕ) (F : Fin m → Finset (Fin n))
    (gsBase : List Gate) (wTrue : ℕ) (hwT : wTrue < I)
    (wBase : ℕ) (hwB : wBase < I + gsBase.length)
    (tbl : Fin (6 * n) → Fin (6 * n) → ℕ) (htbl : ∀ u v, tbl u v < I + gsBase.length)
    (gs : List Gate) (hv : ValidMono I gs) (hpre : gsBase <+: gs) :
    let cost := ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card
    let r := mkAllTaps I n m F wTrue wBase tbl gs
    ValidMono I r.1 ∧ gs <+: r.1 ∧ r.1.length ≤ gs.length + 27 * n ^ 2 * cost ∧
    (∀ i a j b, r.2 i a j b < I + r.1.length) ∧
    (∀ x : List Bool, x.length = I → evalW x gsBase wTrue = true →
      ∀ i a j b,
        (evalW x r.1 (r.2 i a j b) = true ↔
          ∀ k : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F k).toList ∧
            evalW x gsBase wBase = true ∧
            ∀ p1 ∈ ext ++ [(i, a), (j, b)], ∀ p2 ∈ ext ++ [(i, a), (j, b)],
              evalW x gsBase (tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true)) := by
  let cost := ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card
  let tapSpec : Fin (9 * n * n) → List Gate → ℕ → Prop := fun q gs' w =>
    let pair := decTapIdx n q
    w < I + gs'.length ∧
    ∀ x : List Bool, x.length = I → evalW x gsBase wTrue = true →
      (evalW x gs' w = true ↔
        ∀ k : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F k).toList ∧
          evalW x gsBase wBase = true ∧
          ∀ p1 ∈ ext ++ [pair.1, pair.2], ∀ p2 ∈ ext ++ [pair.1, pair.2],
            evalW x gsBase (tbl (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true)
  have hbuilt := foldFin_spec I (9 * n * n) gs hv
    (fun q gs0 =>
      let pair := decTapIdx n q
      mkQuery I n m F wTrue wBase tbl [pair.1, pair.2] gs0)
    (fun _ => 3 * cost)
    tapSpec
    (fun q gs1 gs2 w hpre12 hsp =>
      ⟨by have := hsp.1; have := hpre12.length_le; omega,
       fun x hx hwTe => by rw [evalW_prefix x hpre12 (by have := hsp.1; omega)]; exact hsp.2 x hx hwTe⟩)
    (fun q gs0 hv0 hpre0 => by
      let pair := decTapIdx n q
      obtain ⟨hv1, hpre1, hlen1, hlt1, hev1⟩ :=
        mkQuery_spec I n m F gsBase wTrue hwT wBase hwB tbl htbl [pair.1, pair.2] (by simp) gs0 hv0 (hpre.trans hpre0)
      exact ⟨hv1, hpre1, hlen1, hlt1, hev1⟩)
  obtain ⟨hv1, hpre1, hlen1, hsp1⟩ := hbuilt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlen1
  have hmul : 9 * n * n * (3 * cost) = 27 * n ^ 2 * cost := by ring
  refine ⟨hv1, hpre1, ?_, fun i a j b => (hsp1 (encTapIdx i a j b)).1, ?_⟩
  · change (foldFin (9 * n * n) gs _).1.length ≤ _; dsimp only [cost] at hlen1 hmul ⊢; omega
  intro x hx hwTe i a j b
  have hsp := (hsp1 (encTapIdx i a j b)).2 x hx hwTe
  dsimp only [tapSpec] at hsp
  rw [decTapIdx_encTapIdx] at hsp
  exact hsp

lemma query_spec_iff {n m : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (F : Fin m → Finset (Fin n)) (A : Fin n → Fin 3 → Bool)
    (hcov : ∃ j, ∀ v, (∀ c, A v c = true) → v ∈ F j)
    (pins : List (Fin n × Fin 3)) :
    (∀ j : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F j).toList ∧
      (∀ u : Fin (6 * n), ¬Reach edge A u (negLit u) ∨ ¬Reach edge A (negLit u) u) ∧
      ∀ p1 ∈ ext ++ pins, ∀ p2 ∈ ext ++ pins,
        ¬Reach edge A (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) ↔
    ∃ f : Fin n → Fin 3,
      ((∀ v, A v (f v) = true) ∧ ∀ u v, edge u v → f u ≠ f v) ∧
      ∀ p ∈ pins, f p.1 = p.2 := by
  constructor
  · intro hall
    obtain ⟨j0, hj0⟩ := hcov
    obtain ⟨ext, hext, hBase0, hPins0⟩ := hall j0
    let S : Finset (Fin (6 * n)) := (ext ++ pins).toFinset.image (fun p => litIdx p.1 p.2 true)
    have hBase : ∀ x : Fin (6 * n), ¬(Reach edge A x (negLit x) ∧ Reach edge A (negLit x) x) := by
      intro x ⟨h1, h2⟩; rcases hBase0 x with h | h; exact h h1; exact h h2
    have hPins : ∀ x ∈ S, ∀ y ∈ S, ¬Reach edge A x (negLit y) := by
      intro x hx y hy
      simp only [S, Finset.mem_image, List.mem_toFinset] at hx hy
      obtain ⟨p1, hp1, rfl⟩ := hx; obtain ⟨p2, hp2, rfl⟩ := hy
      rw [litIdx_neg]; exact hPins0 p1 hp1 p2 hp2
    obtain ⟨τ, hsat, hS⟩ := twoSat_extend edge A S hBase hPins
    have hS' : ∀ p ∈ ext ++ pins, evalLit τ (litIdx p.1 p.2 true) = true := by
      intro p hp; apply hS; simp only [S, Finset.mem_image, List.mem_toFinset]; exact ⟨p, hp, rfl⟩
    exact coloring_from_tau edge A (F j0) hj0 ext pins hext τ hsat hS'
  · rintro ⟨f, ⟨hA, hE⟩, hfp⟩ j
    let τ : Fin n → Fin 3 → Bool := fun v c => decide (f v = c)
    have hsat := coloring_satisfies_impEdge edge A f hA hE
    let ext : List (Fin n × Fin 3) := (F j).toList.map (fun v => (v, f v))
    refine ⟨ext, by simp [ext, Function.comp_def], ?_, ?_⟩
    · intro u
      cases hev : evalLit τ u
      · right; intro hr
        have h2 := reach_preserves_evalLit edge A τ hsat hr (by rw [evalLit_neg, hev]; rfl)
        rw [hev] at h2; cases h2
      · left; intro hr
        have h2 := reach_preserves_evalLit edge A τ hsat hr hev
        rw [evalLit_neg, hev] at h2; cases h2
    · intro p1 hp1 p2 hp2 hr
      have hp_eq : ∀ p ∈ ext ++ pins, f p.1 = p.2 := by
        intro p hp; rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [ext, List.mem_map] at hp; obtain ⟨v, _, rfl⟩ := hp; rfl
        · exact hfp p hp
      have h1 : evalLit τ (litIdx p1.1 p1.2 true) = true := by simp [evalLit_idx, τ, hp_eq p1 hp1]
      have h2 := reach_preserves_evalLit edge A τ hsat hr h1
      simp [evalLit_idx, τ, hp_eq p2 hp2] at h2

theorem main_proof (n m : ℕ) (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (F : Fin m → Finset (Fin n)) :
    let I := 3 * n + 2
    let cost := ∑ j : Fin m, (F j).card.succ.succ ^ 2 * 3 ^ (F j).card
    ∃ (C : Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → ℕ),
      Monotone2 C ∧ ReadsBack I C ∧
      C.size ≤ 2000 * (n + 1) ^ 3 + 100 * (n + 1) ^ 2 * cost ∧ C.output < I + C.size ∧
      (∀ i a j b, tap i a j b < I + C.size) ∧
      ∀ A : Fin n → Fin 3 → Bool,
        (∃ j, ∀ v, (∀ c, A v c = true) → v ∈ F j) →
        let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false, true])
        let fits := fun (f : Fin n → Fin 3) =>
          (∀ v, A v (f v) = true) ∧ ∀ u v, edge u v → f u ≠ f v
        (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
        ∀ i a j b, (ws.getD (tap i a j b) false = true ↔ ∃ f, fits f ∧ f i = a ∧ f j = b) := by
  intro I cost
  let N := 6 * n
  let wTrue := 3 * n + 1
  have hwT : wTrue < I := by dsimp [I, wTrue]; omega
  let tbl0 : Fin N → Fin N → ℕ := noEdgeWire edge
  have htbl0 : ∀ u v, tbl0 u v < I + ([] : List Gate).length := fun u v => by
    have := noEdgeWire_lt edge u v; dsimp [I]; omega
  set fw := mkFwLoop I N [] tbl0 N (le_refl N)
  obtain ⟨hv_fw, hpre_fw, hlen_fw, hlt_fw, hsp_fw⟩ :=
    mkFwLoop_spec I N [] (validMono_nil I) tbl0 htbl0 N (le_refl N)
  set base := mkBaseOk I N wTrue fw.1 fw.2 negLit
  obtain ⟨hv_base, hpre_base, hlen_base, hlt_base, hsp_base⟩ :=
    mkBaseOk_spec I N wTrue hwT fw.1 hv_fw fw.2 hlt_fw negLit
  have htbl_base : ∀ u v, fw.2 u v < I + base.1.length := fun u v => by
    have h1 := hlt_fw u v; have h2 := hpre_base.length_le
    dsimp only [fw, base] at h1 h2 ⊢; omega
  set qOut := mkQuery I n m F wTrue base.2 fw.2 [] base.1
  obtain ⟨hv_out, hpre_out, hlen_out, hlt_out, hsp_out⟩ :=
    mkQuery_spec I n m F base.1 wTrue hwT base.2 hlt_base fw.2 htbl_base [] (by simp) base.1 hv_base (List.prefix_refl _)
  set qTaps := mkAllTaps I n m F wTrue base.2 fw.2 qOut.1
  obtain ⟨hv_taps, hpre_taps, hlen_taps, hlt_taps, hsp_taps⟩ :=
    mkAllTaps_spec I n m F base.1 wTrue hwT base.2 hlt_base fw.2 htbl_base qOut.1 hv_out hpre_out
  let C : Circuit := ⟨qTaps.1, qOut.2⟩
  refine ⟨C, qTaps.2, hv_taps.1, validMono_to_readsBack hv_taps _, ?_, ?_, ?_, ?_⟩
  · change qTaps.1.length ≤ 2000 * (n + 1) ^ 3 + 100 * (n + 1) ^ 2 * cost
    simp only [List.length_nil, Nat.zero_add] at hlen_fw
    have hc1 : N * (2 * N * N) + 2 * N ≤ 2000 * (n + 1) ^ 3 := by
      dsimp only [N]
      have h1 : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      have h2 : n ^ 3 = n * n * n := by ring
      nlinarith only [h1, h2]
    have hc2 : 3 * cost + 27 * n ^ 2 * cost ≤ 100 * (n + 1) ^ 2 * cost := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      have hcoef : 3 + 27 * n ^ 2 ≤ 100 * (n + 1) ^ 2 := by omega
      calc 3 * cost + 27 * n ^ 2 * cost = (3 + 27 * n ^ 2) * cost := by ring
        _ ≤ 100 * (n + 1) ^ 2 * cost := Nat.mul_le_mul_right cost hcoef
    dsimp only [cost, fw, base, qOut, qTaps] at hc2 hlen_fw hlen_base hlen_out hlen_taps ⊢
    omega
  · change qOut.2 < I + qTaps.1.length
    have h1 := hpre_taps.length_le
    dsimp only [qOut, qTaps] at hlt_out h1 ⊢; omega
  · intro i a j b; exact hlt_taps i a j b
  · intro A hcov
    have hlenA : (inp A).length = I := inp_len A
    have htbl0_iff : ∀ u v : Fin (6 * n),
        evalW (inp A) [] (tbl0 u v) = true ↔ ¬(u = v ∨ impEdge edge A u v) := by
      intro u v
      rw [evalW_nil]
      unfold impEdge tbl0
      by_cases h : u = v
      · subst h
        have hw : noEdgeWire edge u u = 3 * n := by unfold noEdgeWire; simp
        rw [hw, inp_getD_false]; simp
      · simp only [h, false_or, ne_eq, not_false_eq_true, true_and]
        cases (inp A).getD (noEdgeWire edge u v) false <;> simp
    have hfw_iff : ∀ u v : Fin (6 * n),
        evalW (inp A) fw.1 (fw.2 u v) = true ↔ ¬Reach edge A u v := by
      intro u v
      rw [hsp_fw (inp A) hlenA (impEdge edge A) htbl0_iff u v, ReachK_iff]; rfl
    have hfw_base : ∀ u v : Fin (6 * n),
        evalW (inp A) base.1 (fw.2 u v) = true ↔ ¬Reach edge A u v := by
      intro u v
      rw [evalW_prefix (inp A) hpre_base (by have h1 := hlt_fw u v; dsimp only [fw] at h1 ⊢; omega)]
      exact hfw_iff u v
    have hwT_fw : evalW (inp A) fw.1 wTrue = true := by
      rw [evalW_prefix (inp A) hpre_fw (by simp; omega), evalW_nil]
      exact inp_getD_true A
    have hwT_base : evalW (inp A) base.1 wTrue = true := by
      rw [evalW_prefix (inp A) hpre_base (by omega), hwT_fw]
    have hbase_iff : evalW (inp A) base.1 base.2 = true ↔
        ∀ u : Fin (6 * n), ¬Reach edge A u (negLit u) ∨ ¬Reach edge A (negLit u) u := by
      rw [hsp_base (inp A) hlenA hwT_fw]
      constructor
      · intro h u; have hu := h u; exact hu.imp (hfw_iff u (negLit u)).1 (hfw_iff (negLit u) u).1
      · intro h u; have hu := h u; exact hu.imp (hfw_iff u (negLit u)).2 (hfw_iff (negLit u) u).2
    constructor
    · change evalW (inp A) qTaps.1 qOut.2 = true ↔ _
      rw [evalW_prefix (inp A) hpre_taps (by dsimp only [qOut] at hlt_out ⊢; omega), hsp_out (inp A) hlenA hwT_base]
      have hconv : (∀ j : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F j).toList ∧
          evalW (inp A) base.1 base.2 = true ∧
          ∀ p1 ∈ ext ++ [], ∀ p2 ∈ ext ++ [],
            evalW (inp A) base.1 (fw.2 (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true) ↔
          (∀ j : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F j).toList ∧
          (∀ u : Fin (6 * n), ¬Reach edge A u (negLit u) ∨ ¬Reach edge A (negLit u) u) ∧
          ∀ p1 ∈ ext ++ [], ∀ p2 ∈ ext ++ [],
            ¬Reach edge A (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) := by
        simp_rw [hbase_iff, hfw_base]
      rw [hconv, query_spec_iff edge F A hcov []]
      simp
    · intro i a j b
      change evalW (inp A) qTaps.1 (qTaps.2 i a j b) = true ↔ _
      rw [hsp_taps (inp A) hlenA hwT_base i a j b]
      have hconv : (∀ k : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F k).toList ∧
          evalW (inp A) base.1 base.2 = true ∧
          ∀ p1 ∈ ext ++ [(i, a), (j, b)], ∀ p2 ∈ ext ++ [(i, a), (j, b)],
            evalW (inp A) base.1 (fw.2 (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) = true) ↔
          (∀ k : Fin m, ∃ ext : List (Fin n × Fin 3), ext.map Prod.fst = (F k).toList ∧
          (∀ u : Fin (6 * n), ¬Reach edge A u (negLit u) ∨ ¬Reach edge A (negLit u) u) ∧
          ∀ p1 ∈ ext ++ [(i, a), (j, b)], ∀ p2 ∈ ext ++ [(i, a), (j, b)],
            ¬Reach edge A (litIdx p1.1 p1.2 true) (litIdx p2.1 p2.2 false)) := by
        simp_rw [hbase_iff, hfw_base]
      rw [hconv, query_spec_iff edge F A hcov [(i, a), (j, b)]]
      constructor
      · rintro ⟨f, hfits, hp⟩; exact ⟨f, hfits, hp (i, a) (by simp), hp (j, b) (by simp)⟩
      · rintro ⟨f, hfits, hia, hjb⟩
        refine ⟨f, hfits, fun p hp => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hia
        · exact hjb

end PEqualNP.Outside.L_lib_2011_aux

theorem PEqualNP.Outside.L_lib_2011 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (edge : Fin n → Fin n → Prop) (F : Fin m → Finset (Fin n)),
  let I := 3*n+2
  let cost := ∑ j : Fin m, (F j).card.succ.succ^2 * 3^(F j).card
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 2000*(n+1)^3 + 100*(n+1)^2*cost ∧ C.output < I+C.size ∧
    (∀ i a j b, tap i a j b < I+C.size) ∧
    ∀ A : Fin n → Fin 3 → Bool,
      (∃ j, ∀ v, (∀ c, A v c = true) → v ∈ F j) →
      let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true])
      let fits := fun (f : Fin n → Fin 3) =>
        (∀ v, A v (f v) = true) ∧ ∀ u v, edge u v → f u ≠ f v
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ i a j b, (ws.getD (tap i a j b) false = true ↔ ∃ f, fits f ∧ f i = a ∧ f j = b) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro n m edge F
  exact PEqualNP.Outside.L_lib_2011_aux.main_proof n m edge F
