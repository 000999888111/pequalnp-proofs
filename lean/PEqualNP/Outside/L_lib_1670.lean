import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1670

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma evalWires_nil (x : List Bool) : evalWires [] x = x := rfl

lemma evalWires_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    evalWires (g :: gs) x = evalWires gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

lemma evalWires_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalWires (gs1 ++ gs2) x = evalWires gs2 (evalWires gs1 x) := by
  simp [evalWires, List.foldl_append]

lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
    rw [evalWires_cons, ih]
    simp
    omega

lemma getD_append_left_lt {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalWires_getD_prefix (gs1 gs2 : List Gate) (x : List Bool) (w : ℕ)
    (hw : w < x.length + gs1.length) :
    (evalWires (gs1 ++ gs2) x).getD w false = (evalWires gs1 x).getD w false := by
  rw [evalWires_append]
  have hlen : w < (evalWires gs1 x).length := by rw [evalWires_length]; exact hw
  generalize evalWires gs1 x = y at hlen ⊢
  induction gs2 generalizing y with
  | nil => rfl
  | cons g gs ih =>
    rw [evalWires_cons]
    rw [ih (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) (by simp; omega)]
    exact getD_append_left_lt y _ w false hlen

lemma evalWires_getD_input (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (evalWires gs x).getD w false = x.getD w false := by
  have h := evalWires_getD_prefix [] gs x w (by simpa using hw)
  simpa [evalWires_nil] using h

lemma evalWires_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < x.length + j) :
    (evalWires gs x).getD (x.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval
        ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i => (evalWires gs x).getD i false) := by
  set g := gs.getD j ⟨GateOp.or, []⟩ with hg_def
  have hget : gs[j] = g := by
    simp [hg_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hsplit : gs = gs.take j ++ (g :: gs.drop (j + 1)) := by
    rw [← hget, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hstep1 : (evalWires gs x).getD (x.length + j) false =
      (evalWires (gs.take j ++ [g]) x).getD (x.length + j) false := by
    have hsplit2 : gs = (gs.take j ++ [g]) ++ gs.drop (j + 1) := by
      simpa [List.append_assoc] using hsplit
    conv_lhs => rw [hsplit2]
    apply evalWires_getD_prefix
    simp [htake_len]
  rw [hstep1, evalWires_append, evalWires_cons, evalWires_nil]
  have hpre_len : (evalWires (gs.take j) x).length = x.length + j := by
    rw [evalWires_length, htake_len]
  have hlast : (evalWires (gs.take j) x ++
      [g.op.eval (g.inputs.map fun i => (evalWires (gs.take j) x).getD i false)]).getD
      (x.length + j) false =
      g.op.eval (g.inputs.map fun i => (evalWires (gs.take j) x).getD i false) := by
    simp only [List.getD_eq_getElem?_getD, ← hpre_len]
    rw [List.getElem?_append_right (le_refl _)]
    simp
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < x.length + (gs.take j).length := by rw [htake_len]; exact hrb i hi
  conv_rhs => rw [hsplit]
  exact (evalWires_getD_prefix (gs.take j) (g :: gs.drop (j + 1)) x i hilt).symm

lemma circuit_wires_eq (C : Circuit) (x : List Bool) : C.wires x = evalWires C.gates x := rfl

lemma oneEach_length {M N : ℕ} (u : Fin M) (v : Fin N) : (oneEach u v).length = M + N := by
  simp [oneEach]

lemma oneEach_getD_left {M N : ℕ} (u : Fin M) (v : Fin N) (w : ℕ) (hw : w < M) :
    (oneEach u v).getD w false = decide (⟨w, hw⟩ = u) := by
  unfold oneEach
  rw [getD_append_left_lt _ _ w false (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

lemma oneEach_getD_right {M N : ℕ} (u : Fin M) (v : Fin N) (w : ℕ) (hw1 : M ≤ w) (hw2 : w < M + N) :
    (oneEach u v).getD w false = decide (⟨w - M, by omega⟩ = v) := by
  unfold oneEach
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hw1])]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  have hlt : w - M < N := by omega
  simp [hlt]

lemma eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  simp [GateOp.eval]

lemma eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  simp [GateOp.eval]

lemma list_len2 {α : Type*} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l with
  | [a, b] => exact ⟨a, b, rfl⟩

lemma bottom_or_spec {M N p : ℕ} {C : Circuit}
    (hp : p ≤ C.size)
    (hrb : ReadsBack (M + N) C)
    (hbot : ∀ j < p, (gateAt C j).inputs.length = 2 ∧ (gateAt C j).op = GateOp.or) :
    ∀ w < M + N + p, ∃ (L : Finset (Fin M)) (R : Finset (Fin N)),
      ∀ (u : Fin M) (v : Fin N),
        (C.wires (oneEach u v)).getD w false = true ↔ u ∈ L ∨ v ∈ R := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases h1 : w < M
    · refine ⟨{⟨w, h1⟩}, ∅, fun u v => ?_⟩
      rw [circuit_wires_eq, evalWires_getD_input _ _ w (by rw [oneEach_length]; omega),
          oneEach_getD_left u v w h1]
      simp [eq_comm]
    · by_cases h2 : w < M + N
      · refine ⟨∅, {⟨w - M, by omega⟩}, fun u v => ?_⟩
        rw [circuit_wires_eq, evalWires_getD_input _ _ w (by rw [oneEach_length]; omega),
            oneEach_getD_right u v w (by omega) h2]
        simp [eq_comm]
      · set j := w - (M + N) with hj_def
        have hjp : j < p := by omega
        have hjC : j < C.gates.length := lt_of_lt_of_le hjp hp
        have hw_eq : w = M + N + j := by omega
        rcases hbot j hjp with ⟨hlen, hop⟩
        rcases list_len2 hlen with ⟨a, b, hab⟩
        have ha_lt : a < M + N + j := hrb j hjC a (by rw [hab]; simp)
        have hb_lt : b < M + N + j := hrb j hjC b (by rw [hab]; simp)
        rcases ih a (by omega) (by omega) with ⟨La, Ra, hspec_a⟩
        rcases ih b (by omega) (by omega) with ⟨Lb, Rb, hspec_b⟩
        refine ⟨La ∪ Lb, Ra ∪ Rb, fun u v => ?_⟩
        rw [hw_eq, circuit_wires_eq, ← oneEach_length u v]
        rw [evalWires_getD_gate C.gates (oneEach u v) j hjC (by
          rw [oneEach_length]
          exact fun i hi => hrb j hjC i hi)]
        change (gateAt C j).op.eval
          ((gateAt C j).inputs.map fun i => (C.wires (oneEach u v)).getD i false) = true ↔ _
        rw [hop, hab]
        simp only [List.map_cons, List.map_nil, eval_or2, Bool.or_eq_true,
          hspec_a u v, hspec_b u v, Finset.mem_union]
        tauto

lemma top_or_spec {M N p q : ℕ} {C : Circuit}
    (_hpq : p + q ≤ C.size)
    (hrb : ReadsBack (M + N) C)
    (htop : ∀ j, p + q ≤ j → j < C.size →
      (gateAt C j).inputs.length = 2 ∧ (gateAt C j).op = GateOp.or ∧
      ∀ w ∈ (gateAt C j).inputs, M + N + p ≤ w) :
    ∀ j, p ≤ j → j < C.size →
      ∃ A : Finset (Fin q), ∀ (u : Fin M) (v : Fin N),
        (C.wires (oneEach u v)).getD (M + N + j) false = true ↔
          ∃ r ∈ A, (C.wires (oneEach u v)).getD (M + N + p + r.val) false = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjp hjC
    by_cases hmid : j < p + q
    · refine ⟨{⟨j - p, by omega⟩}, fun u v => ?_⟩
      have hidx : M + N + p + (j - p) = M + N + j := by omega
      simp [hidx]
    · rcases htop j (by omega) hjC with ⟨hlen, hop, hge⟩
      rcases list_len2 hlen with ⟨a, b, hab⟩
      have ha_lt : a < M + N + j := hrb j hjC a (by rw [hab]; simp)
      have hb_lt : b < M + N + j := hrb j hjC b (by rw [hab]; simp)
      have ha_ge : M + N + p ≤ a := hge a (by rw [hab]; simp)
      have hb_ge : M + N + p ≤ b := hge b (by rw [hab]; simp)
      rcases ih (a - (M + N)) (by omega) (by omega) (by omega) with ⟨Aa, hAa⟩
      rcases ih (b - (M + N)) (by omega) (by omega) (by omega) with ⟨Ab, hAb⟩
      have ha_eq : M + N + (a - (M + N)) = a := by omega
      have hb_eq : M + N + (b - (M + N)) = b := by omega
      refine ⟨Aa ∪ Ab, fun u v => ?_⟩
      conv_lhs => rw [circuit_wires_eq, ← oneEach_length u v]
      rw [evalWires_getD_gate C.gates (oneEach u v) j hjC (by
        rw [oneEach_length]
        exact fun i hi => hrb j hjC i hi)]
      change (gateAt C j).op.eval
        ((gateAt C j).inputs.map fun i => (C.wires (oneEach u v)).getD i false) = true ↔ _
      rw [hop, hab]
      simp only [List.map_cons, List.map_nil, eval_or2, Bool.or_eq_true]
      rw [← ha_eq, ← hb_eq, hAa u v, hAb u v]
      constructor
      · rintro (⟨r, hr, hval⟩ | ⟨r, hr, hval⟩)
        · exact ⟨r, Finset.mem_union_left _ hr, hval⟩
        · exact ⟨r, Finset.mem_union_right _ hr, hval⟩
      · rintro ⟨r, hr, hval⟩
        rcases Finset.mem_union.mp hr with hr | hr
        · exact Or.inl ⟨r, hr, hval⟩
        · exact Or.inr ⟨r, hr, hval⟩

def appendOrStep (base : ℕ) (gs : List Gate) (acc : ℕ) (ws : List ℕ) : List Gate × ℕ :=
  match ws with
  | [] => (gs, acc)
  | w :: rest =>
    let newWire := base + gs.length
    appendOrStep base (gs ++ [⟨GateOp.or, [acc, w]⟩]) newWire rest

lemma appendOrStep_spec (base : ℕ) (gs : List Gate) (acc : ℕ) (ws : List ℕ)
    (hacc : acc < base + gs.length) (hws : ∀ w ∈ ws, w < base + gs.length) :
    let res := appendOrStep base gs acc ws
    gs.length ≤ res.1.length ∧
    res.2 < base + res.1.length ∧
    (∀ j < gs.length, res.1.getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩) ∧
    (∀ j, gs.length ≤ j → j < res.1.length →
      let g := res.1.getD j ⟨GateOp.or, []⟩
      g.op = GateOp.or ∧ g.inputs.length = 2 ∧
      (∀ i ∈ g.inputs, i < base + j) ∧
      (∀ lo, lo ≤ acc → (∀ w ∈ ws, lo ≤ w) → lo ≤ base + gs.length → ∀ i ∈ g.inputs, lo ≤ i)) ∧
    (∀ (x : List Bool), x.length = base →
      ((evalWires res.1 x).getD res.2 false = true ↔
        (evalWires gs x).getD acc false = true ∨ ∃ w ∈ ws, (evalWires gs x).getD w false = true)) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨le_refl _, hacc, fun j _ => rfl, fun j h1 h2 => by simp only [appendOrStep] at h2; omega,
      fun x _ => by simp [appendOrStep]⟩
  | cons w rest ih =>
    simp only [appendOrStep]
    set g0 : Gate := ⟨GateOp.or, [acc, w]⟩
    set gs1 := gs ++ [g0]
    set w0 := base + gs.length
    have hw_lt : w < base + gs.length := hws w (by simp)
    have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
    have hw0_lt : w0 < base + gs1.length := by rw [hgs1_len]; omega
    have hrest_lt : ∀ u ∈ rest, u < base + gs1.length := fun u hu => by
      have := hws u (by simp [hu]); rw [hgs1_len]; omega
    rcases ih gs1 w0 hw0_lt hrest_lt with ⟨hlen1, hout1, hpre1, hnew1, heval1⟩
    have hgs1_pre : ∀ j < gs.length, gs1.getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      exact getD_append_left_lt gs [g0] j _ hj
    have hgs1_last : gs1.getD gs.length ⟨GateOp.or, []⟩ = g0 := by
      simp [gs1, List.getD_eq_getElem?_getD]
    refine ⟨by omega, hout1, fun j hj => ?_, fun j hj1 hj2 => ?_, fun x hx => ?_⟩
    · rw [hpre1 j (by rw [hgs1_len]; omega), hgs1_pre j hj]
    · by_cases hjeq : j = gs.length
      · subst hjeq
        have hget : (appendOrStep base gs1 w0 rest).1.getD gs.length ⟨GateOp.or, []⟩ = g0 := by
          rw [hpre1 gs.length (by rw [hgs1_len]; omega), hgs1_last]
        rw [hget]
        refine ⟨rfl, rfl, fun i hi => ?_, fun lo hlo_acc hlo_ws _ i hi => ?_⟩
        · simp only [g0, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega
        · simp only [g0, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact hlo_acc
          · exact hlo_ws _ (by simp)
      · have hjge : gs1.length ≤ j := by rw [hgs1_len]; omega
        rcases hnew1 j hjge hj2 with ⟨hop, hl, hrb, hlo⟩
        refine ⟨hop, hl, hrb, fun lo hlo_acc hlo_ws hlo_base => ?_⟩
        exact hlo lo hlo_base (fun u hu => hlo_ws u (by simp [hu])) (by rw [hgs1_len]; omega)
    · rw [heval1 x hx]
      have hw0_eval : (evalWires gs1 x).getD w0 false = true ↔
          (evalWires gs x).getD acc false = true ∨ (evalWires gs x).getD w false = true := by
        rw [show w0 = x.length + gs.length by omega]
        rw [evalWires_getD_gate gs1 x gs.length (by rw [hgs1_len]; omega) (by
          rw [hgs1_last]; intro i hi
          simp only [g0, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega)]
        rw [hgs1_last]
        simp only [g0, List.map_cons, List.map_nil, eval_or2, Bool.or_eq_true]
        rw [evalWires_getD_prefix gs [g0] x acc (by omega),
            evalWires_getD_prefix gs [g0] x w (by omega)]
      rw [hw0_eval]
      have hrest_eq : ∀ u ∈ rest, (evalWires gs1 x).getD u false = (evalWires gs x).getD u false := by
        intro u hu
        exact evalWires_getD_prefix gs [g0] x u (by have := hws u (by simp [hu]); omega)
      constructor
      · rintro ((ha | hw) | ⟨u, hu, hvu⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨w, by simp, hw⟩
        · rw [hrest_eq u hu] at hvu
          exact Or.inr ⟨u, by simp [hu], hvu⟩
      · rintro (ha | ⟨u, hu, hvu⟩)
        · exact Or.inl (Or.inl ha)
        · simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact Or.inl (Or.inr hvu)
          · rw [← hrest_eq u hu] at hvu
            exact Or.inr ⟨u, hu, hvu⟩

def buildOrList (base : ℕ) (gs : List Gate) (ws : List ℕ) : List Gate × ℕ :=
  match ws with
  | [] => (gs, 0)
  | w :: rest => appendOrStep base gs w rest

lemma buildOrList_spec (base : ℕ) (gs : List Gate) (ws : List ℕ)
    (hne : ws ≠ []) (hws : ∀ w ∈ ws, w < base + gs.length) :
    let res := buildOrList base gs ws
    gs.length ≤ res.1.length ∧
    res.2 < base + res.1.length ∧
    (∀ j < gs.length, res.1.getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩) ∧
    (∀ j, gs.length ≤ j → j < res.1.length →
      let g := res.1.getD j ⟨GateOp.or, []⟩
      g.op = GateOp.or ∧ g.inputs.length = 2 ∧
      (∀ i ∈ g.inputs, i < base + j) ∧
      (∀ lo, (∀ w ∈ ws, lo ≤ w) → lo ≤ base + gs.length → ∀ i ∈ g.inputs, lo ≤ i)) ∧
    (∀ (x : List Bool), x.length = base →
      ((evalWires res.1 x).getD res.2 false = true ↔
        ∃ w ∈ ws, (evalWires gs x).getD w false = true)) := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons w rest =>
    simp only [buildOrList]
    rcases appendOrStep_spec base gs w rest (hws w (by simp)) (fun u hu => hws u (by simp [hu])) with
      ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun j hj1 hj2 => ?_, fun x hx => ?_⟩
    · rcases h4 j hj1 hj2 with ⟨hop, hl, hrb, hlo⟩
      exact ⟨hop, hl, hrb, fun lo hlo_ws hlo_base =>
        hlo lo (hlo_ws w (by simp)) (fun u hu => hlo_ws u (by simp [hu])) hlo_base⟩
    · rw [h5 x hx]
      simp

def buildBottomPairs (base : ℕ) : List (List ℕ × List ℕ) → List Gate × List (ℕ × ℕ)
  | [] => ([], [])
  | (ws1, ws2) :: rest =>
    let (gs0, ps0) := buildBottomPairs base rest
    let (gs1, w1) := buildOrList base gs0 ws1
    let (gs2, w2) := buildOrList base gs1 ws2
    (gs2, (w1, w2) :: ps0)

lemma buildBottomPairs_spec (base : ℕ) (pairs : List (List ℕ × List ℕ))
    (hne : ∀ pr ∈ pairs, pr.1 ≠ [] ∧ pr.2 ≠ [])
    (hlt : ∀ pr ∈ pairs, (∀ w ∈ pr.1, w < base) ∧ (∀ w ∈ pr.2, w < base)) :
    let res := buildBottomPairs base pairs
    res.2.length = pairs.length ∧
    (∀ j < res.1.length,
      let g := res.1.getD j ⟨GateOp.or, []⟩
      g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ i ∈ g.inputs, i < base + j) ∧
    (∀ idx, idx < pairs.length →
      let wpr := res.2.getD idx (0, 0)
      let pr := pairs.getD idx ([], [])
      wpr.1 < base + res.1.length ∧ wpr.2 < base + res.1.length ∧
      ∀ (x : List Bool), x.length = base →
        ((evalWires res.1 x).getD wpr.1 false = true ↔ ∃ w ∈ pr.1, x.getD w false = true) ∧
        ((evalWires res.1 x).getD wpr.2 false = true ↔ ∃ w ∈ pr.2, x.getD w false = true)) := by
  induction pairs with
  | nil =>
    refine ⟨rfl, fun j hj => by simp [buildBottomPairs] at hj, fun idx hidx => by simp at hidx⟩
  | cons pr rest ih =>
    rcases pr with ⟨ws1, ws2⟩
    rcases ih (fun p hp => hne p (by simp [hp])) (fun p hp => hlt p (by simp [hp])) with
      ⟨hlen0, hgates0, hidx0⟩
    simp only [buildBottomPairs]
    set gs0 := (buildBottomPairs base rest).1
    set ps0 := (buildBottomPairs base rest).2
    have hws1_ne : ws1 ≠ [] := (hne (ws1, ws2) (by simp)).1
    have hws2_ne : ws2 ≠ [] := (hne (ws1, ws2) (by simp)).2
    have hws1_lt : ∀ w ∈ ws1, w < base := (hlt (ws1, ws2) (by simp)).1
    have hws2_lt : ∀ w ∈ ws2, w < base := (hlt (ws1, ws2) (by simp)).2
    rcases buildOrList_spec base gs0 ws1 hws1_ne (fun w hw => by have := hws1_lt w hw; omega) with
      ⟨hlen1, hw1_lt, hpre1, hnew1, heval1⟩
    set gs1 := (buildOrList base gs0 ws1).1
    set w1 := (buildOrList base gs0 ws1).2
    rcases buildOrList_spec base gs1 ws2 hws2_ne (fun w hw => by have := hws2_lt w hw; omega) with
      ⟨hlen2, hw2_lt, hpre2, hnew2, heval2⟩
    set gs2 := (buildOrList base gs1 ws2).1
    set w2 := (buildOrList base gs1 ws2).2
    have hpre_gs0_gs2 : ∀ j < gs0.length, gs2.getD j ⟨GateOp.or, []⟩ = gs0.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      rw [hpre2 j (by omega), hpre1 j hj]
    have htake01 : gs1.take gs0.length = gs0 := by
      apply List.ext_getElem
      · rw [List.length_take_of_le hlen1]
      · intro j hj1 hj2
        have hj0 : j < gs0.length := by rw [List.length_take_of_le hlen1] at hj1; exact hj1
        have h := hpre1 j hj0
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0,
          List.getElem?_eq_getElem (lt_of_lt_of_le hj0 hlen1), Option.getD_some] at h
        simpa [List.getElem_take] using h
    have htake12 : gs2.take gs1.length = gs1 := by
      apply List.ext_getElem
      · rw [List.length_take_of_le hlen2]
      · intro j hj1 hj2
        have hj1' : j < gs1.length := by rw [List.length_take_of_le hlen2] at hj1; exact hj1
        have h := hpre2 j hj1'
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1',
          List.getElem?_eq_getElem (lt_of_lt_of_le hj1' hlen2), Option.getD_some] at h
        simpa [List.getElem_take] using h
    have hev_pre12 : ∀ (x : List Bool) (u : ℕ), x.length = base → u < base + gs1.length →
        (evalWires gs2 x).getD u false = (evalWires gs1 x).getD u false := by
      intro x u hx hu
      have hsp : gs2 = gs1 ++ gs2.drop gs1.length := by
        have h := (List.take_append_drop gs1.length gs2).symm
        rwa [htake12] at h
      rw [hsp]
      exact evalWires_getD_prefix gs1 _ x u (by omega)
    have hev_pre01 : ∀ (x : List Bool) (u : ℕ), x.length = base → u < base + gs0.length →
        (evalWires gs1 x).getD u false = (evalWires gs0 x).getD u false := by
      intro x u hx hu
      have hsp : gs1 = gs0 ++ gs1.drop gs0.length := by
        have h := (List.take_append_drop gs0.length gs1).symm
        rwa [htake01] at h
      rw [hsp]
      exact evalWires_getD_prefix gs0 _ x u (by omega)
    refine ⟨by simp [hlen0], fun j hj => ?_, fun idx hidx => ?_⟩
    · by_cases h0 : j < gs0.length
      · rw [hpre_gs0_gs2 j h0]; exact hgates0 j h0
      · by_cases h1 : j < gs1.length
        · rw [hpre2 j h1]
          rcases hnew1 j (by omega) h1 with ⟨hop, hl, hrb, _⟩
          exact ⟨hop, hl, hrb⟩
        · rcases hnew2 j (by omega) hj with ⟨hop, hl, hrb, _⟩
          exact ⟨hop, hl, hrb⟩
    · cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨by omega, hw2_lt, fun x hx => ⟨?_, ?_⟩⟩
        · rw [hev_pre12 x w1 hx hw1_lt, heval1 x hx]
          constructor
          · rintro ⟨w, hw, hvw⟩
            rw [evalWires_getD_input gs0 x w (by have := hws1_lt w hw; omega)] at hvw
            exact ⟨w, hw, hvw⟩
          · rintro ⟨w, hw, hvw⟩
            refine ⟨w, hw, ?_⟩
            rw [evalWires_getD_input gs0 x w (by have := hws1_lt w hw; omega)]
            exact hvw
        · rw [heval2 x hx]
          constructor
          · rintro ⟨w, hw, hvw⟩
            rw [evalWires_getD_input gs1 x w (by have := hws2_lt w hw; omega)] at hvw
            exact ⟨w, hw, hvw⟩
          · rintro ⟨w, hw, hvw⟩
            refine ⟨w, hw, ?_⟩
            rw [evalWires_getD_input gs1 x w (by have := hws2_lt w hw; omega)]
            exact hvw
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hidx; omega
        rcases hidx0 k hk with ⟨hw1_0, hw2_0, hev0⟩
        refine ⟨by omega, by omega, fun x hx => ?_⟩
        rw [hev_pre12 x _ hx (by omega), hev_pre01 x _ hx hw1_0,
            hev_pre12 x _ hx (by omega), hev_pre01 x _ hx hw2_0]
        exact hev0 x hx

lemma main : (let layer := fun (m n k : Nat) (P Z : Finset (Fin m × Fin n)) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    m+n+p ≤ C.output ∧ C.output < m+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < m+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, m+n+p ≤ w)) ∧
    (∀ e ∈ P, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = true) ∧
    ∀ e ∈ Z, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = false
∀ (m n t k : Nat) (E : Finset (Fin m × Fin n)), 2 ≤ t → E.Nonempty →
  let U := (Finset.univ : Finset (Fin (t*m) × Fin (t*n)))
  let B := U.filter (fun ij =>
    let r : Fin t × Fin m := finProdFinEquiv.symm ij.1
    let c : Fin t × Fin n := finProdFinEquiv.symm ij.2
    r.1 = c.1 ∧ (r.2,c.2) ∈ E)
  layer (t*m) (t*n) k B (U \ B) ↔
    ∃ (b : Nat) (R : Fin b → Finset (Fin m)) (S : Fin b → Finset (Fin n)),
      t*b ≤ 2*k ∧ ∀ i j, (i,j) ∈ E ↔ ∃ h, i ∈ R h ∧ j ∈ S h) := by
  dsimp only
  intro m n t k E ht hE
  set M := t * m
  set N := t * n
  set U : Finset (Fin M × Fin N) := Finset.univ
  set B : Finset (Fin M × Fin N) := U.filter (fun ij =>
    (finProdFinEquiv.symm ij.1).1 = (finProdFinEquiv.symm ij.2).1 ∧
    ((finProdFinEquiv.symm ij.1).2, (finProdFinEquiv.symm ij.2).2) ∈ E)
  have hB_mem : ∀ (u : Fin M) (v : Fin N), (u, v) ∈ B ↔
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 ∧
      ((finProdFinEquiv.symm u).2, (finProdFinEquiv.symm v).2) ∈ E := by
    intro u v
    simp [B, U]
  rcases hE with ⟨⟨i0, j0⟩, hE0⟩
  constructor
  · rintro ⟨C, p, q, hq_pos, hq_le, hpq_le, hout_ge, hout_lt, hrb, hgates, hP, hZ⟩
    have hbot : ∀ j < p, (gateAt C j).inputs.length = 2 ∧ (gateAt C j).op = GateOp.or := by
      intro j hj
      rcases hgates j (lt_of_lt_of_le hj (by omega)) with ⟨hl, hif⟩
      simp only [hj, ↓reduceIte] at hif
      exact ⟨hl, hif⟩
    have htop : ∀ j, p + q ≤ j → j < C.size →
        (gateAt C j).inputs.length = 2 ∧ (gateAt C j).op = GateOp.or ∧
        ∀ w ∈ (gateAt C j).inputs, M + N + p ≤ w := by
      intro j hj1 hj2
      rcases hgates j hj2 with ⟨hl, hif⟩
      have h1 : ¬ (j < p) := by omega
      have h2 : ¬ (j < p + q) := by omega
      simp only [h1, h2, ↓reduceIte] at hif
      exact ⟨hl, hif.1, hif.2⟩
    have hbotSpec := bottom_or_spec (M := M) (N := N) (by omega) hrb hbot
    have htopSpec := top_or_spec (M := M) (N := N) hpq_le hrb htop
    rcases htopSpec (C.output - (M + N)) (by omega) (by omega) with ⟨Aout, hAout⟩
    have hout_eq : M + N + (C.output - (M + N)) = C.output := by omega
    have hEval : ∀ (u : Fin M) (v : Fin N),
        (u, v) ∈ B ↔ ∃ r ∈ Aout, (C.wires (oneEach u v)).getD (M + N + p + r.val) false = true := by
      intro u v
      have h1 : C.eval (oneEach u v) = true ↔ (u, v) ∈ B := by
        by_cases h : (u, v) ∈ B
        · simp [h, hP (u, v) h]
        · have hz : (u, v) ∈ U \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
          simp [h, hZ (u, v) hz]
      rw [← h1]
      unfold Circuit.eval
      rw [← hout_eq]
      exact hAout u v
    have hAndRect : ∀ r : Fin q,
        ∃ (X1 X2 : Finset (Fin M)) (Y1 Y2 : Finset (Fin N)),
          r ∈ Aout →
          (∀ u v, (C.wires (oneEach u v)).getD (M + N + p + r.val) false = true ↔
            (u ∈ X1 ∧ v ∈ Y1) ∨ (u ∈ X2 ∧ v ∈ Y2)) ∧
          (∀ u ∈ X1, ∀ v ∈ Y1, (u, v) ∈ B) ∧
          (∀ u ∈ X2, ∀ v ∈ Y2, (u, v) ∈ B) := by
      intro r
      have hjC : p + r.val < C.size := by omega
      rcases hgates (p + r.val) hjC with ⟨hlen, hif⟩
      have h1 : ¬ (p + r.val < p) := by omega
      have h2 : p + r.val < p + q := by omega
      simp only [h1, h2, ↓reduceIte] at hif
      rcases hif with ⟨hop, hltp⟩
      rcases list_len2 hlen with ⟨a, b, hab⟩
      have ha_lt : a < M + N + p := hltp a (by rw [hab]; simp)
      have hb_lt : b < M + N + p := hltp b (by rw [hab]; simp)
      rcases hbotSpec a ha_lt with ⟨La, Ra, hLa⟩
      rcases hbotSpec b hb_lt with ⟨Lb, Rb, hLb⟩
      refine ⟨La, Lb, Rb, Ra, fun hr => ?_⟩
      have hgate_eval : ∀ (u : Fin M) (v : Fin N),
          (C.wires (oneEach u v)).getD (M + N + p + r.val) false = true ↔
            (u ∈ La ∨ v ∈ Ra) ∧ (u ∈ Lb ∨ v ∈ Rb) := by
        intro u v
        have hidx : M + N + p + r.val = (oneEach u v).length + (p + r.val) := by
          rw [oneEach_length]; omega
        rw [hidx, circuit_wires_eq]
        rw [evalWires_getD_gate C.gates (oneEach u v) (p + r.val) hjC (by
          rw [oneEach_length]; exact fun i hi => hrb (p + r.val) hjC i hi)]
        change (gateAt C (p + r.val)).op.eval
          ((gateAt C (p + r.val)).inputs.map fun i => (C.wires (oneEach u v)).getD i false) = true ↔ _
        rw [hop, hab]
        simp only [List.map_cons, List.map_nil, eval_and2, Bool.and_eq_true, hLa u v, hLb u v]
      have hsound : ∀ u v, (u ∈ La ∨ v ∈ Ra) ∧ (u ∈ Lb ∨ v ∈ Rb) → (u, v) ∈ B := by
        intro u v h
        exact (hEval u v).mpr ⟨r, hr, (hgate_eval u v).mpr h⟩
      have hdisjL : ∀ u, ¬ (u ∈ La ∧ u ∈ Lb) := by
        intro u ⟨hu1, hu2⟩
        let ca := (finProdFinEquiv.symm u).1
        let c' : Fin t := ⟨(ca.val + 1) % t, Nat.mod_lt _ (by omega)⟩
        have hcne : ca ≠ c' := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [c'] at hv
          have hlt := ca.isLt
          by_cases hlast : ca.val + 1 < t
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have heq : ca.val + 1 = t := by omega
            rw [heq, Nat.mod_self] at hv; omega
        let v0 : Fin N := finProdFinEquiv (c', j0)
        have hmemB : (u, v0) ∈ B := hsound u v0 ⟨Or.inl hu1, Or.inl hu2⟩
        have hceq := ((hB_mem u v0).mp hmemB).1
        simp only [v0, Equiv.symm_apply_apply] at hceq
        exact hcne hceq
      have hdisjR : ∀ v, ¬ (v ∈ Ra ∧ v ∈ Rb) := by
        intro v ⟨hv1, hv2⟩
        let cb := (finProdFinEquiv.symm v).1
        let c' : Fin t := ⟨(cb.val + 1) % t, Nat.mod_lt _ (by omega)⟩
        have hcne : c' ≠ cb := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [c'] at hv
          have hlt := cb.isLt
          by_cases hlast : cb.val + 1 < t
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have heq : cb.val + 1 = t := by omega
            rw [heq, Nat.mod_self] at hv; omega
        let u0 : Fin M := finProdFinEquiv (c', i0)
        have hmemB : (u0, v) ∈ B := hsound u0 v ⟨Or.inr hv1, Or.inr hv2⟩
        have hceq := ((hB_mem u0 v).mp hmemB).1
        simp only [u0, Equiv.symm_apply_apply] at hceq
        exact hcne hceq
      refine ⟨fun u v => ?_, fun u hu v hv => hsound u v ⟨Or.inl hu, Or.inr hv⟩,
              fun u hu v hv => hsound u v ⟨Or.inr hv, Or.inl hu⟩⟩
      rw [hgate_eval u v]
      constructor
      · rintro ⟨hu | hv, hu' | hv'⟩
        · exact (hdisjL u ⟨hu, hu'⟩).elim
        · exact Or.inl ⟨hu, hv'⟩
        · exact Or.inr ⟨hu', hv⟩
        · exact (hdisjR v ⟨hv, hv'⟩).elim
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact ⟨Or.inl hu, Or.inr hv⟩
        · exact ⟨Or.inr hv, Or.inl hu⟩
    classical
    choose X1 X2 Y1 Y2 hRectSpec using hAndRect
    let rectX : Fin (2 * q) → Finset (Fin M) := fun idx =>
      if h : idx.val < q then
        if ⟨idx.val, h⟩ ∈ Aout then X1 ⟨idx.val, h⟩ else ∅
      else
        if ⟨idx.val - q, by omega⟩ ∈ Aout then X2 ⟨idx.val - q, by omega⟩ else ∅
    let rectY : Fin (2 * q) → Finset (Fin N) := fun idx =>
      if h : idx.val < q then
        if ⟨idx.val, h⟩ ∈ Aout then Y1 ⟨idx.val, h⟩ else ∅
      else
        if ⟨idx.val - q, by omega⟩ ∈ Aout then Y2 ⟨idx.val - q, by omega⟩ else ∅
    have hrect_sub : ∀ idx : Fin (2 * q), ∀ u ∈ rectX idx, ∀ v ∈ rectY idx, (u, v) ∈ B := by
      intro idx u hu v hv
      simp only [rectX, rectY] at hu hv
      split_ifs at hu hv with h1 h2 h3
      · exact (hRectSpec ⟨idx.val, h1⟩ h2).2.1 u hu v hv
      · simp at hu
      · exact (hRectSpec ⟨idx.val - q, by omega⟩ h3).2.2 u hu v hv
      · simp at hu
    have hrect_cover : ∀ u v, (u, v) ∈ B ↔ ∃ idx : Fin (2 * q), u ∈ rectX idx ∧ v ∈ rectY idx := by
      intro u v
      constructor
      · intro hB
        rcases (hEval u v).mp hB with ⟨r, hr, hval⟩
        rcases (hRectSpec r hr).1 u v |>.mp hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨⟨r.val, by omega⟩, ?_, ?_⟩
          · simp [rectX, r.isLt, hr, hu]
          · simp [rectY, r.isLt, hr, hv]
        · refine ⟨⟨q + r.val, by omega⟩, ?_, ?_⟩
          · have hnl : ¬ (q + r.val < q) := by omega
            have hsub : q + r.val - q = r.val := by omega
            simp [rectX, hnl, hsub, hr, hu]
          · have hnl : ¬ (q + r.val < q) := by omega
            have hsub : q + r.val - q = r.val := by omega
            simp [rectY, hnl, hsub, hr, hv]
      · rintro ⟨idx, hu, hv⟩
        exact hrect_sub idx u hu v hv
    let copyIdx : Fin t → Finset (Fin (2 * q)) := fun c =>
      Finset.univ.filter fun idx =>
        (∃ i : Fin m, finProdFinEquiv (c, i) ∈ rectX idx) ∧ (rectY idx).Nonempty
    have hcopy_disj : ∀ c1 c2 : Fin t, c1 ≠ c2 → Disjoint (copyIdx c1) (copyIdx c2) := by
      intro c1 c2 hne
      rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [copyIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨⟨i1, hi1⟩, ⟨v0, hv0⟩⟩
      rcases h2 with ⟨⟨i2, hi2⟩, _⟩
      have hb1 := (hB_mem _ _).mp (hrect_sub idx _ hi1 v0 hv0)
      have hb2 := (hB_mem _ _).mp (hrect_sub idx _ hi2 v0 hv0)
      simp only [Equiv.symm_apply_apply] at hb1 hb2
      exact hne (hb1.1.trans hb2.1.symm)
    have hsum_le : ∑ c : Fin t, (copyIdx c).card ≤ 2 * k := by
      have hcard_eq : (Finset.univ.biUnion copyIdx).card = ∑ c : Fin t, (copyIdx c).card :=
        Finset.card_biUnion fun c1 _ c2 _ hne => hcopy_disj c1 c2 hne
      rw [← hcard_eq]
      calc (Finset.univ.biUnion copyIdx).card
          ≤ (Finset.univ : Finset (Fin (2 * q))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * q := by simp
        _ ≤ 2 * k := by omega
    have hnonempty_t : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ (fun c : Fin t => (copyIdx c).card) hnonempty_t with
      ⟨c0, _, hc0_min⟩
    have htb : t * (copyIdx c0).card ≤ 2 * k := by
      have h1 : t * (copyIdx c0).card = ∑ _c : Fin t, (copyIdx c0).card := by
        simp [Finset.sum_const]
      have h2 : ∑ _c : Fin t, (copyIdx c0).card ≤ ∑ c : Fin t, (copyIdx c).card :=
        Finset.sum_le_sum fun c hc => hc0_min c hc
      omega
    let b := (copyIdx c0).card
    let e : Fin b ≃ { idx : Fin (2 * q) // idx ∈ copyIdx c0 } := (copyIdx c0).equivFin.symm
    let R : Fin b → Finset (Fin m) := fun h =>
      Finset.univ.filter fun i => finProdFinEquiv (c0, i) ∈ rectX (e h).val
    let S : Fin b → Finset (Fin n) := fun h =>
      Finset.univ.filter fun j => finProdFinEquiv (c0, j) ∈ rectY (e h).val
    refine ⟨b, R, S, htb, fun i j => ?_⟩
    constructor
    · intro hij
      have hmemB : (finProdFinEquiv (c0, i), finProdFinEquiv (c0, j)) ∈ B := by
        rw [hB_mem]
        simp [hij]
      rcases (hrect_cover _ _).mp hmemB with ⟨idx, hx, hy⟩
      have hidx_mem : idx ∈ copyIdx c0 := by
        simp only [copyIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨i, hx⟩, ⟨finProdFinEquiv (c0, j), hy⟩⟩
      let h : Fin b := e.symm ⟨idx, hidx_mem⟩
      refine ⟨h, ?_, ?_⟩
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, h, Equiv.apply_symm_apply]
        exact hx
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h, Equiv.apply_symm_apply]
        exact hy
    · rintro ⟨h, hi, hj⟩
      simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hmemB := hrect_sub (e h).val _ hi _ hj
      have hmem := (hB_mem _ _).mp hmemB
      simpa using hmem.2
  · rintro ⟨b, R, S, htb, hcov⟩
    classical
    let H : Finset (Fin b) := Finset.univ.filter fun h => (R h).Nonempty ∧ (S h).Nonempty
    have hH_nonempty : H.Nonempty := by
      rcases (hcov i0 j0).mp hE0 with ⟨h0, hi0, hj0⟩
      exact ⟨h0, by simp [H]; exact ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩⟩
    let b' := H.card
    have hb'_pos : 0 < b' := Finset.card_pos.mpr hH_nonempty
    have hb'_le : b' ≤ b := by
      calc H.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = b := by simp
    let eH : Fin b' ≃ { h : Fin b // h ∈ H } := H.equivFin.symm
    let R' : Fin b' → Finset (Fin m) := fun h => R (eH h).val
    let S' : Fin b' → Finset (Fin n) := fun h => S (eH h).val
    have hR'_ne : ∀ h : Fin b', (R' h).Nonempty := fun h => by
      have hm := (eH h).property
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.1
    have hS'_ne : ∀ h : Fin b', (S' h).Nonempty := fun h => by
      have hm := (eH h).property
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.2
    have hcov' : ∀ i j, (i, j) ∈ E ↔ ∃ h : Fin b', i ∈ R' h ∧ j ∈ S' h := by
      intro i j
      rw [hcov i j]
      constructor
      · rintro ⟨h, hi, hj⟩
        have hm : h ∈ H := by simp [H]; exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        refine ⟨eH.symm ⟨h, hm⟩, ?_, ?_⟩
        · simp [R', hi]
        · simp [S', hj]
      · rintro ⟨h, hi, hj⟩
        exact ⟨(eH h).val, hi, hj⟩
    let Nrect := t * b'
    have hNrect_ge2 : 2 ≤ Nrect := by
      have : 2 * 1 ≤ t * b' := Nat.mul_le_mul ht hb'_pos
      omega
    have hNrect_le : Nrect ≤ 2 * k := by
      have : t * b' ≤ t * b := Nat.mul_le_mul_left t hb'_le
      omega
    let copyOf : Fin Nrect → Fin t := fun idx => ⟨idx.val % t, Nat.mod_lt _ (by omega)⟩
    let rectOf : Fin Nrect → Fin b' := fun idx => ⟨idx.val / t, Nat.div_lt_of_lt_mul idx.isLt⟩
    let leftList : Fin Nrect → List ℕ := fun idx =>
      ((R' (rectOf idx)).image (fun i => (finProdFinEquiv (copyOf idx, i)).val)).toList
    let rightList : Fin Nrect → List ℕ := fun idx =>
      ((S' (rectOf idx)).image (fun j => M + (finProdFinEquiv (copyOf idx, j)).val)).toList
    have hleft_ne : ∀ idx, leftList idx ≠ [] := by
      intro idx
      rcases hR'_ne (rectOf idx) with ⟨i, hi⟩
      intro hemp
      have hmem : (finProdFinEquiv (copyOf idx, i)).val ∈ leftList idx := by
        simp only [leftList, Finset.mem_toList, Finset.mem_image]
        exact ⟨i, hi, rfl⟩
      rw [hemp] at hmem; cases hmem
    have hright_ne : ∀ idx, rightList idx ≠ [] := by
      intro idx
      rcases hS'_ne (rectOf idx) with ⟨j, hj⟩
      intro hemp
      have hmem : M + (finProdFinEquiv (copyOf idx, j)).val ∈ rightList idx := by
        simp only [rightList, Finset.mem_toList, Finset.mem_image]
        exact ⟨j, hj, rfl⟩
      rw [hemp] at hmem; cases hmem
    have hleft_lt : ∀ idx, ∀ w ∈ leftList idx, w < M := by
      intro idx w hw
      simp only [leftList, Finset.mem_toList, Finset.mem_image] at hw
      rcases hw with ⟨i, _, rfl⟩
      exact (finProdFinEquiv (copyOf idx, i)).isLt
    have hright_lt : ∀ idx, ∀ w ∈ rightList idx, M ≤ w ∧ w < M + N := by
      intro idx w hw
      simp only [rightList, Finset.mem_toList, Finset.mem_image] at hw
      rcases hw with ⟨j, _, rfl⟩
      exact ⟨Nat.le_add_right _ _, by have := (finProdFinEquiv (copyOf idx, j)).isLt; omega⟩
    have hleft_eval : ∀ (idx : Fin Nrect) (u : Fin M) (v : Fin N),
        (∃ w ∈ leftList idx, (oneEach u v).getD w false = true) ↔
          (finProdFinEquiv.symm u).1 = copyOf idx ∧ (finProdFinEquiv.symm u).2 ∈ R' (rectOf idx) := by
      intro idx u v
      constructor
      · rintro ⟨w, hw, hval⟩
        have hwM := hleft_lt idx w hw
        rw [oneEach_getD_left u v w hwM, decide_eq_true_eq] at hval
        simp only [leftList, Finset.mem_toList, Finset.mem_image] at hw
        rcases hw with ⟨i, hi, hw_eq⟩
        have hu : u = finProdFinEquiv (copyOf idx, i) := by
          rw [← hval]; apply Fin.ext; exact hw_eq.symm
        rw [hu, Equiv.symm_apply_apply]
        exact ⟨rfl, hi⟩
      · rintro ⟨hc, hi⟩
        refine ⟨u.val, ?_, ?_⟩
        · simp only [leftList, Finset.mem_toList, Finset.mem_image]
          refine ⟨(finProdFinEquiv.symm u).2, hi, ?_⟩
          rw [← hc, Equiv.apply_symm_apply]
        · rw [oneEach_getD_left u v u.val u.isLt, decide_eq_true_eq]
    have hright_eval : ∀ (idx : Fin Nrect) (u : Fin M) (v : Fin N),
        (∃ w ∈ rightList idx, (oneEach u v).getD w false = true) ↔
          (finProdFinEquiv.symm v).1 = copyOf idx ∧ (finProdFinEquiv.symm v).2 ∈ S' (rectOf idx) := by
      intro idx u v
      constructor
      · rintro ⟨w, hw, hval⟩
        rcases hright_lt idx w hw with ⟨hw1, hw2⟩
        rw [oneEach_getD_right u v w hw1 hw2, decide_eq_true_eq] at hval
        simp only [rightList, Finset.mem_toList, Finset.mem_image] at hw
        rcases hw with ⟨j, hj, hw_eq⟩
        have hv : v = finProdFinEquiv (copyOf idx, j) := by
          rw [← hval]; apply Fin.ext; dsimp only; omega
        rw [hv, Equiv.symm_apply_apply]
        exact ⟨rfl, hj⟩
      · rintro ⟨hc, hj⟩
        refine ⟨M + v.val, ?_, ?_⟩
        · simp only [rightList, Finset.mem_toList, Finset.mem_image]
          refine ⟨(finProdFinEquiv.symm v).2, hj, ?_⟩
          rw [← hc, Equiv.apply_symm_apply]
        · rw [oneEach_getD_right u v (M + v.val) (Nat.le_add_right _ _) (by omega), decide_eq_true_eq]
          apply Fin.ext; dsimp only; omega
    let q := (Nrect + 1) / 2
    have hq_pos : 0 < q := by omega
    have hq_le : q ≤ k := by omega
    let pairLists : List (List ℕ × List ℕ) :=
      (List.finRange q).map fun s =>
        if h2 : 2 * s.val + 1 < Nrect then
          (leftList ⟨2 * s.val, by omega⟩ ++ rightList ⟨2 * s.val + 1, h2⟩,
           leftList ⟨2 * s.val + 1, h2⟩ ++ rightList ⟨2 * s.val, by omega⟩)
        else
          (leftList ⟨2 * s.val, by omega⟩, rightList ⟨2 * s.val, by omega⟩)
    have hpair_len : pairLists.length = q := by simp [pairLists]
    have hpair_ne : ∀ pr ∈ pairLists, pr.1 ≠ [] ∧ pr.2 ≠ [] := by
      intro pr hpr
      simp only [pairLists, List.mem_map, List.mem_finRange, true_and] at hpr
      rcases hpr with ⟨s, rfl⟩
      split_ifs with h2
      · exact ⟨fun h => hleft_ne _ (List.append_eq_nil_iff.mp h).1,
               fun h => hleft_ne _ (List.append_eq_nil_iff.mp h).1⟩
      · exact ⟨hleft_ne _, hright_ne _⟩
    have hpair_lt : ∀ pr ∈ pairLists, (∀ w ∈ pr.1, w < M + N) ∧ (∀ w ∈ pr.2, w < M + N) := by
      intro pr hpr
      simp only [pairLists, List.mem_map, List.mem_finRange, true_and] at hpr
      rcases hpr with ⟨s, rfl⟩
      split_ifs with h2
      · refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases List.mem_append.mp hw with hw | hw
          · have := hleft_lt _ w hw; omega
          · exact (hright_lt _ w hw).2
        · rcases List.mem_append.mp hw with hw | hw
          · have := hleft_lt _ w hw; omega
          · exact (hright_lt _ w hw).2
      · exact ⟨fun w hw => by have := hleft_lt _ w hw; omega,
               fun w hw => (hright_lt _ w hw).2⟩
    rcases buildBottomPairs_spec (M + N) pairLists hpair_ne hpair_lt with
      ⟨hwps_len, hbot_gates, hbot_idx⟩
    set gsBot := (buildBottomPairs (M + N) pairLists).1
    set wps := (buildBottomPairs (M + N) pairLists).2
    set p := gsBot.length
    let gsAnd : List Gate := (List.finRange q).map fun s =>
      let wpr := wps.getD s.val (0, 0)
      ⟨GateOp.and, [wpr.1, wpr.2]⟩
    have hgsAnd_len : gsAnd.length = q := by simp [gsAnd]
    let andWires : List ℕ := (List.finRange q).map fun s => M + N + p + s.val
    have handWires_ne : andWires ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp [andWires] at hlen
      omega
    have handWires_lt : ∀ w ∈ andWires, w < (M + N) + (gsBot ++ gsAnd).length := by
      intro w hw
      simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
      rcases hw with ⟨s, rfl⟩
      simp [p, hgsAnd_len]; omega
    rcases buildOrList_spec (M + N) (gsBot ++ gsAnd) andWires handWires_ne handWires_lt with
      ⟨htop_len, hout_lt, htop_pre, htop_new, htop_eval⟩
    set gsAll := (buildOrList (M + N) (gsBot ++ gsAnd) andWires).1
    set outW := (buildOrList (M + N) (gsBot ++ gsAnd) andWires).2
    have hout_ge : M + N + p ≤ outW := by
      have hmem : ∀ w ∈ andWires, M + N + p ≤ w := by
        intro w hw
        simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
        rcases hw with ⟨s, rfl⟩; omega
      cases hq1 : andWires with
      | nil => exact (handWires_ne hq1).elim
      | cons w0 rest =>
        have hw0_ge : M + N + p ≤ w0 := hmem w0 (by rw [hq1]; simp)
        have hstep_ge : ∀ (gs : List Gate) (acc : ℕ) (ws : List ℕ),
            M + N + p ≤ acc → M + N + p ≤ M + N + gs.length →
            M + N + p ≤ (appendOrStep (M + N) gs acc ws).2 := by
          intro gs acc ws
          induction ws generalizing gs acc with
          | nil => intro ha _; exact ha
          | cons w r ih =>
            intro _ hgs
            simp only [appendOrStep]
            exact ih _ _ hgs (by simp; omega)
        change M + N + p ≤ (buildOrList (M + N) (gsBot ++ gsAnd) andWires).2
        rw [hq1]
        exact hstep_ge (gsBot ++ gsAnd) w0 rest hw0_ge (by simp [p])
    let C : Circuit := ⟨gsAll, outW⟩
    have hCsize : p + q ≤ C.size := by
      change p + q ≤ gsAll.length
      have : (gsBot ++ gsAnd).length = p + q := by simp [p, hgsAnd_len]
      omega
    have hget_bot : ∀ j < p, gateAt C j = gsBot.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      unfold gateAt; dsimp only [C]
      rw [htop_pre j (by simp [hgsAnd_len]; omega)]
      exact getD_append_left_lt gsBot gsAnd j _ hj
    have hget_and : ∀ s : Fin q,
        gateAt C (p + s.val) = ⟨GateOp.and, [(wps.getD s.val (0, 0)).1, (wps.getD s.val (0, 0)).2]⟩ := by
      intro s
      unfold gateAt; dsimp only [C]
      rw [htop_pre (p + s.val) (by simp [p, hgsAnd_len])]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [p])]
      simp [p, gsAnd, s.isLt]
    have hgates_all : ∀ j < C.size,
        let g := gateAt C j
        g.inputs.length = 2 ∧
        (if j < p then g.op = GateOp.or
         else if j < p + q then g.op = GateOp.and ∧ ∀ w ∈ g.inputs, w < M + N + p
         else g.op = GateOp.or ∧ ∀ w ∈ g.inputs, M + N + p ≤ w) := by
      intro j hj
      by_cases h1 : j < p
      · simp only [h1, ↓reduceIte, hget_bot j h1]
        rcases hbot_gates j h1 with ⟨hop, hlen, _⟩
        exact ⟨hlen, hop⟩
      · by_cases h2 : j < p + q
        · simp only [h1, h2, ↓reduceIte]
          let s : Fin q := ⟨j - p, by omega⟩
          have hjeq : j = p + s.val := by dsimp only [s]; omega
          rw [hjeq, hget_and s]
          refine ⟨rfl, rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hbot_idx s.val (by rw [hpair_len]; exact s.isLt) with ⟨hw1, hw2, _⟩
          rcases hw with rfl | rfl
          · exact hw1
          · exact hw2
        · simp only [h1, h2, ↓reduceIte]
          have hjge : (gsBot ++ gsAnd).length ≤ j := by simp [hgsAnd_len]; omega
          rcases htop_new j hjge hj with ⟨hop, hlen, _, hlo⟩
          refine ⟨hlen, hop, ?_⟩
          apply hlo (M + N + p)
          · intro w hw
            simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
            rcases hw with ⟨s, rfl⟩; omega
          · simp [p]
    have hrb_all : ReadsBack (M + N) C := by
      intro j hj w hw
      by_cases h1 : j < p
      · rw [hget_bot j h1] at hw
        exact (hbot_gates j h1).2.2 w hw
      · by_cases h2 : j < p + q
        · let s : Fin q := ⟨j - p, by omega⟩
          have hjeq : j = p + s.val := by dsimp only [s]; omega
          rw [hjeq, hget_and s] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hbot_idx s.val (by rw [hpair_len]; exact s.isLt) with ⟨hw1, hw2, _⟩
          rcases hw with rfl | rfl <;> omega
        · have hjge : (gsBot ++ gsAnd).length ≤ j := by simp [hgsAnd_len]; omega
          exact (htop_new j hjge hj).2.2.1 w hw
    have heval_C : ∀ (u : Fin M) (v : Fin N), C.eval (oneEach u v) = true ↔ (u, v) ∈ B := by
      intro u v
      unfold Circuit.eval; dsimp only [C]
      rw [circuit_wires_eq, htop_eval (oneEach u v) (oneEach_length u v)]
      have hand_eval : ∀ s : Fin q,
          (evalWires (gsBot ++ gsAnd) (oneEach u v)).getD (M + N + p + s.val) false = true ↔
            (∃ idx : Fin Nrect, (idx.val = 2 * s.val ∨ idx.val = 2 * s.val + 1) ∧
              (finProdFinEquiv.symm u).1 = copyOf idx ∧ (finProdFinEquiv.symm u).2 ∈ R' (rectOf idx) ∧
              (finProdFinEquiv.symm v).1 = copyOf idx ∧ (finProdFinEquiv.symm v).2 ∈ S' (rectOf idx)) := by
        intro s
        have hidx : M + N + p + s.val = (oneEach u v).length + (p + s.val) := by
          rw [oneEach_length]; omega
        rw [hidx, evalWires_getD_gate (gsBot ++ gsAnd) (oneEach u v) (p + s.val)
          (by simp [p, hgsAnd_len]) (by
            rw [oneEach_length]
            have hge := hrb_all (p + s.val) (by have := s.isLt; change p + s.val < C.size; omega)
            intro i hi
            have hteq : (gsBot ++ gsAnd).getD (p + s.val) ⟨GateOp.or, []⟩ = gateAt C (p + s.val) := by
              unfold gateAt; dsimp only [C]
              exact (htop_pre (p + s.val) (by simp [p, hgsAnd_len])).symm
            rw [hteq] at hi
            exact hge i hi)]
        have hget_s : (gsBot ++ gsAnd).getD (p + s.val) ⟨GateOp.or, []⟩ =
            ⟨GateOp.and, [(wps.getD s.val (0, 0)).1, (wps.getD s.val (0, 0)).2]⟩ := by
          have hteq : (gsBot ++ gsAnd).getD (p + s.val) ⟨GateOp.or, []⟩ = gateAt C (p + s.val) := by
            unfold gateAt; dsimp only [C]
            exact (htop_pre (p + s.val) (by simp [p, hgsAnd_len])).symm
          rw [hteq, hget_and s]
        rw [hget_s]
        simp only [List.map_cons, List.map_nil, eval_and2, Bool.and_eq_true]
        rcases hbot_idx s.val (by rw [hpair_len]; exact s.isLt) with ⟨hw1, hw2, hev_s⟩
        rw [evalWires_getD_prefix gsBot gsAnd (oneEach u v) _ (by rw [oneEach_length]; exact hw1),
            evalWires_getD_prefix gsBot gsAnd (oneEach u v) _ (by rw [oneEach_length]; exact hw2)]
        rcases hev_s (oneEach u v) (oneEach_length u v) with ⟨hev1, hev2⟩
        rw [hev1, hev2]
        have hpr_eq : pairLists.getD s.val ([], []) =
            (if h2 : 2 * s.val + 1 < Nrect then
              (leftList ⟨2 * s.val, by omega⟩ ++ rightList ⟨2 * s.val + 1, h2⟩,
               leftList ⟨2 * s.val + 1, h2⟩ ++ rightList ⟨2 * s.val, by omega⟩)
             else
              (leftList ⟨2 * s.val, by omega⟩, rightList ⟨2 * s.val, by omega⟩)) := by
          simp [pairLists, List.getD_eq_getElem?_getD, s.isLt]
        rw [hpr_eq]
        split_ifs with h2
        · dsimp only
          have hmemA : (∃ w ∈ leftList ⟨2 * s.val, by omega⟩ ++ rightList ⟨2 * s.val + 1, h2⟩,
              (oneEach u v).getD w false = true) ↔
              ((finProdFinEquiv.symm u).1 = copyOf ⟨2 * s.val, by omega⟩ ∧
               (finProdFinEquiv.symm u).2 ∈ R' (rectOf ⟨2 * s.val, by omega⟩)) ∨
              ((finProdFinEquiv.symm v).1 = copyOf ⟨2 * s.val + 1, h2⟩ ∧
               (finProdFinEquiv.symm v).2 ∈ S' (rectOf ⟨2 * s.val + 1, h2⟩)) := by
            simp only [List.mem_append, or_and_right, exists_or, hleft_eval, hright_eval]
          have hmemB : (∃ w ∈ leftList ⟨2 * s.val + 1, h2⟩ ++ rightList ⟨2 * s.val, by omega⟩,
              (oneEach u v).getD w false = true) ↔
              ((finProdFinEquiv.symm u).1 = copyOf ⟨2 * s.val + 1, h2⟩ ∧
               (finProdFinEquiv.symm u).2 ∈ R' (rectOf ⟨2 * s.val + 1, h2⟩)) ∨
              ((finProdFinEquiv.symm v).1 = copyOf ⟨2 * s.val, by omega⟩ ∧
               (finProdFinEquiv.symm v).2 ∈ S' (rectOf ⟨2 * s.val, by omega⟩)) := by
            simp only [List.mem_append, or_and_right, exists_or, hleft_eval, hright_eval]
          rw [hmemA, hmemB]
          have hcopy_ne : copyOf ⟨2 * s.val, by omega⟩ ≠ copyOf ⟨2 * s.val + 1, h2⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only [copyOf] at hv
            have hmod : (2 * s.val + 1) % t = ((2 * s.val) % t + 1) % t := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < t)]
            rw [hmod] at hv
            have hlt : (2 * s.val) % t < t := Nat.mod_lt _ (by omega)
            by_cases hlast : (2 * s.val) % t + 1 < t
            · rw [Nat.mod_eq_of_lt hlast] at hv; omega
            · have heq : (2 * s.val) % t + 1 = t := by omega
              rw [heq, Nat.mod_self] at hv; omega
          constructor
          · rintro ⟨⟨hu0, hru0⟩ | ⟨hv1, hsv1⟩, ⟨hu1, hru1⟩ | ⟨hv0, hsv0⟩⟩
            · exact (hcopy_ne (hu0.symm.trans hu1)).elim
            · exact ⟨⟨2 * s.val, by omega⟩, Or.inl rfl, hu0, hru0, hv0, hsv0⟩
            · exact ⟨⟨2 * s.val + 1, h2⟩, Or.inr rfl, hu1, hru1, hv1, hsv1⟩
            · exact (hcopy_ne (hv0.symm.trans hv1)).elim
          · rintro ⟨idx, hidx_eq | hidx_eq, hu, hru, hv, hsv⟩
            · have hid : idx = ⟨2 * s.val, by omega⟩ := Fin.ext hidx_eq
              rw [hid] at hu hru hv hsv
              exact ⟨Or.inl ⟨hu, hru⟩, Or.inr ⟨hv, hsv⟩⟩
            · have hid : idx = ⟨2 * s.val + 1, h2⟩ := Fin.ext hidx_eq
              rw [hid] at hu hru hv hsv
              exact ⟨Or.inr ⟨hv, hsv⟩, Or.inl ⟨hu, hru⟩⟩
        · dsimp only
          rw [hleft_eval, hright_eval]
          constructor
          · rintro ⟨⟨hu, hru⟩, ⟨hv, hsv⟩⟩
            exact ⟨⟨2 * s.val, by omega⟩, Or.inl rfl, hu, hru, hv, hsv⟩
          · rintro ⟨idx, hidx_eq | hidx_eq, hu, hru, hv, hsv⟩
            · have hid : idx = ⟨2 * s.val, by omega⟩ := Fin.ext hidx_eq
              rw [hid] at hu hru hv hsv
              exact ⟨⟨hu, hru⟩, ⟨hv, hsv⟩⟩
            · exfalso; have := idx.isLt; omega
      constructor
      · rintro ⟨w, hw, hval⟩
        simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
        rcases hw with ⟨s, rfl⟩
        rcases (hand_eval s).mp hval with ⟨idx, _, hu, hru, hv, hsv⟩
        rw [hB_mem]
        exact ⟨hu.trans hv.symm, (hcov' _ _).mpr ⟨rectOf idx, hru, hsv⟩⟩
      · intro hB
        rcases (hB_mem u v).mp hB with ⟨hc_eq, hE_uv⟩
        rcases (hcov' _ _).mp hE_uv with ⟨h0, hru, hsv⟩
        let c0 := (finProdFinEquiv.symm u).1
        let idxVal := h0.val * t + c0.val
        have hidx_lt : idxVal < Nrect := by
          have hc := c0.isLt
          have hh := h0.isLt
          have h1 : (h0.val + 1) * t ≤ b' * t := Nat.mul_le_mul_right t hh
          have h2 : b' * t = Nrect := Nat.mul_comm b' t
          dsimp only [idxVal]
          nlinarith
        let idx : Fin Nrect := ⟨idxVal, hidx_lt⟩
        have hcopy_idx : copyOf idx = c0 := by
          apply Fin.ext; dsimp only [copyOf, idx, idxVal]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c0.isLt]
        have hrect_idx : rectOf idx = h0 := by
          apply Fin.ext; dsimp only [rectOf, idx, idxVal]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt c0.isLt, Nat.zero_add]
        let s : Fin q := ⟨idx.val / 2, by omega⟩
        refine ⟨M + N + p + s.val, ?_, ?_⟩
        · simp only [andWires, List.mem_map, List.mem_finRange, true_and]
          exact ⟨s, rfl⟩
        · rw [hand_eval s]
          refine ⟨idx, by dsimp only [s]; omega, ?_, ?_, ?_, ?_⟩
          · rw [hcopy_idx]
          · rw [hrect_idx]; exact hru
          · rw [hcopy_idx]; exact hc_eq.symm
          · rw [hrect_idx]; exact hsv
    refine ⟨C, p, q, hq_pos, hq_le, hCsize, hout_ge, hout_lt, hrb_all, hgates_all, ?_, ?_⟩
    · intro e he
      exact (heval_C e.1 e.2).mpr he
    · intro e he
      have hnot : e ∉ B := (Finset.mem_sdiff.mp he).2
      cases hv : C.eval (oneEach e.1 e.2)
      · rfl
      · exact (hnot ((heval_C e.1 e.2).mp hv)).elim

end PEqualNP.Outside.L_lib_1670

theorem PEqualNP.Outside.L_lib_1670 :
(let layer := fun (m n k : Nat) (P Z : Finset (Fin m × Fin n)) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    m+n+p ≤ C.output ∧ C.output < m+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < m+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, m+n+p ≤ w)) ∧
    (∀ e ∈ P, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = true) ∧
    ∀ e ∈ Z, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = false
∀ (m n t k : Nat) (E : Finset (Fin m × Fin n)), 2 ≤ t → E.Nonempty →
  let U := (Finset.univ : Finset (Fin (t*m) × Fin (t*n)))
  let B := U.filter (fun ij =>
    let r : Fin t × Fin m := finProdFinEquiv.symm ij.1
    let c : Fin t × Fin n := finProdFinEquiv.symm ij.2
    r.1 = c.1 ∧ (r.2,c.2) ∈ E)
  layer (t*m) (t*n) k B (U \ B) ↔
    ∃ (b : Nat) (R : Fin b → Finset (Fin m)) (S : Fin b → Finset (Fin n)),
      t*b ≤ 2*k ∧ ∀ i j, (i,j) ∈ E ↔ ∃ h, i ∈ R h ∧ j ∈ S h) :=
  PEqualNP.Outside.L_lib_1670.main
