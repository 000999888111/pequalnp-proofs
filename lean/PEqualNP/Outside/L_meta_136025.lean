import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136025

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (cstep w g).length := by
      simp only [cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (cstep w g) hlen]
    exact getD_app_lt _ _ _ _ hi

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl cstep x := rfl

theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [wires_eq, foldl_len]; rfl

theorem wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [wires_eq]; exact foldl_stable _ _ _ hj

theorem wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl cstep (cstep (l1.foldl cstep x) g) := by
    rw [wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl cstep x).length = x.length + k := by rw [foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl cstep x).getD j false := by
    intro j hj
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl cstep x).getD i false) := by
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [cstep]
    rw [getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact getD_ge _ _ _ (by omega)

def gv (g : Gate) (j : ℕ) (val : ℕ → Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < j then val i else false)

def V (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) : Bool :=
  match ov j with
  | some b => b
  | none =>
    if j < n then x j else
      match gs[j - n]? with
      | none => false
      | some g => g.op.eval (g.inputs.map fun i => if _h : i < j then V gs n x ov i else false)
termination_by j

theorem V_eq (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) :
    V gs n x ov j = match ov j with
      | some b => b
      | none => if j < n then x j else
          match gs[j - n]? with
          | none => false
          | some g => gv g j (V gs n x ov) := by
  rw [V]
  rcases ov j with _ | b
  · simp only
    split_ifs
    · rfl
    · rcases gs[j - n]? with _ | g
      · rfl
      · simp only [gv]
        congr 1
  · rfl

theorem V_forced {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {b : Bool}
    (h : ov j = some b) : V gs n x ov j = b := by
  rw [V_eq, h]

theorem V_input {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : j < n) : V gs n x ov j = x j := by
  rw [V_eq, h]; simp [hj]

theorem V_gate {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {g : Gate}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = some g) : V gs n x ov j = gv g j (V gs n x ov) := by
  rw [V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem V_none {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = none) : V gs n x ov j = false := by
  rw [V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem gv_congr (g : Gate) (j : ℕ) (val val' : ℕ → Bool) (h : ∀ i, i < j → val i = val' i) :
    gv g j val = gv g j val' := by
  simp only [gv]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · exact h i hi
  · rfl

def xext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false

theorem wires_V (C : Circuit) (n : ℕ) (x : Fin n → Bool) (j0 : ℕ) :
    (C.wires (List.ofFn x)).getD j0 false = V C.gates n (xext x) (fun _ => none) j0 := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have key : ∀ j, (C.wires (List.ofFn x)).getD j false = V C.gates n (xext x) (fun _ => none) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j < n
    · rw [wires_input _ _ _ (by omega), V_input rfl hj, getD_ofFn]
      simp [xext, hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      cases hg : C.gates[k]? with
      | none =>
        have hk : C.gates.length ≤ k := List.getElem?_eq_none_iff.mp hg
        rw [getD_ge _ _ _ (by rw [wires_len, hlen]; exact Nat.add_le_add_left hk n),
          V_none rfl (by omega) (by simpa using hg)]
      | some g =>
        have e := wires_gate C (List.ofFn x) k g hg
        rw [hlen] at e
        rw [e, V_gate rfl (by omega) (by simpa using hg)]
        simp only [gv]
        congr 1
        apply List.map_congr_left
        intro i _
        split_ifs with hi
        · exact ih i hi
        · rfl
  exact key j0

theorem eval_eq_V (C : Circuit) (n : ℕ) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = V C.gates n (xext x) (fun _ => none) C.output :=
  wires_V C n x C.output

def ren (m p r i : ℕ) : ℕ := if i < m + p then i else if i = m + p then r else i - 1

def relab (m p r : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (ren m p r)⟩

def del (gs : List Gate) (m p r : ℕ) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map (relab m p r)

theorem del_len (gs : List Gate) (m p r : ℕ) (hp : p < gs.length) :
    (del gs m p r).length + 1 = gs.length := by
  simp only [del, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

theorem del_lt (gs : List Gate) (m p r j : ℕ) (hp : p < gs.length) (hj : j < p) :
    (del gs m p r)[j]? = gs[j]? := by
  unfold del
  rw [List.getElem?_append_left (by simp only [List.length_take]; omega)]
  simp [hj]

theorem del_ge (gs : List Gate) (m p r j : ℕ) (hp : p < gs.length) (hj : p ≤ j) :
    (del gs m p r)[j]? = (gs[j + 1]?).map (relab m p r) := by
  unfold del
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega)]
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop]
  congr 2
  omega

def Good (gs : List Gate) (m p r : ℕ) (x : ℕ → Bool) : Prop :=
  (r < m + p ∧ V gs m x (fun _ => none) r = V gs m x (fun _ => none) (m + p)) ∨
    (m + gs.length ≤ r + 1 ∧ V gs m x (fun _ => none) (m + p) = false)

theorem del_V (gs : List Gate) (m p r : ℕ) (x : ℕ → Bool) (hp : p < gs.length)
    (hr : ∀ q g, gs[q]? = some g → m + p ∈ g.inputs → p < q → Good gs m p r x) (w : ℕ) :
    V (del gs m p r) m x (fun _ => none) w =
      V gs m x (fun _ => none) (if w < m + p then w else w + 1) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases hwm : w < m
  · rw [ite_eq_left (by omega), V_input rfl hwm, V_input rfl hwm]
  by_cases hwp : w < m + p
  · rw [ite_eq_left hwp]
    have hg := del_lt gs m p r (w - m) hp (by omega)
    cases hq : gs[w - m]? with
    | none => rw [V_none rfl (by omega) (by rw [hg, hq]), V_none rfl (by omega) hq]
    | some g =>
      rw [V_gate rfl (by omega) (by rw [hg, hq]), V_gate rfl (by omega) hq]
      apply gv_congr
      intro i hi
      have := ih i hi
      rw [ite_eq_left (by omega)] at this
      exact this
  · rw [ite_eq_right hwp]
    have hg := del_ge gs m p r (w - m) hp (by omega)
    have hidx : w + 1 - m = w - m + 1 := by omega
    cases hq : gs[w - m + 1]? with
    | none =>
      rw [V_none rfl (by omega) (by rw [hg, hq]; rfl), V_none rfl (by omega) (by rw [hidx, hq])]
    | some g =>
      have hg' : (del gs m p r)[w - m]? = some (relab m p r g) := by rw [hg, hq]; rfl
      have hlt : w - m < (del gs m p r).length := lt_of_getElem_some hg'
      have hlen := del_len gs m p r hp
      rw [V_gate rfl (by omega) hg', V_gate rfl (by omega) (by rw [hidx, hq])]
      simp only [gv, relab, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]
      by_cases h1 : i < m + p
      · rw [show ren m p r i = i by simp [ren, h1], ite_eq_left (by omega : i < w),
          ite_eq_left (by omega : i < w + 1), ih i (by omega), ite_eq_left h1]
      · by_cases h2 : i = m + p
        · subst h2
          rw [show ren m p r (m + p) = r by simp [ren], ite_eq_left (by omega : m + p < w + 1)]
          rcases hr (w - m + 1) g hq hi (by omega) with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
          · rw [ite_eq_left (by omega : r < w), ih r (by omega), ite_eq_left hr1, hr2]
          · rw [ite_eq_right (by omega : ¬ r < w), hr2]
        · rw [show ren m p r i = i - 1 by simp [ren, h1, h2]]
          by_cases h3 : i < w + 1
          · rw [ite_eq_left (by omega : i - 1 < w), ite_eq_left h3, ih (i - 1) (by omega),
              ite_eq_right (by omega : ¬ i - 1 < m + p)]
            congr 1
            omega
          · rw [ite_eq_right (by omega : ¬ i - 1 < w), ite_eq_right h3]

theorem V_ge {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : n + gs.length ≤ j) : V gs n x ov j = false :=
  V_none h (by omega) (List.getElem?_eq_none (by omega))

theorem V_append (gs1 gs2 : List Gate) (n : ℕ) (x : ℕ → Bool) :
    ∀ j, j < n + gs1.length → V (gs1 ++ gs2) n x (fun _ => none) j = V gs1 n x (fun _ => none) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hjn : j < n
  · rw [V_input rfl hjn, V_input rfl hjn]
  · have hq : j - n < gs1.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs1[j - n]? = some g := ⟨_, List.getElem?_eq_getElem hq⟩
    have hg2 : (gs1 ++ gs2)[j - n]? = some g := by rw [List.getElem?_append_left hq, hg]
    rw [V_gate rfl (by omega) hg2, V_gate rfl (by omega) hg]
    exact gv_congr g j _ _ (fun i hi => ih i hi (by omega))

theorem embed (cs Dg : List Gate) (n : ℕ) (xc xd : ℕ → Bool) (ov : ℕ → Option Bool) (φ : ℕ → ℕ)
    (h : ∀ j, j < n + cs.length →
      V Dg n xd (fun _ => none) (φ j) = V cs n xc ov j ∨
      (ov j = none ∧ n ≤ j ∧ ∃ g, cs[j - n]? = some g ∧ n ≤ φ j ∧
        Dg[φ j - n]? = some ⟨g.op, g.inputs.map (fun i => if i < j then φ i else n + Dg.length)⟩ ∧
        ∀ i ∈ g.inputs, i < j → (φ i < φ j ∨ n + Dg.length ≤ φ i))) :
    ∀ j, j < n + cs.length → V Dg n xd (fun _ => none) (φ j) = V cs n xc ov j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases h j hj with h1 | ⟨hov, hnj, g, hg, hnφ, hD, hin⟩
  · exact h1
  have hφ : φ j - n < Dg.length := lt_of_getElem_some hD
  rw [V_gate rfl hnφ hD, V_gate hov hnj hg]
  simp only [gv, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply]
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij]
    rcases hin i hi hij with h2 | h2
    · rw [ite_eq_left h2, ih i hij (by omega)]
    · rw [ite_eq_right (by omega), ← ih i hij (by omega), V_ge rfl h2]
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (by omega)]

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (F1 F2 : ℕ → Bool)
    (h : ∀ i ∈ l, F1 i = true → F2 i = true) (h1 : op.eval (l.map F1) = true) :
    op.eval (l.map F2) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at h1 ⊢
    intro i hi
    exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at h1 ⊢
    obtain ⟨i, hi, h2⟩ := h1
    exact ⟨i, hi, h i hi h2⟩

theorem V_mono (gs : List Gate) (n : ℕ) (x1 x2 : ℕ → Bool) (ov1 ov2 : ℕ → Option Bool)
    (hx : ∀ j, x1 j = true → x2 j = true) (hov : ∀ j, ov1 j = none ↔ ov2 j = none)
    (hb : ∀ j b1 b2, ov1 j = some b1 → ov2 j = some b2 → b1 = true → b2 = true)
    (hop : ∀ j g, ov1 j = none → n ≤ j → gs[j - n]? = some g → g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ j, V gs n x1 ov1 j = true → V gs n x2 ov2 j = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro h1
  cases ho1 : ov1 j with
  | some b1 =>
    cases ho2 : ov2 j with
    | none => exact absurd ((hov j).2 ho2) (by rw [ho1]; simp)
    | some b2 =>
      rw [V_forced ho1] at h1
      rw [V_forced ho2]
      exact hb j b1 b2 ho1 ho2 h1
  | none =>
    have ho2 : ov2 j = none := (hov j).1 ho1
    by_cases hjn : j < n
    · rw [V_input ho1 hjn] at h1
      rw [V_input ho2 hjn]
      exact hx j h1
    · cases hg : gs[j - n]? with
      | none => rw [V_none ho1 (by omega) hg] at h1; cases h1
      | some g =>
        rw [V_gate ho1 (by omega) hg] at h1
        rw [V_gate ho2 (by omega) hg]
        exact eval_mono g.op (hop j g ho1 (by omega) hg) g.inputs _ _ (fun i _ hi => by
          split_ifs at hi ⊢ with hij
          exact ih i hij hi) h1

theorem V_congr (gs : List Gate) (n : ℕ) (x1 x2 : ℕ → Bool) (ov : ℕ → Option Bool) (y : ℕ)
    (hx : ∀ j, j ≠ y → x1 j = x2 j)
    (hr : ∀ j g, ov j = none → n ≤ j → gs[j - n]? = some g → y ∉ g.inputs) :
    ∀ j, j ≠ y → V gs n x1 ov j = V gs n x2 ov j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hjy
  cases ho : ov j with
  | some b => rw [V_forced ho, V_forced ho]
  | none =>
    by_cases hjn : j < n
    · rw [V_input ho hjn, V_input ho hjn, hx j hjy]
    · cases hg : gs[j - n]? with
      | none => rw [V_none ho (by omega) hg, V_none ho (by omega) hg]
      | some g =>
        rw [V_gate ho (by omega) hg, V_gate ho (by omega) hg]
        simp only [gv]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hiy : i ≠ y := fun h => hr j g ho (by omega) hg (h ▸ hi)
        split_ifs with hij
        · exact ih i hij hiy
        · rfl

theorem V_force (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool)
    (h : ∀ j b, ov j = some b → V gs n x (fun _ => none) j = b) :
    ∀ j, V gs n x ov j = V gs n x (fun _ => none) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases ho : ov j with
  | some b => rw [V_forced ho, h j b ho]
  | none =>
    by_cases hjn : j < n
    · rw [V_input ho hjn, V_input rfl hjn]
    · cases hg : gs[j - n]? with
      | none => rw [V_none ho (by omega) hg, V_none rfl (by omega) hg]
      | some g =>
        rw [V_gate ho (by omega) hg, V_gate rfl (by omega) hg]
        exact gv_congr g j _ _ (fun i hi => ih i hi)

theorem xext_update {n : ℕ} (x : Fin n → Bool) (y : Fin n) (b : Bool) :
    xext (Function.update x y b) = Function.update (xext x) y.val b := by
  funext i
  unfold xext
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    by_cases hiy : i = y.val
    · subst hiy
      simp
    · rw [Function.update_of_ne hiy, Function.update_of_ne (fun h => hiy (by rw [← h])), dite_eq_left hi]
  · rw [dite_eq_right hi, Function.update_of_ne (fun h => hi (by rw [h]; exact y.isLt)), dite_eq_right hi]

def delC (D : Circuit) (m p r : ℕ) : Circuit := ⟨del D.gates m p r, ren m p r D.output⟩

theorem delC_size (D : Circuit) (m p r : ℕ) (hp : p < D.size) : (delC D m p r).size + 1 = D.size :=
  del_len D.gates m p r hp

theorem del_ren (gs : List Gate) (m p r : ℕ) (x : ℕ → Bool) (hp : p < gs.length)
    (hr : ∀ q g, gs[q]? = some g → m + p ∈ g.inputs → p < q → Good gs m p r x) (w : ℕ)
    (hw : w ≠ m + p ∨ Good gs m p r x) :
    V (del gs m p r) m x (fun _ => none) (ren m p r w) = V gs m x (fun _ => none) w := by
  rw [del_V gs m p r x hp hr]
  unfold ren
  by_cases h1 : w < m + p
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : w = m + p
    · rw [ite_eq_right h1, ite_eq_left h2]
      have hg : Good gs m p r x := by
        rcases hw with hw | hw
        · exact absurd h2 hw
        · exact hw
      subst h2
      rcases hg with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · rw [ite_eq_left hr1, hr2]
      · rw [ite_eq_right (by omega), hr2]
        exact V_none rfl (by omega) (List.getElem?_eq_none (by omega))
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]
      congr 1
      omega

theorem del_mem (gs : List Gate) (m p r : ℕ) (g : Gate) (hg : g ∈ del gs m p r) :
    ∃ q g0, q ≠ p ∧ gs[q]? = some g0 ∧ g.op = g0.op ∧ g.inputs.length = g0.inputs.length := by
  unfold del at hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    have hip : i < p := by
      have := lt_of_getElem_some hi
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take, ite_eq_left hip] at hi
    exact ⟨i, g, by omega, hi, rfl, rfl⟩
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hg0
    rw [List.getElem?_drop] at hi
    exact ⟨p + 1 + i, g0, by omega, hi, rfl, by simp [relab]⟩

theorem delC_mono (D : Circuit) (m p r : ℕ)
    (h : ∀ q g, q ≠ p → D.gates[q]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    Monotone2 (delC D m p r) := by
  intro g hg
  obtain ⟨q, g0, hq, hg0, hop, hlen⟩ := del_mem D.gates m p r g hg
  obtain ⟨h1, h2⟩ := h q g0 hq hg0
  refine ⟨?_, by omega⟩
  rw [hop]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact h1

theorem mono_gate (D : Circuit) (hD : Monotone2 D) (q : ℕ) (g : Gate) (hg : D.gates[q]? = some g) :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨h1, h2⟩ := hD g (List.mem_of_getElem? hg)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact ⟨h1, h2⟩

def pos (keep : ℕ → Bool) (q : ℕ) : ℕ := ((List.range q).filter keep).length

theorem pos_succ (keep : ℕ → Bool) (q : ℕ) : pos keep (q + 1) = pos keep q + (if keep q then 1 else 0) := by
  unfold pos
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : keep q <;> simp [h]

theorem pos_le (keep : ℕ → Bool) (q : ℕ) : pos keep q ≤ q := by
  induction q with
  | zero => simp [pos]
  | succ q ih => rw [pos_succ]; split_ifs <;> omega

theorem pos_mono (keep : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : pos keep a ≤ pos keep b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [pos_succ]; omega

theorem pos_lt (keep : ℕ → Bool) {a b : ℕ} (h : a < b) (hk : keep a = true) : pos keep a < pos keep b := by
  have h1 := pos_succ keep a
  rw [hk, ite_eq_left rfl] at h1
  have h2 := pos_mono keep (show a + 1 ≤ b by omega)
  omega

theorem pos_congr (k1 k2 : ℕ → Bool) (n : ℕ) (h : ∀ q, q < n → k1 q = k2 q) : pos k1 n = pos k2 n := by
  unfold pos
  congr 1
  exact List.filter_congr (fun q hq => h q (List.mem_range.1 hq))

theorem keep_get (keep : ℕ → Bool) (mk : ℕ → Gate) (N q : ℕ) (hq : q < N) (hk : keep q = true) :
    (((List.range N).filter keep).map mk)[pos keep q]? = some (mk q) := by
  have hN : N = (q + 1) + (N - (q + 1)) := by omega
  rw [hN, List.range_add, List.range_succ, List.filter_append, List.filter_append, List.map_append,
    List.map_append]
  have hs : [q].filter keep = [q] := by simp [hk]
  rw [hs, List.getElem?_append_left (by simp [pos]), List.getElem?_append_right (by simp [pos])]
  simp [pos]

theorem count_keep (l : List Gate) (h : Gate → Bool) :
    pos (fun q => (l[q]?.map h).getD true) l.length + (l.filter (fun g => !h g)).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [pos]
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, pos_succ, List.filter_append, List.length_append]
    rw [pos_congr _ (fun q => (l[q]?.map h).getD true) l.length (fun q hq => by
      rw [List.getElem?_append_left hq])]
    have ha : ((l ++ [a])[l.length]?.map h).getD true = h a := by simp
    rw [ha]
    cases hh : h a <;> simp [hh] <;> omega

theorem uniq_lt (l : List Gate) (P : Gate → Bool) (h1 : (l.filter P).length = 1) (p q : ℕ) (a b : Gate)
    (ha : l[p]? = some a) (hb : l[q]? = some b) (hPa : P a = true) (hPb : P b = true) (hpq : p < q) : False := by
  have hc : (l.take q ++ l.drop q).countP P = 1 := by
    rw [List.take_append_drop, List.countP_eq_length_filter, h1]
  rw [List.countP_append] at hc
  have h2 : 0 < (l.take q).countP P := by
    apply List.countP_pos_iff.2
    refine ⟨a, List.mem_of_getElem? (l := l.take q) (i := p) ?_, hPa⟩
    rw [List.getElem?_take, ite_eq_left hpq, ha]
  have h3 : 0 < (l.drop q).countP P := by
    apply List.countP_pos_iff.2
    refine ⟨b, List.mem_of_getElem? (l := l.drop q) (i := 0) ?_, hPb⟩
    rw [List.getElem?_drop, Nat.add_zero, hb]
  omega

theorem uniq (l : List Gate) (P : Gate → Bool) (h1 : (l.filter P).length = 1) (p q : ℕ) (a b : Gate)
    (ha : l[p]? = some a) (hb : l[q]? = some b) (hPa : P a = true) (hPb : P b = true) : p = q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact (uniq_lt l P h1 p q a b ha hb hPa hPb h).elim
  · exact h
  · exact (uniq_lt l P h1 q p b a hb ha hPb hPa h).elim

theorem exists_of_len (l : List Gate) (P : Gate → Bool) (h1 : (l.filter P).length = 1) :
    ∃ (p : ℕ) (a : Gate), l[p]? = some a ∧ P a = true := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ l.filter P := by
    cases hl : l.filter P with
    | nil => rw [hl] at h1; cases h1
    | cons a t => exact ⟨a, by simp⟩
  rw [List.mem_filter] at ha
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 ha.1
  exact ⟨p, a, hp, ha.2⟩

def keepC (C : Circuit) (q : ℕ) : Bool := (C.gates[q]?.map (fun g => g.op.eval [true])).getD true

def dflt : Gate := ⟨GateOp.and, []⟩

def lenD (C U : Circuit) : ℕ := U.size + pos (keepC C) C.size

def uoD (k : ℕ) (C U : Circuit) : ℕ := if U.output < k + U.size then U.output else k + U.size + C.size

def phiD (k : ℕ) (C U : Circuit) (j : ℕ) : ℕ :=
  if j < k then j else if j < k + C.size then
    (if keepC C (j - k) then k + U.size + pos (keepC C) (j - k) else uoD k C U)
  else k + U.size + C.size

def mkD (k : ℕ) (C U : Circuit) (q : ℕ) : Gate :=
  ⟨((C.gates[q]?).getD dflt).op, ((C.gates[q]?).getD dflt).inputs.map
    (fun i => if i < k + q then phiD k C U i else k + lenD C U)⟩

def circD (k : ℕ) (C U : Circuit) : Circuit :=
  ⟨U.gates ++ ((List.range C.size).filter (keepC C)).map (mkD k C U), phiD k C U C.output⟩

theorem circD_len (k : ℕ) (C U : Circuit) : (circD k C U).gates.length = lenD C U := by
  simp [circD, lenD, pos, Circuit.size]

def ovN (k : ℕ) (C : Circuit) (b : Bool) (j : ℕ) : Option Bool :=
  if k ≤ j ∧ j < k + C.size ∧ keepC C (j - k) = false then some b else none

theorem ovN_lt (k : ℕ) (C : Circuit) (b : Bool) (j : ℕ) (h : j < k) : ovN k C b j = none := by
  unfold ovN
  rw [ite_eq_right (by omega)]

theorem ovN_ge (k : ℕ) (C : Circuit) (b : Bool) (j : ℕ) (h : k + C.size ≤ j) : ovN k C b j = none := by
  unfold ovN
  rw [ite_eq_right (by omega)]

theorem keepC_some (C : Circuit) (q : ℕ) (g : Gate) (hg : C.gates[q]? = some g) :
    keepC C q = g.op.eval [true] := by
  simp [keepC, hg]

theorem op_cases (C : Circuit) (hC : FanInTwo C) (g : Gate) (hg : g ∈ C.gates) :
    ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.op.eval [true] = true) ∨
      (g.op = GateOp.not ∧ g.op.eval [true] = false) := by
  have h := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> rw [h] <;> simp [GateOp.eval]

theorem circD_V (k : ℕ) (C U : Circuit) (xe : ℕ → Bool) :
    ∀ j, j < k + C.size → V (circD k C U).gates k xe (fun _ => none) (phiD k C U j) =
      V C.gates k xe (ovN k C (V U.gates k xe (fun _ => none) U.output)) j := by
  have hCs : C.size = C.gates.length := rfl
  have hUs : U.size = U.gates.length := rfl
  have hlD : lenD C U = U.size + pos (keepC C) C.size := rfl
  have hlen : k + (circD k C U).gates.length = k + lenD C U := by rw [circD_len]
  have hpos : pos (keepC C) C.size ≤ C.size := pos_le _ _
  apply embed
  intro j hj
  by_cases hjk : j < k
  · left
    have h1 : phiD k C U j = j := by simp [phiD, hjk]
    have h2 : ovN k C (V U.gates k xe (fun _ => none) U.output) j = none := by
      simp [ovN]; omega
    rw [h1, V_input rfl hjk, V_input h2 hjk]
  have hjs : j - k < C.gates.length := by
    have : C.size = C.gates.length := rfl
    omega
  obtain ⟨g, hg⟩ : ∃ g, C.gates[j - k]? = some g := ⟨_, List.getElem?_eq_getElem hjs⟩
  cases hkp : keepC C (j - k) with
  | false =>
    left
    have h1 : phiD k C U j = uoD k C U := by simp [phiD, hjk, hkp]; intro h; omega
    have h2 : ovN k C (V U.gates k xe (fun _ => none) U.output) j =
        some (V U.gates k xe (fun _ => none) U.output) := by
      simp [ovN, hkp]; omega
    rw [h1, V_forced h2]
    unfold uoD
    by_cases hu : U.output < k + U.size
    · rw [ite_eq_left hu]
      exact V_append U.gates _ k xe U.output hu
    · rw [ite_eq_right hu, V_ge rfl (by rw [hlen]; unfold lenD; omega), V_ge rfl (by
        have : U.size = U.gates.length := rfl
        omega)]
  | true =>
    right
    have h1 : phiD k C U j = k + U.size + pos (keepC C) (j - k) := by simp [phiD, hjk, hkp]; omega
    have h2 : ovN k C (V U.gates k xe (fun _ => none) U.output) j = none := by simp [ovN, hkp]
    refine ⟨h2, by omega, g, hg, by omega, ?_, ?_⟩
    · rw [h1, hlen]
      have e1 : k + U.size + pos (keepC C) (j - k) - k = U.gates.length + pos (keepC C) (j - k) := by
        have : U.size = U.gates.length := rfl
        omega
      rw [e1]
      unfold circD
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        keep_get (keepC C) (mkD k C U) C.size (j - k) (by omega) hkp]
      simp only [mkD, hg, Option.getD_some]
      congr 2
      apply List.map_congr_left
      intro i _
      rw [Nat.add_sub_cancel' (by omega)]
    · intro i _ hij
      rw [hlen]
      by_cases hik : i < k
      · left
        rw [h1]
        simp only [phiD, hik, ite_true]
        omega
      · cases hki : keepC C (i - k) with
        | true =>
          left
          rw [h1]
          have : phiD k C U i = k + U.size + pos (keepC C) (i - k) := by
            simp [phiD, hik, hki]; omega
          rw [this]
          have := pos_lt (keepC C) (show i - k < j - k by omega) hki
          omega
        | false =>
          have : phiD k C U i = uoD k C U := by simp [phiD, hik, hki]; intro h; omega
          rw [this]
          unfold uoD
          by_cases hu : U.output < k + U.size
          · left
            rw [ite_eq_left hu, h1]
            omega
          · right
            rw [ite_eq_right hu]
            unfold lenD
            omega

theorem circD_eval (k : ℕ) (C U : Circuit) (x : Fin k → Bool) :
    (circD k C U).eval (List.ofFn x) =
      V C.gates k (xext x) (ovN k C (U.eval (List.ofFn x))) C.output := by
  rw [eval_eq_V, eval_eq_V U k x]
  have hCs : C.size = C.gates.length := rfl
  have hUs : U.size = U.gates.length := rfl
  have hlD : lenD C U = U.size + pos (keepC C) C.size := rfl
  show V (circD k C U).gates k (xext x) (fun _ => none) (phiD k C U C.output) = _
  by_cases ho : C.output < k + C.size
  · exact circD_V k C U (xext x) C.output ho
  · have h1 : phiD k C U C.output = k + U.size + C.size := by
      rw [phiD, ite_eq_right (by omega), ite_eq_right ho]
    rw [h1, V_ge rfl (by rw [circD_len]; unfold lenD; have := pos_le (keepC C) C.size; omega),
      V_ge (by simp [ovN]; intro _ h; omega) (by
        have : C.size = C.gates.length := rfl
        omega)]

theorem interp_value (k : ℕ) (f : (Fin k → Bool) → Bool) (y : Fin k) (C : Circuit) (hC : FanInTwo C)
    (hnot : ∀ g ∈ C.gates, g.op.eval [true] = false → g.inputs.head? = some y.val)
    (hev : ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) (x : Fin k → Bool) (b : Bool)
    (hlo : x y = false → f x = true → b = true) (hhi : x y = true → b = true → f x = true) :
    V C.gates k (xext x) (ovN k C b) C.output = f x := by
  have hCs : C.size = C.gates.length := rfl
  have hxy : xext x y.val = x y := by simp [xext]
  have hact : ∀ j b', ovN k C (!(xext x y.val)) j = some b' →
      V C.gates k (xext x) (fun _ => none) j = b' := by
    intro j b' hj
    unfold ovN at hj
    split_ifs at hj with hc
    cases hj
    obtain ⟨hkj, hjs, hkp⟩ := hc
    obtain ⟨g, hg⟩ : ∃ g, C.gates[j - k]? = some g :=
      ⟨_, List.getElem?_eq_getElem (show j - k < C.gates.length by
        have : C.size = C.gates.length := rfl
        omega)⟩
    rw [keepC_some C _ g hg] at hkp
    have hgm := List.mem_of_getElem? hg
    rcases op_cases C hC g hgm with ⟨-, h⟩ | ⟨hop, -⟩
    · rw [h] at hkp; cases hkp
    obtain ⟨t, ht⟩ : ∃ t, g.inputs = y.val :: t := by
      have := hnot g hgm hkp
      cases hi : g.inputs with
      | nil => rw [hi] at this; cases this
      | cons a t => rw [hi] at this; cases this; exact ⟨t, rfl⟩
    rw [V_gate rfl hkj hg]
    simp only [gv, hop, ht, GateOp.eval, List.map_cons, List.headD_cons]
    rw [ite_eq_left (by have := y.isLt; omega), V_input rfl y.isLt]
  have hF : V C.gates k (xext x) (ovN k C (!(xext x y.val))) C.output = f x := by
    rw [V_force C.gates k (xext x) _ hact, ← eval_eq_V, hev]
  have hmono : V C.gates k (xext x) (ovN k C false) C.output = true →
      V C.gates k (xext x) (ovN k C true) C.output = true := by
    apply V_mono C.gates k _ _ _ _ (fun _ h => h)
    · intro j; simp [ovN]
    · intro j b1 b2 h1 _ hb1
      unfold ovN at h1
      split_ifs at h1
      cases h1
      cases hb1
    · intro j g hj hkj hg
      have hkp : keepC C (j - k) = true := by
        unfold ovN at hj
        split_ifs at hj with hc
        by_contra hk
        exact hc ⟨hkj, by
          have := lt_of_getElem_some hg
          have : C.size = C.gates.length := rfl
          omega, by simpa using hk⟩
      rw [keepC_some C _ g hg] at hkp
      rcases op_cases C hC g (List.mem_of_getElem? hg) with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · rw [h] at hkp; cases hkp
  rw [hxy] at hF
  cases hx : x y <;> cases b <;> rw [hx] at hF <;> simp only [Bool.not_false, Bool.not_true] at hF
  · cases hfx : f x
    · cases hv : V C.gates k (xext x) (ovN k C false) C.output
      · rfl
      · rw [hmono hv] at hF; exact absurd hF (by rw [hfx]; simp)
    · exact absurd (hlo hx hfx) (by simp)
  · exact hF
  · exact hF
  · rw [hhi hx rfl]
    exact hmono (by rw [hF]; exact hhi hx rfl)

theorem interp (k : ℕ) (f : (Fin k → Bool) → Bool) (y : Fin k) (C : Circuit) (hC : FanInTwo C)
    (hnot : ∀ g ∈ C.gates, g.op.eval [true] = false → g.inputs.head? = some y.val)
    (hev : ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) (U : Circuit) (hU : Monotone2 U)
    (hlo : ∀ x : Fin k → Bool, x y = false → f x = true → U.eval (List.ofFn x) = true)
    (hhi : ∀ x : Fin k → Bool, x y = true → U.eval (List.ofFn x) = true → f x = true) :
    ∃ D : Circuit, Monotone2 D ∧
      D.size + (C.gates.filter (fun g => g.op.eval [true] = false)).length = C.size + U.size ∧
      ∀ x : Fin k → Bool, D.eval (List.ofFn x) = f x := by
  refine ⟨circD k C U, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact hU g h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      rw [List.mem_filter, List.mem_range] at hq
      obtain ⟨g0, hg0⟩ : ∃ g0, C.gates[q]? = some g0 := ⟨_, List.getElem?_eq_getElem hq.1⟩
      have hk := hq.2
      rw [keepC_some C q g0 hg0] at hk
      rcases op_cases C hC g0 (List.mem_of_getElem? hg0) with ⟨h1, -⟩ | ⟨-, h1⟩
      · refine ⟨?_, ?_⟩
        · simp only [mkD, hg0, Option.getD_some, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact h1
        · simp only [mkD, hg0, Option.getD_some, List.length_map]
          exact (hC g0 (List.mem_of_getElem? hg0)).2
      · rw [h1] at hk; cases hk
  · have h1 := count_keep C.gates (fun g => g.op.eval [true])
    have h2 : C.gates.filter (fun g => decide (g.op.eval [true] = false)) =
        C.gates.filter (fun g => !g.op.eval [true]) :=
      List.filter_congr (fun g _ => by cases g.op.eval [true] <;> rfl)
    have h3 : (circD k C U).size = lenD C U := circD_len k C U
    have h4 : C.size = C.gates.length := rfl
    rw [← h4] at h1
    rw [h2, h3]
    unfold lenD keepC
    omega
  · intro x
    rw [circD_eval]
    exact interp_value k f y C hC hnot hev x _ (hlo x) (hhi x)

def phi0 (k y : ℕ) (C : Circuit) (j : ℕ) : ℕ := if j = y then k + C.size else j

def mk0 (k y : ℕ) (C : Circuit) (q : ℕ) : Gate :=
  if keepC C q then
    ⟨((C.gates[q]?).getD dflt).op, ((C.gates[q]?).getD dflt).inputs.map
      (fun i => if i < k + q then phi0 k y C i else k + C.size)⟩
  else ⟨GateOp.and, []⟩

def circ0 (k y : ℕ) (C : Circuit) : Circuit := ⟨(List.range C.size).map (mk0 k y C), phi0 k y C C.output⟩

theorem circ0_len (k y : ℕ) (C : Circuit) : (circ0 k y C).gates.length = C.size := by
  simp [circ0]

theorem circ0_get (k y : ℕ) (C : Circuit) (q : ℕ) (hq : q < C.size) :
    (circ0 k y C).gates[q]? = some (mk0 k y C q) := by
  simp [circ0, hq]

theorem circ0_V (k y : ℕ) (C : Circuit) (hy : y < k) (xe : ℕ → Bool) :
    ∀ j, j < k + C.size → V (circ0 k y C).gates k xe (fun _ => none) (phi0 k y C j) =
      V C.gates k (Function.update xe y false) (ovN k C true) j := by
  have hCs : C.size = C.gates.length := rfl
  have hlen : k + (circ0 k y C).gates.length = k + C.size := by rw [circ0_len]
  apply embed
  intro j hj
  by_cases hjk : j < k
  · left
    have h2 : ovN k C true j = none := by simp [ovN]; omega
    by_cases hjy : j = y
    · subst hjy
      rw [show phi0 k j C j = k + C.size by simp [phi0], V_ge rfl (by rw [hlen]), V_input h2 hjk]
      simp
    · rw [show phi0 k y C j = j by simp [phi0, hjy], V_input rfl hjk, V_input h2 hjk,
        Function.update_of_ne hjy]
  have hjy : j ≠ y := by omega
  have hφ : phi0 k y C j = j := by simp [phi0, hjy]
  obtain ⟨g, hg⟩ : ∃ g, C.gates[j - k]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget := circ0_get k y C (j - k) (by omega)
  cases hkp : keepC C (j - k) with
  | false =>
    left
    have h2 : ovN k C true j = some true := by simp [ovN, hkp]; omega
    rw [hφ, V_forced h2, V_gate rfl (by omega) hget]
    simp [mk0, hkp, gv, GateOp.eval]
  | true =>
    right
    have h2 : ovN k C true j = none := by simp [ovN, hkp]
    refine ⟨h2, by omega, g, hg, by omega, ?_, ?_⟩
    · rw [hφ, hget, hlen]
      simp only [mk0, hkp, ite_true, hg, Option.getD_some]
      congr 2
      apply List.map_congr_left
      intro i _
      rw [Nat.add_sub_cancel' (by omega)]
    · intro i _ hij
      rw [hlen, hφ]
      by_cases hiy : i = y
      · right
        simp [phi0, hiy]
      · left
        simp [phi0, hiy]
        exact hij

theorem circ0_mono (k y : ℕ) (C : Circuit) (hC : FanInTwo C) : Monotone2 (circ0 k y C) := by
  intro g hg
  simp only [circ0, List.mem_map, List.mem_range] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨g0, hg0⟩ : ∃ g0, C.gates[q]? = some g0 := ⟨_, List.getElem?_eq_getElem hq⟩
  cases hkp : keepC C q with
  | false => simp [mk0, hkp]
  | true =>
    have hk := hkp
    rw [keepC_some C q g0 hg0] at hk
    rcases op_cases C hC g0 (List.mem_of_getElem? hg0) with ⟨h1, -⟩ | ⟨-, h1⟩
    · refine ⟨?_, ?_⟩
      · simp only [mk0, hkp, ite_true, hg0, Option.getD_some, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact h1
      · simp only [mk0, hkp, ite_true, hg0, Option.getD_some, List.length_map]
        exact (hC g0 (List.mem_of_getElem? hg0)).2
    · rw [h1] at hk; cases hk

theorem not_val (k : ℕ) (C : Circuit) (hC : FanInTwo C) (y : ℕ) (hy : y < k) (q : ℕ) (g : Gate)
    (hg : C.gates[q]? = some g) (hn : g.op.eval [true] = false) (hh : g.inputs.head? = some y)
    (xe : ℕ → Bool) : V C.gates k xe (fun _ => none) (k + q) = !(xe y) := by
  rcases op_cases C hC g (List.mem_of_getElem? hg) with ⟨-, h⟩ | ⟨hop, -⟩
  · rw [h] at hn; cases hn
  obtain ⟨t, ht⟩ : ∃ t, g.inputs = y :: t := by
    cases hi : g.inputs with
    | nil => rw [hi] at hh; cases hh
    | cons a t => rw [hi] at hh; cases hh; exact ⟨t, rfl⟩
  rw [V_gate rfl (by omega) (by rw [Nat.add_sub_cancel_left]; exact hg)]
  simp only [gv, hop, ht, GateOp.eval, List.map_cons, List.headD_cons]
  rw [ite_eq_left (by omega), V_input rfl hy]

theorem circ0_eval (k : ℕ) (f : (Fin k → Bool) → Bool) (y : Fin k) (C : Circuit) (hC : FanInTwo C)
    (hnot : ∀ g ∈ C.gates, g.op.eval [true] = false → g.inputs.head? = some y.val)
    (hev : ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) (x : Fin k → Bool) :
    (circ0 k y.val C).eval (List.ofFn x) = f (Function.update x y false) := by
  have hCs : C.size = C.gates.length := rfl
  have hI := interp_value k f y C hC hnot hev (Function.update x y false) true (fun _ _ => rfl)
    (fun h _ => by simp at h)
  rw [← hI, xext_update, eval_eq_V]
  show V (circ0 k y.val C).gates k (xext x) (fun _ => none) (phi0 k y.val C C.output) = _
  by_cases ho : C.output < k + C.size
  · exact circ0_V k y.val C y.isLt (xext x) C.output ho
  · have h1 : phi0 k y.val C C.output = C.output := by
      simp [phi0]; intro h; have := y.isLt; omega
    rw [h1, V_ge rfl (by rw [circ0_len]; omega), V_ge (by simp [ovN]; intro _ h; omega) (by omega)]

theorem two_cases (l : List ℕ) (hl : l.length ≤ 2) (v : ℕ) (hv : v ∈ l) :
    l = [v] ∨ l = [v, v] ∨ ∃ a, a ≠ v ∧ (l = [v, a] ∨ l = [a, v]) := by
  match l, hl, hv with
  | [a], _, hv =>
    simp only [List.mem_singleton] at hv
    subst hv
    exact Or.inl rfl
  | [a, b], _, hv =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    by_cases ha : a = v
    · by_cases hb : b = v
      · subst ha; subst hb; exact Or.inr (Or.inl rfl)
      · subst ha; exact Or.inr (Or.inr ⟨b, hb, Or.inl rfl⟩)
    · rcases hv with hv | hv
      · exact absurd hv.symm ha
      · subst hv; exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  | _ :: _ :: _ :: _, hl, _ => simp at hl

theorem col_true (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (hl : l.length ≤ 2)
    (v j : ℕ) (hv : v ∈ l) (hvj : v < j) :
    (∀ val : ℕ → Bool, val v = true → op.eval (l.map fun i => if i < j then val i else false) = val v) ∨
      ∃ a ∈ l, ∀ val : ℕ → Bool, val v = true →
        op.eval (l.map fun i => if i < j then val i else false) = if a < j then val a else false := by
  rcases two_cases l hl v hv with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · left; intro val hval; rcases hop with rfl | rfl <;> simp [GateOp.eval, hvj, hval]
  · left; intro val hval; rcases hop with rfl | rfl <;> simp [GateOp.eval, hvj, hval]
  · rcases hop with rfl | rfl
    · right; exact ⟨a, by simp, fun val hval => by simp [GateOp.eval, hvj, hval]⟩
    · left; intro val hval; simp [GateOp.eval, hvj, hval]
  · rcases hop with rfl | rfl
    · right; exact ⟨a, by simp, fun val hval => by simp [GateOp.eval, hvj, hval]⟩
    · left; intro val hval; simp [GateOp.eval, hvj, hval]

theorem col_false (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (hl : l.length ≤ 2)
    (v j : ℕ) (hv : v ∈ l) (hvj : v < j) :
    (∀ val : ℕ → Bool, val v = false → op.eval (l.map fun i => if i < j then val i else false) = false) ∨
      ∃ a ∈ l, a ≠ v ∧ ∀ val : ℕ → Bool, val v = false →
        op.eval (l.map fun i => if i < j then val i else false) = if a < j then val a else false := by
  rcases two_cases l hl v hv with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · left; intro val hval; rcases hop with rfl | rfl <;> simp [GateOp.eval, hvj, hval]
  · left; intro val hval; rcases hop with rfl | rfl <;> simp [GateOp.eval, hvj, hval]
  · rcases hop with rfl | rfl
    · left; intro val hval; simp [GateOp.eval, hvj, hval]
    · right; exact ⟨a, by simp, ha, fun val hval => by simp [GateOp.eval, hvj, hval]⟩
  · rcases hop with rfl | rfl
    · left; intro val hval; simp [GateOp.eval, hvj, hval]
    · right; exact ⟨a, by simp, ha, fun val hval => by simp [GateOp.eval, hvj, hval]⟩

theorem bool_pair (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (b : Bool) :
    op.eval [b, !b] = op.eval [true, false] ∧ op.eval [!b, b] = op.eval [true, false] := by
  rcases hop with rfl | rfl <;> cases b <;> simp [GateOp.eval]

theorem update_le {k : ℕ} (x : Fin k → Bool) (y : Fin k) : Function.update x y false ≤ x := by
  intro i
  by_cases hi : i = y
  · subst hi; simp
  · simp [Function.update_of_ne hi]

theorem bool_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha; revert h; cases b <;> simp

theorem indep_y (k : ℕ) (f : (Fin k → Bool) → Bool) (hf : Monotone f) (y : Fin k) (C : Circuit)
    (hC : FanInTwo C) (hev : ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x)
    (p : ℕ) (gN : Gate) (hgN : C.gates[p]? = some gN) (hnN : gN.op.eval [true] = false)
    (hhN : gN.inputs.head? = some y.val)
    (hops : ∀ q g, C.gates[q]? = some g → q ≠ p → g.op = GateOp.and ∨ g.op = GateOp.or)
    (qG : ℕ) (gG : Gate) (hgG : C.gates[qG]? = some gG) (hpG : p < qG) (hvG : k + p ∈ gG.inputs)
    (hno : ∀ q g, C.gates[q]? = some g → y.val ∈ g.inputs → q = p ∨ q = qG)
    (hout : C.output ≠ y.val) (x : Fin k → Bool) : f x = f (Function.update x y false) := by
  classical
  cases hx : x y with
  | false =>
    congr 1
    rw [← hx]
    exact (Function.update_eq_self y x).symm
  | true =>
  have hy := y.isLt
  have hGop := hops qG gG hgG (by omega)
  have hGlen := (hC gG (List.mem_of_getElem? hgG)).2
  let ovB : Bool → ℕ → Option Bool := fun b j =>
    if j = k + p then some b else
      if j = k + qG ∧ y.val ∈ gG.inputs then some (gG.op.eval [true, false]) else none
  have hforce : ∀ xe : ℕ → Bool, ∀ j c, ovB (!(xe y.val)) j = some c →
      V C.gates k xe (fun _ => none) j = c := by
    intro xe j c hj
    simp only [ovB] at hj
    split_ifs at hj with h1 h2
    · cases hj
      subst h1
      exact not_val k C hC y.val hy p gN hgN hnN hhN xe
    · cases hj
      obtain ⟨rfl, hyG⟩ := h2
      rw [V_gate rfl (by omega) (by rw [Nat.add_sub_cancel_left]; exact hgG)]
      have hN := not_val k C hC y.val hy p gN hgN hnN hhN xe
      rcases two_cases gG.inputs hGlen (k + p) hvG with h | h | ⟨a, ha, h | h⟩
      · rw [h] at hyG; simp at hyG; omega
      · rw [h] at hyG; simp at hyG; omega
      · have hay : a = y.val := by rw [h] at hyG; simp at hyG; omega
        subst hay
        simp only [gv, h, List.map_cons, List.map_nil]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), hN, V_input rfl hy]
        exact (bool_pair _ hGop _).2
      · have hay : a = y.val := by rw [h] at hyG; simp at hyG; omega
        subst hay
        simp only [gv, h, List.map_cons, List.map_nil]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), hN, V_input rfl hy]
        exact (bool_pair _ hGop _).1
  have hx1 : xext x y.val = true := by simp [xext, hx]
  have hx2 : xext (Function.update x y false) y.val = false := by rw [xext_update]; simp
  have h1 : f x = V C.gates k (xext x) (ovB false) C.output := by
    have := hforce (xext x)
    rw [hx1, Bool.not_true] at this
    rw [V_force _ _ _ _ this, ← eval_eq_V, hev]
  have h2 : V C.gates k (xext x) (ovB false) C.output =
      V C.gates k (xext (Function.update x y false)) (ovB false) C.output := by
    apply V_congr C.gates k _ _ _ y.val _ _ C.output hout
    · intro j hj
      rw [xext_update, Function.update_of_ne hj]
    · intro j g hj hkj hg hyg
      rcases hno (j - k) g hg hyg with h | h
      · simp only [ovB] at hj
        rw [ite_eq_left (by omega)] at hj
        exact absurd hj (by simp)
      · rw [h, hgG] at hg
        cases hg
        simp only [ovB] at hj
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, hyg⟩] at hj
        exact absurd hj (by simp)
  have h3 : V C.gates k (xext (Function.update x y false)) (ovB false) C.output = true →
      V C.gates k (xext (Function.update x y false)) (ovB true) C.output = true := by
    apply V_mono C.gates k _ _ _ _ (fun _ h => h)
    · intro j
      simp only [ovB]
      split_ifs <;> simp
    · intro j b1 b2 hb1 hb2 hb
      simp only [ovB] at hb1 hb2
      split_ifs at hb1 hb2
      · cases hb1; cases hb
      · cases hb1; cases hb2; exact hb
    · intro j g hj hkj hg
      apply hops (j - k) g hg
      intro h
      simp only [ovB] at hj
      rw [ite_eq_left (by omega)] at hj
      exact absurd hj (by simp)
  have h4 : V C.gates k (xext (Function.update x y false)) (ovB true) C.output =
      f (Function.update x y false) := by
    have := hforce (xext (Function.update x y false))
    rw [hx2, Bool.not_false] at this
    rw [V_force _ _ _ _ this, ← eval_eq_V, hev]
  have hle := hf (update_le x y)
  cases hfx : f x with
  | false =>
    rw [hfx] at hle
    revert hle
    cases f (Function.update x y false) <;> simp
  | true =>
    rw [hfx, h2] at h1
    rw [← h4, h3 h1.symm]

theorem eval_true_of_op (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or) : g.op.eval [true] = true := by
  rcases h with h | h <;> rw [h] <;> simp [GateOp.eval]

theorem ceiling (k : ℕ) (f : (Fin k → Bool) → Bool) (hf : Monotone f) (C : Circuit) (hC : FanInTwo C)
    (h1 : (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1)
    (hin : ∀ g ∈ C.gates, g.op.eval [true] = false → ∃ i : Fin k, g.inputs.head? = some i.val)
    (hev : ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2 * C.size - 3 ∧
      ∀ x : Fin k → Bool, D.eval (List.ofFn x) = f x := by
  classical
  have hCs : C.size = C.gates.length := rfl
  obtain ⟨p, gN, hgN, hPN⟩ := exists_of_len C.gates _ h1
  have hnN : gN.op.eval [true] = false := by simpa using hPN
  obtain ⟨y, hhN⟩ := hin gN (List.mem_of_getElem? hgN) hnN
  have hy := y.isLt
  have hp : p < C.size := lt_of_getElem_some hgN
  have hone : ∀ q g, C.gates[q]? = some g → g.op.eval [true] = false → q = p := fun q g hg hn =>
    uniq C.gates _ h1 q p g gN hg hgN (by simpa using hn) hPN
  have hops : ∀ q g, C.gates[q]? = some g → q ≠ p → g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro q g hg hq
    rcases op_cases C hC g (List.mem_of_getElem? hg) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (hone q g hg h) hq
  have hnot : ∀ g ∈ C.gates, g.op.eval [true] = false → g.inputs.head? = some y.val := by
    intro g hg hn
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    have := hone q g hq hn
    subst this
    rw [hgN] at hq
    cases hq
    exact hhN
  have hmon2 : ∀ q g, q ≠ p → C.gates[q]? = some g →
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
    fun q g hq hg => ⟨hops q g hg hq, (hC g (List.mem_of_getElem? hg)).2⟩

  have hfin : ∀ U : Circuit, Monotone2 U →
      (∀ x : Fin k → Bool, U.eval (List.ofFn x) = f (Function.update x y false)) →
      ∃ D : Circuit, Monotone2 D ∧ D.size + 1 = C.size + U.size ∧
        ∀ x : Fin k → Bool, D.eval (List.ofFn x) = f x := by
    intro U hU hUev
    obtain ⟨D, hD, hDs, hDev⟩ := interp k f y C hC hnot hev U hU
      (fun x hx hfx => by
        rw [hUev, show Function.update x y false = x by rw [← hx]; exact Function.update_eq_self y x]
        exact hfx)
      (fun x _ hu => by
        rw [hUev] at hu
        exact bool_of_le (hf (update_le x y)) hu)
    exact ⟨D, hD, by rw [h1] at hDs; exact hDs, hDev⟩

  by_cases hoy : C.output = y.val
  · refine ⟨⟨[], y.val⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
    rw [← hev, eval_eq_V, eval_eq_V]
    show V [] k (xext x) (fun _ => none) y.val = V C.gates k (xext x) (fun _ => none) C.output
    rw [hoy, V_input rfl hy, V_input rfl hy]

  by_cases hrd : ∃ qG gG, p < qG ∧ C.gates[qG]? = some gG ∧ k + p ∈ gG.inputs
  swap
  · by_cases hon : C.output = k + p
    · exfalso
      have e : ∀ x, f x = !(x y) := by
        intro x
        rw [← hev, eval_eq_V, hon, not_val k C hC y.val hy p gN hgN hnN hhN]
        simp [xext]
      have := hf (show (fun _ => false : Fin k → Bool) ≤ Function.update (fun _ => false) y true by
        intro i
        by_cases hi : i = y
        · subst hi; simp
        · simp [Function.update_of_ne hi])
      rw [e, e] at this
      simp only [Function.update_self, Bool.not_false, Bool.not_true] at this
      exact absurd this (by decide)
    · refine ⟨delC C k p (k + C.size), delC_mono C k p _ hmon2, ?_, fun x => ?_⟩
      · have := delC_size C k p (k + C.size) hp
        omega
      · rw [← hev, eval_eq_V, eval_eq_V]
        exact del_ren C.gates k p _ (xext x) hp (fun q g hg hm hq => absurd ⟨q, g, hq, hg, hm⟩ hrd)
          C.output (Or.inl hon)

  obtain ⟨qG, gG, hpG, hgG, hvG⟩ := hrd
  have hqG : qG < C.size := lt_of_getElem_some hgG
  have hGop := hops qG gG hgG (by omega)
  have hGlen := (hC gG (List.mem_of_getElem? hgG)).2
  have hU0len : (circ0 k y.val C).gates.length = C.size := circ0_len _ _ _
  have hU0m : Monotone2 (circ0 k y.val C) := circ0_mono k y.val C hC
  have hU0ev := circ0_eval k f y C hC hnot hev

  let W : (Fin k → Bool) → ℕ → Bool := fun x =>
    V C.gates k (Function.update (xext x) y.val false) (ovN k C true)
  have hVW : ∀ x j, j ≠ y.val → V (circ0 k y.val C).gates k (xext x) (fun _ => none) j = W x j := by
    intro x j hj
    by_cases hjs : j < k + C.size
    · have := circ0_V k y.val C hy (xext x) j hjs
      rwa [show phi0 k y.val C j = j by simp [phi0, hj]] at this
    · show V (circ0 k y.val C).gates k (xext x) (fun _ => none) j =
        V C.gates k (Function.update (xext x) y.val false) (ovN k C true) j
      rw [V_ge rfl (by omega), V_ge (ovN_ge k C true j (by omega)) (by omega)]
  have hkN : keepC C p = false := by rw [keepC_some C p gN hgN, hnN]
  have hWN : ∀ x, W x (k + p) = true := fun x =>
    V_forced (by simp only [ovN]; rw [ite_eq_left ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; exact hkN⟩])
  have hWy : ∀ x, W x y.val = false := by
    intro x
    simp only [W]
    rw [V_input (ovN_lt k C true y.val hy) hy]
    simp
  have hWg : ∀ x q g, C.gates[q]? = some g → q ≠ p → W x (k + q) = gv g (k + q) (W x) := by
    intro x q g hg hq
    have hk : keepC C q = true := by rw [keepC_some C q g hg]; exact eval_true_of_op g (hops q g hg hq)
    exact V_gate (by simp [ovN, hk]) (by omega) (by rw [Nat.add_sub_cancel_left]; exact hg)

  obtain ⟨rG, hrG⟩ : ∃ rG, (rG < k + qG ∧ rG ≠ y.val ∧ ∀ x, W x rG = W x (k + qG)) ∨
      (rG = k + C.size ∧ ∀ x, W x (k + qG) = false) := by
    rcases col_true gG.op hGop gG.inputs hGlen (k + p) (k + qG) hvG (by omega) with h | ⟨a, -, h⟩
    · exact ⟨k + p, Or.inl ⟨by omega, by omega, fun x => by
        rw [hWg x qG gG hgG (by omega), gv, h (W x) (hWN x)]⟩⟩
    · by_cases hay : a < k + qG ∧ a ≠ y.val
      · exact ⟨a, Or.inl ⟨hay.1, hay.2, fun x => by
          rw [hWg x qG gG hgG (by omega), gv, h (W x) (hWN x), ite_eq_left hay.1]⟩⟩
      · refine ⟨k + C.size, Or.inr ⟨rfl, fun x => ?_⟩⟩
        rw [hWg x qG gG hgG (by omega), gv, h (W x) (hWN x)]
        by_cases hlt : a < k + qG
        · rw [ite_eq_left hlt, show a = y.val by tauto, hWy]
        · rw [ite_eq_right hlt]
  have hGood : ∀ x : Fin k → Bool, Good (circ0 k y.val C).gates k qG rG (xext x) := by
    intro x
    rcases hrG with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1, ?_⟩
      rw [hVW x rG h2, hVW x (k + qG) (by omega), h3 x]
    · right
      refine ⟨by rw [hU0len]; omega, ?_⟩
      rw [hVW x _ (by omega), h2 x]
  have hU1size : (delC (circ0 k y.val C) k qG rG).size + 1 = C.size := by
    have := delC_size (circ0 k y.val C) k qG rG (by
      show qG < (circ0 k y.val C).gates.length
      rw [hU0len]; exact hqG)
    rw [this]
    exact hU0len
  have hU1m : Monotone2 (delC (circ0 k y.val C) k qG rG) :=
    delC_mono _ k qG rG (fun q g _ hg => mono_gate _ hU0m q g hg)
  have hU1V : ∀ (x : Fin k → Bool) (w : ℕ), V (delC (circ0 k y.val C) k qG rG).gates k (xext x) (fun _ => none) (ren k qG rG w) =
      V (circ0 k y.val C).gates k (xext x) (fun _ => none) w :=
    fun x w => del_ren _ k qG rG (xext x) (by rw [hU0len]; exact hqG) (fun _ _ _ _ _ => hGood x) w
      (Or.inr (hGood x))
  have hU1ev : ∀ x : Fin k → Bool,
      (delC (circ0 k y.val C) k qG rG).eval (List.ofFn x) = f (Function.update x y false) := by
    intro x
    rw [← hU0ev, eval_eq_V, eval_eq_V]
    exact hU1V x _
  by_cases hH : ∃ qH gH, C.gates[qH]? = some gH ∧ y.val ∈ gH.inputs ∧ qH ≠ p ∧ qH ≠ qG
  ·
    obtain ⟨qH, gH, hgH, hyH, hHp, hHG⟩ := hH
    have hqH : qH < C.size := lt_of_getElem_some hgH
    have hHop := hops qH gH hgH hHp
    have hHlen := (hC gH (List.mem_of_getElem? hgH)).2
    obtain ⟨qH', hren, hqH'⟩ : ∃ qH', ren k qG rG (k + qH) = k + qH' ∧
        ((qH < qG ∧ qH' = qH) ∨ (qG < qH ∧ qH' + 1 = qH)) := by
      by_cases h : qH < qG
      · exact ⟨qH, by unfold ren; rw [ite_eq_left (by omega)], Or.inl ⟨h, rfl⟩⟩
      · refine ⟨qH - 1, ?_, Or.inr ⟨by omega, by omega⟩⟩
        unfold ren
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
    have hU1len : (delC (circ0 k y.val C) k qG rG).gates.length + 1 = C.size := hU1size
    have hHval : ∀ x : Fin k → Bool, V (delC (circ0 k y.val C) k qG rG).gates k (xext x) (fun _ => none) (k + qH') =
        W x (k + qH) := fun x => by rw [← hren, hU1V, hVW x _ (by omega)]
    obtain ⟨rH, hGoodH⟩ : ∃ rH, ∀ x : Fin k → Bool, Good (delC (circ0 k y.val C) k qG rG).gates k qH' rH (xext x) := by
      rcases col_false gH.op hHop gH.inputs hHlen y.val (k + qH) hyH (by omega) with h | ⟨a, -, hay, h⟩
      · refine ⟨k + C.size, fun x => Or.inr ⟨by omega, ?_⟩⟩
        rw [hHval, hWg x qH gH hgH hHp, gv, h (W x) (hWy x)]
      · by_cases haq : a < k + qH
        · refine ⟨ren k qG rG a, fun x => ?_⟩
          have hval : V (delC (circ0 k y.val C) k qG rG).gates k (xext x) (fun _ => none) (ren k qG rG a) =
              V (delC (circ0 k y.val C) k qG rG).gates k (xext x) (fun _ => none) (k + qH') := by
            rw [hU1V, hVW x a hay, hHval, hWg x qH gH hgH hHp, gv, h (W x) (hWy x), ite_eq_left haq]
          by_cases hlt : ren k qG rG a < k + qH'
          · exact Or.inl ⟨hlt, hval⟩
          · have hak : a = k + qG ∧ rG = k + C.size ∧ ∀ x, W x (k + qG) = false := by
              unfold ren at hlt
              split_ifs at hlt with c1 c2
              · omega
              · rcases hrG with ⟨h1, -, -⟩ | ⟨h1, h2⟩
                · omega
                · exact ⟨c2, h1, h2⟩
              · omega
            right
            refine ⟨?_, ?_⟩
            · rw [show ren k qG rG a = rG by
                unfold ren; rw [ite_eq_right (by omega), ite_eq_left hak.1]]
              omega
            · rw [← hval, hU1V, hVW x a hay, hak.1, hak.2.2 x]
        · refine ⟨k + C.size, fun x => Or.inr ⟨by omega, ?_⟩⟩
          rw [hHval, hWg x qH gH hgH hHp, gv, h (W x) (hWy x), ite_eq_right haq]
    have hqH'' : qH' < (delC (circ0 k y.val C) k qG rG).gates.length := by omega
    have hU2size := delC_size (delC (circ0 k y.val C) k qG rG) k qH' rH hqH''
    have hU2m : Monotone2 (delC (delC (circ0 k y.val C) k qG rG) k qH' rH) :=
      delC_mono _ k qH' rH (fun q g _ hg => mono_gate _ hU1m q g hg)
    obtain ⟨D, hD, hDs, hDev⟩ := hfin (delC (delC (circ0 k y.val C) k qG rG) k qH' rH) hU2m (fun x => by
      rw [← hU1ev, eval_eq_V, eval_eq_V]
      exact del_ren _ k qH' rH (xext x) hqH'' (fun _ _ _ _ _ => hGoodH x) _ (Or.inr (hGoodH x)))
    exact ⟨D, hD, by omega, hDev⟩
  ·
    have hno : ∀ q g, C.gates[q]? = some g → y.val ∈ g.inputs → q = p ∨ q = qG := by
      intro q g hg hyg
      by_contra hc
      push Not at hc
      exact hH ⟨q, g, hg, hyg, hc.1, hc.2⟩
    refine ⟨delC (circ0 k y.val C) k qG rG, hU1m, by omega, fun x => ?_⟩
    rw [hU1ev, ← indep_y k f hf y C hC hev p gN hgN hnN hhN hops qG gG hgG hpG hvG hno hoy x]

theorem sharp : ∃ C : Circuit, FanInTwo C ∧ C.size = 2 ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧
    (∀ g ∈ C.gates, g.op.eval [true] = false → ∃ i : Fin 2, g.inputs.head? = some i.val) ∧
    Monotone (fun x : Fin 2 → Bool => x 0 && x 1) ∧
    (∀ x : Fin 2 → Bool, C.eval (List.ofFn x) = (x 0 && x 1)) ∧
    ¬ ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2 * C.size - 4 ∧
      ∀ x : Fin 2 → Bool, D.eval (List.ofFn x) = (x 0 && x 1) := by
  refine ⟨⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [0, 1]⟩], 3⟩, ?_, rfl, by decide, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp
  · intro g hg hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨0, rfl⟩
    · simp [GateOp.eval] at hn
  · intro a b h
    have h0 : a 0 ≤ b 0 := h 0
    have h1 : a 1 ≤ b 1 := h 1
    show (a 0 && a 1) ≤ (b 0 && b 1)
    revert h0 h1
    generalize a 0 = p0
    generalize a 1 = p1
    generalize b 0 = q0
    generalize b 1 = q1
    cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;> decide
  · decide
  · rintro ⟨⟨gs, o⟩, -, hs, hD⟩
    have hgs : gs = [] := List.eq_nil_of_length_eq_zero (by simpa [Circuit.size] using hs)
    subst hgs
    have e : ∀ x : Fin 2 → Bool, Circuit.eval ⟨[], o⟩ (List.ofFn x) = (List.ofFn x).getD o false :=
      fun x => rfl
    have h1 := hD ![true, false]
    have h2 := hD ![false, true]
    have h3 := hD ![true, true]
    rw [e] at h1 h2 h3
    rcases o with _ | _ | o
    · simp at h1
    · simp at h2
    · simp at h3

theorem ceiling136025 (n : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit) (hf : Monotone f)
    (hC : FanInTwo C) (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (h1 : PEqualNP.NotBracket.notCount C = 1)
    (hN : ∃ (N : Fin C.size) (i : Fin n), (C.gates.get N).op = GateOp.not ∧
      (C.gates.get N).inputs.head? = some i.val) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2 * C.size - 3 ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = f x := by
  have hiff : ∀ g ∈ C.gates, (g.op.eval [true] = false ↔ g.op = GateOp.not) := by
    intro g hg
    rcases op_cases C hC g hg with ⟨h, h2⟩ | ⟨h, h2⟩
    · rw [h2]
      constructor
      · intro h3; cases h3
      · intro h3; rcases h with h | h <;> rw [h] at h3 <;> cases h3
    · exact ⟨fun _ => h, fun _ => h2⟩
  unfold PEqualNP.NotBracket.notCount at h1
  have h1' : (C.gates.filter (fun g => decide (g.op.eval [true] = false))).length = 1 := by
    rw [← h1]
    congr 1
    exact List.filter_congr (fun g hg => decide_eq_decide.2 (hiff g hg))
  obtain ⟨N, i, hNo, hNi⟩ := hN
  apply ceiling n f hf C hC h1' _ hev
  intro g hg hn
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
  have hgN : C.gates[N.val]? = some (C.gates.get N) := List.getElem?_eq_getElem N.isLt
  have hqN := uniq C.gates _ h1' q N.val g (C.gates.get N) hq hgN (by simpa using hn)
    (by simpa using (hiff _ (List.mem_of_getElem? hgN)).2 hNo)
  subst hqN
  rw [hgN] at hq
  cases hq
  exact ⟨i, hNi⟩

end PEqualNP.Outside.L_meta_136025

theorem PEqualNP.Outside.L_meta_136025 :
    ∀ (n : Nat) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
      Monotone f → PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      PEqualNP.NotBracket.notCount C = 1 →
      (∃ (N : Fin C.size) (i : Fin n),
        (C.gates.get N).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧
        (C.gates.get N).inputs.head? = some i.val) →
      ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
        D.size ≤ 2 * C.size - 3 ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = f x :=
  fun n f C hf hC hev h1 hN => PEqualNP.Outside.L_meta_136025.ceiling136025 n f C hf hC hev h1 hN
