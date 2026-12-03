import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7723

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Computes (m : ℕ) (C : Circuit) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x

def restr {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (Fin.insertNth k c x)

def NonConst {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop := ∃ x y, f x ≠ f y

def IsSize (m : ℕ) (f : (Fin m → Bool) → Bool) (a : ℕ) : Prop :=
  True ∧ ∀ s, HasCircuitSize m f s → a ≤ s

def Rig (m : ℕ) (f : (Fin m → Bool) → Bool) (a : ℕ) : Prop :=
  IsSize m f a ∧ ∀ C : Circuit, FanInTwo C → C.size ≤ a → Computes m C f → Monotone2 C

def bk (a0 a1 : ℕ) : ℕ := max (min a0 a1 + 2) (max a0 a1 + 1)

def Row (m : ℕ) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ s : ℕ, HasCircuitSize m f s → ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ Computes m C f

def IsNot (C : Circuit) (p : ℕ) : Prop := ∃ g, C.gates[p]? = some g ∧ g.op = GateOp.not

def wv {m : ℕ} (C : Circuit) (x : Fin m → Bool) (w : ℕ) : Bool := (C.wires (List.ofFn x)).getD w false

inductive Live (C : Circuit) (m : ℕ) : ℕ → Prop
  | out : Live C m C.output
  | step {p w : ℕ} : Live C m (m + p) → (∃ g, C.gates[p]? = some g ∧ w ∈ g.inputs) → Live C m w

def Clean (m : ℕ) (C : Circuit) : Prop :=
  0 < C.size ∧ C.output = m + C.size - 1 ∧
  (∀ (j : ℕ) (g : Gate), C.gates[j]? = some g →
      (g.op = GateOp.not ∧ ∃ a, g.inputs = [a] ∧ a < m + j) ∨
      ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b, g.inputs = [a, b] ∧ a < b ∧ b < m + j)) ∧
  (∀ p, p < C.size → Live C m (m + p)) ∧
  (∀ p, p < C.size → ∀ b : Bool, ¬ ∀ x : Fin m → Bool, wv C x (m + p) = b) ∧
  (∀ p, p < C.size → ∀ w, w < m + p → ¬ ∀ x : Fin m → Bool, wv C x (m + p) = wv C x w)

def ConstW (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (w : ℕ) : Prop :=
  ∃ b : Bool, ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) w = b

def RC (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (p : ℕ) : Prop :=
  p < C.size ∧ ∃ g w, C.gates[p]? = some g ∧ w ∈ g.inputs ∧ ConstW n C k c w

open Classical in

noncomputable def RCset (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) : Finset ℕ :=
  (Finset.range C.size).filter (fun p => RC n C k c p)

theorem mem_RCset {n : ℕ} {C : Circuit} {k : Fin (n + 1)} {c : Bool} {p : ℕ} :
    p ∈ RCset n C k c ↔ RC n C k c p := by
  classical
  unfold RCset
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem fanInTwo_of_mono (C : Circuit) (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  refine ⟨?_, h2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  tauto

theorem mono_of_noNot (C : Circuit) (hC : FanInTwo C) (h : ¬ ∃ p, IsNot C p) : Monotone2 C := by
  intro g hg
  obtain ⟨hop, hlen⟩ := hC g hg
  refine ⟨?_, hlen⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd ⟨p, g, hp, h1⟩ h

theorem s1_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s1_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s1_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s1_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s1_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s1_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s1_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s1_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s1_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s1_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s1_cstep w g).length := by
      simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s1_cstep w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem s1_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s1_cstep x := rfl

theorem s1_wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [s1_wires_eq, s1_foldl_len]; rfl

theorem s1_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s1_wires_eq]; exact s1_foldl_stable _ _ _ hj

theorem s1_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s1_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s1_cstep (s1_cstep (l1.foldl s1_cstep x) g) := by
    rw [s1_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s1_cstep x).length = x.length + k := by rw [s1_foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl s1_cstep x).getD j false := by
    intro j hj
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s1_cstep x).getD i false) := by
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s1_cstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

def s1_gv (g : Gate) (j : ℕ) (val : ℕ → Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < j then val i else false)

def s1_V (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) : Bool :=
  match ov j with
  | some b => b
  | none =>
    if j < n then x j else
      match gs[j - n]? with
      | none => false
      | some g => g.op.eval (g.inputs.map fun i => if _h : i < j then s1_V gs n x ov i else false)
termination_by j

theorem s1_V_eq (gs : List Gate) (n : ℕ) (x : ℕ → Bool) (ov : ℕ → Option Bool) (j : ℕ) :
    s1_V gs n x ov j = match ov j with
      | some b => b
      | none => if j < n then x j else
          match gs[j - n]? with
          | none => false
          | some g => s1_gv g j (s1_V gs n x ov) := by
  rw [s1_V]
  rcases ov j with _ | b
  · simp only
    split_ifs
    · rfl
    · rcases gs[j - n]? with _ | g
      · rfl
      · simp only [s1_gv]
        congr 1
  · rfl

theorem s1_V_forced {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {b : Bool}
    (h : ov j = some b) : s1_V gs n x ov j = b := by
  rw [s1_V_eq, h]

theorem s1_V_input {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : j < n) : s1_V gs n x ov j = x j := by
  rw [s1_V_eq, h]; simp [hj]

theorem s1_V_gate {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ} {g : Gate}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = some g) : s1_V gs n x ov j = s1_gv g j (s1_V gs n x ov) := by
  rw [s1_V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem s1_V_none {gs : List Gate} {n : ℕ} {x : ℕ → Bool} {ov : ℕ → Option Bool} {j : ℕ}
    (h : ov j = none) (hj : n ≤ j) (hg : gs[j - n]? = none) : s1_V gs n x ov j = false := by
  rw [s1_V_eq, h]; simp [hg, show ¬ j < n by omega]

theorem s1_gv_congr (g : Gate) (j : ℕ) (val val' : ℕ → Bool) (h : ∀ i, i < j → val i = val' i) :
    s1_gv g j val = s1_gv g j val' := by
  simp only [s1_gv]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · exact h i hi
  · rfl

def s1_ext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false

theorem s1_wires_V (C : Circuit) (n : ℕ) (x : Fin n → Bool) (j0 : ℕ) :
    (C.wires (List.ofFn x)).getD j0 false = s1_V C.gates n (s1_ext x) (fun _ => none) j0 := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have key : ∀ j, (C.wires (List.ofFn x)).getD j false = s1_V C.gates n (s1_ext x) (fun _ => none) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j < n
    · rw [s1_wires_input _ _ _ (by omega), s1_V_input rfl hj, s1_getD_ofFn]
      simp [s1_ext, hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
      cases hg : C.gates[k]? with
      | none =>
        have hk : C.gates.length ≤ k := List.getElem?_eq_none_iff.mp hg
        rw [s1_getD_ge _ _ _ (by rw [s1_wires_len, hlen]; exact Nat.add_le_add_left hk n),
          s1_V_none rfl (by omega) (by simpa using hg)]
      | some g =>
        have e := s1_wires_gate C (List.ofFn x) k g hg
        rw [hlen] at e
        rw [e, s1_V_gate rfl (by omega) (by simpa using hg)]
        simp only [s1_gv]
        congr 1
        apply List.map_congr_left
        intro i _
        split_ifs with hi
        · exact ih i hi
        · rfl
  exact key j0

theorem s1_eval_eq_V (C : Circuit) (n : ℕ) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = s1_V C.gates n (s1_ext x) (fun _ => none) C.output :=
  s1_wires_V C n x C.output

def s1_ren (m p r i : ℕ) : ℕ := if i < m + p then i else if i = m + p then r else i - 1

def s1_relab (m p r : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (s1_ren m p r)⟩

def s1_del (gs : List Gate) (m p r : ℕ) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map (s1_relab m p r)

theorem s1_del_len (gs : List Gate) (m p r : ℕ) (hp : p < gs.length) :
    (s1_del gs m p r).length + 1 = gs.length := by
  simp only [s1_del, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

theorem s1_del_lt (gs : List Gate) (m p r j : ℕ) (hp : p < gs.length) (hj : j < p) :
    (s1_del gs m p r)[j]? = gs[j]? := by
  unfold s1_del
  rw [List.getElem?_append_left (by simp only [List.length_take]; omega)]
  simp [hj]

theorem s1_del_ge (gs : List Gate) (m p r j : ℕ) (hp : p < gs.length) (hj : p ≤ j) :
    (s1_del gs m p r)[j]? = (gs[j + 1]?).map (s1_relab m p r) := by
  unfold s1_del
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega)]
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop]
  congr 2
  omega

def s1_Good (gs : List Gate) (m p r : ℕ) (x : ℕ → Bool) : Prop :=
  (r < m + p ∧ s1_V gs m x (fun _ => none) r = s1_V gs m x (fun _ => none) (m + p)) ∨
    (m + gs.length ≤ r + 1 ∧ s1_V gs m x (fun _ => none) (m + p) = false)

theorem s1_del_V (gs : List Gate) (m p r : ℕ) (x : ℕ → Bool) (hp : p < gs.length)
    (hr : ∀ q g, gs[q]? = some g → m + p ∈ g.inputs → p < q → s1_Good gs m p r x) (w : ℕ) :
    s1_V (s1_del gs m p r) m x (fun _ => none) w =
      s1_V gs m x (fun _ => none) (if w < m + p then w else w + 1) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases hwm : w < m
  · rw [ite_eq_left (by omega), s1_V_input rfl hwm, s1_V_input rfl hwm]
  by_cases hwp : w < m + p
  · rw [ite_eq_left hwp]
    have hg := s1_del_lt gs m p r (w - m) hp (by omega)
    cases hq : gs[w - m]? with
    | none => rw [s1_V_none rfl (by omega) (by rw [hg, hq]), s1_V_none rfl (by omega) hq]
    | some g =>
      rw [s1_V_gate rfl (by omega) (by rw [hg, hq]), s1_V_gate rfl (by omega) hq]
      apply s1_gv_congr
      intro i hi
      have := ih i hi
      rw [ite_eq_left (by omega)] at this
      exact this
  · rw [ite_eq_right hwp]
    have hg := s1_del_ge gs m p r (w - m) hp (by omega)
    have hidx : w + 1 - m = w - m + 1 := by omega
    cases hq : gs[w - m + 1]? with
    | none =>
      rw [s1_V_none rfl (by omega) (by rw [hg, hq]; rfl), s1_V_none rfl (by omega) (by rw [hidx, hq])]
    | some g =>
      have hg' : (s1_del gs m p r)[w - m]? = some (s1_relab m p r g) := by rw [hg, hq]; rfl
      have hlt : w - m < (s1_del gs m p r).length := s1_lt_of_getElem_some hg'
      have hlen := s1_del_len gs m p r hp
      rw [s1_V_gate rfl (by omega) hg', s1_V_gate rfl (by omega) (by rw [hidx, hq])]
      simp only [s1_gv, s1_relab, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]
      by_cases h1 : i < m + p
      · rw [show s1_ren m p r i = i by simp [s1_ren, h1], ite_eq_left (by omega : i < w),
          ite_eq_left (by omega : i < w + 1), ih i (by omega), ite_eq_left h1]
      · by_cases h2 : i = m + p
        · subst h2
          rw [show s1_ren m p r (m + p) = r by simp [s1_ren], ite_eq_left (by omega : m + p < w + 1)]
          rcases hr (w - m + 1) g hq hi (by omega) with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
          · rw [ite_eq_left (by omega : r < w), ih r (by omega), ite_eq_left hr1, hr2]
          · rw [ite_eq_right (by omega : ¬ r < w), hr2]
        · rw [show s1_ren m p r i = i - 1 by simp [s1_ren, h1, h2]]
          by_cases h3 : i < w + 1
          · rw [ite_eq_left (by omega : i - 1 < w), ite_eq_left h3, ih (i - 1) (by omega),
              ite_eq_right (by omega : ¬ i - 1 < m + p)]
            congr 1
            omega
          · rw [ite_eq_right (by omega : ¬ i - 1 < w), ite_eq_right h3]

theorem s1_shrink {m : ℕ} {f : (Fin m → Bool) → Bool} (D : Circuit) (hD : FanInTwo D)
    (hev : Computes m D f) (hopt : ∀ s, HasCircuitSize m f s → D.size ≤ s) (p r : ℕ)
    (hp : p < D.size)
    (hr : ∀ x : Fin m → Bool, ∀ q g, D.gates[q]? = some g → m + p ∈ g.inputs → p < q →
      s1_Good D.gates m p r (s1_ext x))
    (ho : D.output ≠ m + p ∨ ∀ x : Fin m → Bool, s1_Good D.gates m p r (s1_ext x)) : False := by
  have hp' : p < D.gates.length := hp
  have hlen := s1_del_len D.gates m p r hp'
  let E : Circuit := ⟨s1_del D.gates m p r, s1_ren m p r D.output⟩
  have hE : FanInTwo E := by
    intro g hg
    simp only [E, s1_del, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g0, hg0, rfl⟩
    · exact hD g (List.mem_of_mem_take hg)
    · have := hD g0 (List.mem_of_mem_drop hg0)
      simpa [s1_relab] using this
  have hEv : ∀ x : Fin m → Bool, E.eval (List.ofFn x) = f x := by
    intro x
    rw [← hev x, s1_eval_eq_V, s1_eval_eq_V]
    show s1_V (s1_del D.gates m p r) m (s1_ext x) (fun _ => none) (s1_ren m p r D.output) = _
    rw [s1_del_V D.gates m p r (s1_ext x) hp' (hr x)]
    unfold s1_ren
    by_cases h1 : D.output < m + p
    · rw [ite_eq_left h1, ite_eq_left h1]
    · by_cases h2 : D.output = m + p
      · rw [ite_eq_right h1, ite_eq_left h2]
        have hg : s1_Good D.gates m p r (s1_ext x) := by
          rcases ho with ho | ho
          · exact absurd h2 ho
          · exact ho x
        rw [h2]
        rcases hg with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · rw [ite_eq_left hr1, hr2]
        · rw [ite_eq_right (by omega), hr2]
          exact s1_V_none rfl (by omega) (List.getElem?_eq_none (by omega))
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]
        congr 1
        omega
  have := hopt E.size ⟨E, hE, le_rfl, hEv⟩
  change D.gates.length ≤ (s1_del D.gates m p r).length at this
  omega

def s1_nrm : Gate → Gate
  | ⟨GateOp.not, l⟩ => ⟨GateOp.not, l.take 1⟩
  | ⟨GateOp.and, [a, b]⟩ => if b < a then ⟨GateOp.and, [b, a]⟩ else ⟨GateOp.and, [a, b]⟩
  | ⟨GateOp.or, [a, b]⟩ => if b < a then ⟨GateOp.or, [b, a]⟩ else ⟨GateOp.or, [a, b]⟩
  | g => g

theorem s1_nrm_gv (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (j : ℕ) (val : ℕ → Bool) : s1_gv (s1_nrm g) j val = s1_gv g j val := by
  obtain ⟨op, l⟩ := g
  simp only at hop
  rcases hop with rfl | rfl | rfl <;>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp only [s1_nrm, s1_gv, GateOp.eval] <;>
    (try split_ifs) <;> simp [Bool.and_comm, Bool.or_comm]

theorem s1_nrm_props (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hl : g.inputs.length ≤ 2) :
    (s1_nrm g).op = g.op ∧ (s1_nrm g).inputs.length ≤ 2 ∧
      ((s1_nrm g).op = GateOp.not → (s1_nrm g).inputs.length ≤ 1) ∧
      ∀ a b, (s1_nrm g).inputs = [a, b] → a ≤ b := by
  obtain ⟨op, l⟩ := g
  simp only at hop hl
  rcases hop with rfl | rfl | rfl <;>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp only [s1_nrm, List.length_cons, List.length_nil] at hl ⊢ <;>
    (try split_ifs) <;> simp <;> omega

theorem s1_V_map (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (n : ℕ) (x : ℕ → Bool) (j : ℕ) :
    s1_V (gs.map s1_nrm) n x (fun _ => none) j = s1_V gs n x (fun _ => none) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < n
  · rw [s1_V_input rfl hj, s1_V_input rfl hj]
  · cases hg : gs[j - n]? with
    | none => rw [s1_V_none rfl (by omega) hg, s1_V_none rfl (by omega) (by simp [hg])]
    | some g =>
      rw [s1_V_gate rfl (by omega) hg,
        s1_V_gate rfl (by omega) (by simp [hg] : (gs.map s1_nrm)[j - n]? = some (s1_nrm g)),
        s1_nrm_gv g (hops g (List.mem_of_getElem? hg))]
      exact s1_gv_congr _ _ _ _ (fun i hi => ih i hi)

theorem s1_read_true (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hl : g.inputs.length ≤ 2) (hn : g.op = GateOp.not → g.inputs.length ≤ 1) (j t : ℕ)
    (ht : t < j) (hmem : t ∈ g.inputs) :
    (∃ c, ∀ val : ℕ → Bool, val t = true → s1_gv g j val = c) ∨
      (∃ b < j, ∀ val : ℕ → Bool, val t = true → s1_gv g j val = val b) := by
  obtain ⟨op, l⟩ := g
  simp only at hop hl hn hmem
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hmem
  · simp only [List.mem_singleton] at hmem
    subst hmem
    rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨true, fun val h => by simp [s1_gv, GateOp.eval, ht, h]⟩
    · exact Or.inl ⟨true, fun val h => by simp [s1_gv, GateOp.eval, ht, h]⟩
    · exact Or.inl ⟨false, fun val h => by simp [s1_gv, GateOp.eval, ht, h]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hop with rfl | rfl | rfl
    · rcases hmem with rfl | rfl
      · by_cases hb : b < j
        · exact Or.inr ⟨b, hb, fun val h => by simp [s1_gv, GateOp.eval, ht, hb, h]⟩
        · exact Or.inl ⟨false, fun val h => by simp [s1_gv, GateOp.eval, ht, hb, h]⟩
      · by_cases ha : a < j
        · exact Or.inr ⟨a, ha, fun val h => by simp [s1_gv, GateOp.eval, ht, ha, h]⟩
        · exact Or.inl ⟨false, fun val h => by simp [s1_gv, GateOp.eval, ht, ha, h]⟩
    · rcases hmem with rfl | rfl
      · exact Or.inl ⟨true, fun val h => by simp [s1_gv, GateOp.eval, ht, h]⟩
      · exact Or.inl ⟨true, fun val h => by simp [s1_gv, GateOp.eval, ht, h]⟩
    · simp at hn
  · simp at hl

theorem s1_shape (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hl : g.inputs.length ≤ 2) (hn : g.op = GateOp.not → g.inputs.length ≤ 1)
    (hs : ∀ a b, g.inputs = [a, b] → a ≤ b) (j : ℕ)
    (hc : ¬ ((g.op = GateOp.not ∧ ∃ a, g.inputs = [a] ∧ a < j) ∨
      ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b, g.inputs = [a, b] ∧ a < b ∧ b < j))) :
    (∃ c, ∀ val : ℕ → Bool, s1_gv g j val = c) ∨ (∃ b < j, ∀ val : ℕ → Bool, s1_gv g j val = val b) := by
  obtain ⟨op, l⟩ := g
  simp only at hop hl hn hs hc
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨true, fun val => by simp [s1_gv, GateOp.eval]⟩
    · exact Or.inl ⟨false, fun val => by simp [s1_gv, GateOp.eval]⟩
    · exact Or.inl ⟨true, fun val => by simp [s1_gv, GateOp.eval]⟩
  · rcases hop with rfl | rfl | rfl
    · by_cases ha : a < j
      · exact Or.inr ⟨a, ha, fun val => by simp [s1_gv, GateOp.eval, ha]⟩
      · exact Or.inl ⟨false, fun val => by simp [s1_gv, GateOp.eval, ha]⟩
    · by_cases ha : a < j
      · exact Or.inr ⟨a, ha, fun val => by simp [s1_gv, GateOp.eval, ha]⟩
      · exact Or.inl ⟨false, fun val => by simp [s1_gv, GateOp.eval, ha]⟩
    · by_cases ha : a < j
      · exact absurd (Or.inl ⟨rfl, a, rfl, ha⟩) hc
      · exact Or.inl ⟨true, fun val => by simp [s1_gv, GateOp.eval, ha]⟩
  · have hab := hs a b rfl
    rcases hop with rfl | rfl | rfl
    · by_cases hb : b < j
      · have hab' : a = b := by
          by_contra hne
          exact hc (Or.inr ⟨Or.inl rfl, a, b, rfl, by omega, hb⟩)
        subst hab'
        exact Or.inr ⟨a, hb, fun val => by simp [s1_gv, GateOp.eval, hb]⟩
      · exact Or.inl ⟨false, fun val => by simp [s1_gv, GateOp.eval, hb]⟩
    · by_cases hb : b < j
      · have hab' : a = b := by
          by_contra hne
          exact hc (Or.inr ⟨Or.inr rfl, a, b, rfl, by omega, hb⟩)
        subst hab'
        exact Or.inr ⟨a, hb, fun val => by simp [s1_gv, GateOp.eval, hb]⟩
      · by_cases ha : a < j
        · exact Or.inr ⟨a, ha, fun val => by simp [s1_gv, GateOp.eval, ha, hb]⟩
        · exact Or.inl ⟨false, fun val => by simp [s1_gv, GateOp.eval, ha, hb]⟩
    · simp at hn
  · simp at hl

theorem s1_clean (m : ℕ) (f : (Fin m → Bool) → Bool) (hnc : NonConst f)
    (hnp : ∀ i : Fin m, ∃ x, f x ≠ x i) (D : Circuit) (hD : FanInTwo D)
    (hP : ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g →
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 ∧
      (g.op = GateOp.not → g.inputs.length ≤ 1) ∧ ∀ a b, g.inputs = [a, b] → a ≤ b)
    (hev : Computes m D f) (hopt : ∀ s, HasCircuitSize m f s → D.size ≤ s) : Clean m D := by
  classical
  have hgate : ∀ q g, D.gates[q]? = some g → ∀ x : Fin m → Bool,
      s1_V D.gates m (s1_ext x) (fun _ => none) (m + q) =
        s1_gv g (m + q) (s1_V D.gates m (s1_ext x) (fun _ => none)) :=
    fun q g hg x => s1_V_gate rfl (by omega) (by rw [Nat.add_sub_cancel_left]; exact hg)
  have hlt : ∀ q g, D.gates[q]? = some g → q < D.size := fun q g hg => s1_lt_of_getElem_some hg

  have hA1 : ∀ p, p < D.size →
      ¬ ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) = false := by
    intro p hp h
    have hr : ∀ x : Fin m → Bool, s1_Good D.gates m p (m + D.gates.length) (s1_ext x) :=
      fun x => Or.inr ⟨by omega, h x⟩
    exact s1_shrink D hD hev hopt p _ hp (fun x _ _ _ _ _ => hr x) (Or.inr hr)
  have hA2 : ∀ p, p < D.size → ∀ w, w < m + p →
      ¬ ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) =
        s1_V D.gates m (s1_ext x) (fun _ => none) w := by
    intro p hp w hw h
    have hr : ∀ x : Fin m → Bool, s1_Good D.gates m p w (s1_ext x) :=
      fun x => Or.inl ⟨hw, (h x).symm⟩
    exact s1_shrink D hD hev hopt p _ hp (fun x _ _ _ _ _ => hr x) (Or.inr hr)

  have hB : ∀ p, p < D.size →
      ¬ ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) = true := by
    by_contra hne
    push Not at hne
    let S := (Finset.range D.size).filter
      (fun p => ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) = true)
    have hS : S.Nonempty := by
      obtain ⟨p, hp, h⟩ := hne
      exact ⟨p, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hp, h⟩⟩
    have hpS := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
    obtain ⟨hp, hpt⟩ := hpS
    apply s1_shrink D hD hev hopt (S.max' hS) (m + D.gates.length) hp
    · intro x q g hg hmem hpq
      exfalso
      have hq := hlt q g hg
      obtain ⟨hop, hl, hn, -⟩ := hP q g hg
      rcases s1_read_true g hop hl hn (m + q) (m + S.max' hS) (by omega) hmem with
        ⟨c, hc⟩ | ⟨b, hb, hc⟩
      · have hconst : ∀ x : Fin m → Bool,
            s1_V D.gates m (s1_ext x) (fun _ => none) (m + q) = c :=
          fun x => by rw [hgate q g hg x]; exact hc _ (hpt x)
        cases c
        · exact hA1 q hq hconst
        · have hqS : q ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hq, hconst⟩
          have := S.le_max' q hqS
          omega
      · exact hA2 q hq b hb (fun x => by rw [hgate q g hg x]; exact hc _ (hpt x))
    · left
      intro ho
      obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      rw [← hev x, ← hev y, s1_eval_eq_V, s1_eval_eq_V, ho, hpt x, hpt y]

  have hL : ∀ p, p < D.size → Live D m (m + p) := by
    by_contra hne
    push Not at hne
    let S := (Finset.range D.size).filter (fun p => ¬ Live D m (m + p))
    have hS : S.Nonempty := by
      obtain ⟨p, hp, h⟩ := hne
      exact ⟨p, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hp, h⟩⟩
    have hpS := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
    obtain ⟨hp, hpl⟩ := hpS
    apply s1_shrink D hD hev hopt (S.max' hS) (m + D.gates.length) hp
    · intro x q g hg hmem hpq
      exfalso
      have hq := hlt q g hg
      by_cases hl : Live D m (m + q)
      · exact hpl (Live.step hl ⟨g, hg, hmem⟩)
      · have hqS : q ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hq, hl⟩
        have := S.le_max' q hqS
        omega
    · left
      intro ho
      apply hpl
      rw [← ho]
      exact Live.out

  have hSh : ∀ (j : ℕ) (g : Gate), D.gates[j]? = some g →
      (g.op = GateOp.not ∧ ∃ a, g.inputs = [a] ∧ a < m + j) ∨
      ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b, g.inputs = [a, b] ∧ a < b ∧ b < m + j) := by
    intro j g hg
    by_contra hn
    have hj := hlt j g hg
    obtain ⟨hop, hl, hnn, hs⟩ := hP j g hg
    rcases s1_shape g hop hl hnn hs (m + j) hn with ⟨c, hc⟩ | ⟨b, hb, hc⟩
    · have hconst : ∀ x : Fin m → Bool,
          s1_V D.gates m (s1_ext x) (fun _ => none) (m + j) = c :=
        fun x => by rw [hgate j g hg x]; exact hc _
      cases c
      · exact hA1 j hj hconst
      · exact hB j hj hconst
    · exact hA2 j hj b hb (fun x => by rw [hgate j g hg x]; exact hc _)
  have hback : ∀ (j : ℕ) (g : Gate), D.gates[j]? = some g → ∀ a ∈ g.inputs, a < m + j := by
    intro j g hg a ha
    rcases hSh j g hg with ⟨-, a', h1, h2⟩ | ⟨-, a', b', h1, h2, h3⟩
    · rw [h1, List.mem_singleton] at ha
      omega
    · rw [h1] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega

  have hge : m ≤ D.output := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hnp ⟨D.output, h⟩
    apply hx
    rw [← hev x, s1_eval_eq_V, s1_V_input rfl h]
    simp [s1_ext, h]
  have hout : D.output < m + D.size := by
    by_contra h
    push Not at h
    have hsz : D.size = D.gates.length := rfl
    have h0 : ∀ x : Fin m → Bool, f x = false := by
      intro x
      rw [← hev x, s1_eval_eq_V]
      exact s1_V_none rfl hge (List.getElem?_eq_none (by omega))
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [h0 x, h0 y])
  have hpos : 0 < D.size := by omega
  have hlast : D.output = m + D.size - 1 := by
    have hl := hL (D.size - 1) (by omega)
    have key : ∀ w, Live D m w → w = D.output ∨ w < m + D.size - 1 := by
      intro w hw
      induction hw with
      | out => exact Or.inl rfl
      | step _ hex _ =>
        obtain ⟨g, hg, hmem⟩ := hex
        have h1 := hback _ g hg _ hmem
        have h2 := hlt _ g hg
        exact Or.inr (by omega)
    rcases key _ hl with h | h <;> omega
  refine ⟨hpos, hlast, hSh, hL, ?_, ?_⟩
  · intro p hp b h
    have h' : ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) = b :=
      fun x => by rw [← s1_wires_V]; exact h x
    cases b
    · exact hA1 p hp h'
    · exact hB p hp h'
  · intro p hp w hw h
    exact hA2 p hp w hw (fun x => by rw [← s1_wires_V, ← s1_wires_V]; exact h x)

theorem optimal_clean (m : ℕ) (f : (Fin m → Bool) → Bool) (hnc : NonConst f)
    (hnp : ∀ i : Fin m, ∃ x, f x ≠ x i) (C : Circuit)
    (hC : FanInTwo C) (hev : Computes m C f) (hopt : ∀ s, HasCircuitSize m f s → C.size ≤ s) :
    ∃ C' : Circuit, Clean m C' ∧ Computes m C' f ∧ C'.size = C.size ∧
      ((∃ p, IsNot C p) → ∃ p, IsNot C' p) := by
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have := (hC g hg).1
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  let D : Circuit := ⟨C.gates.map s1_nrm, C.output⟩
  have hsz : D.size = C.size := by simp [D, Circuit.size]
  have hevD : Computes m D f := by
    intro x
    rw [← hev x, s1_eval_eq_V, s1_eval_eq_V]
    exact s1_V_map C.gates hops m (s1_ext x) C.output
  have hP : ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g →
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 ∧
      (g.op = GateOp.not → g.inputs.length ≤ 1) ∧ ∀ a b, g.inputs = [a, b] → a ≤ b := by
    intro q g hg
    simp only [D, List.getElem?_map] at hg
    cases hq : C.gates[q]? with
    | none => simp [hq] at hg
    | some g0 =>
      rw [hq, Option.map_some] at hg
      cases hg
      have hg0 := List.mem_of_getElem? hq
      obtain ⟨h1, h2, h3, h4⟩ := s1_nrm_props g0 (hops g0 hg0) (hC g0 hg0).2
      exact ⟨h1 ▸ hops g0 hg0, h2, h3, h4⟩
  have hD : FanInTwo D := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨h1, h2, -, -⟩ := hP q g hq
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact h1
  refine ⟨D, s1_clean m f hnc hnp D hD hP hevD (by rw [hsz]; exact hopt), hevD, hsz, ?_⟩
  rintro ⟨p, g, hg, hop⟩
  have hg0 := List.mem_of_getElem? hg
  refine ⟨p, s1_nrm g, by simp [D, hg], ?_⟩
  rw [(s1_nrm_props g (hops g hg0) (hC g hg0).2).1, hop]

theorem s2_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s2_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s2_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s2_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s2_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s2_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s2_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s2_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s2_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s2_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s2_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s2_cstep w g).length := by
      simp only [s2_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s2_cstep w g) hlen]
    exact s2_getD_app_lt _ _ _ _ hi

theorem s2_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s2_cstep x := rfl

theorem s2_wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [s2_wires_eq, s2_foldl_len]; rfl

theorem s2_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s2_wires_eq]; exact s2_foldl_stable _ _ _ hj

theorem s2_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s2_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s2_cstep (s2_cstep (l1.foldl s2_cstep x) g) := by
    rw [s2_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s2_cstep x).length = x.length + k := by rw [s2_foldl_len, hl1]
  have key : ∀ j, j < x.length + k →
      (C.wires x).getD j false = (l1.foldl s2_cstep x).getD j false := by
    intro j hj
    rw [hw, s2_foldl_stable _ _ _
      (by simp only [s2_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s2_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s2_cstep x).getD i false) := by
    rw [hw, s2_foldl_stable _ _ _
      (by simp only [s2_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s2_cstep]
    rw [s2_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s2_getD_ge _ _ _ (by omega)

theorem s2_gate_val {m : ℕ} (C : Circuit) (y : Fin m → Bool) (q : ℕ) (g : Gate)
    (hg : C.gates[q]? = some g) (hin : ∀ i ∈ g.inputs, i < m + q) :
    wv C y (m + q) = g.op.eval (g.inputs.map (wv C y)) := by
  have h := s2_wires_gate C (List.ofFn y) q g hg
  rw [List.length_ofFn] at h
  unfold wv
  rw [h]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [ite_eq_left (hin j hj)]

theorem s2_wv_input {m : ℕ} (C : Circuit) (y : Fin m → Bool) (r : ℕ) (hr : r < m) :
    wv C y r = y ⟨r, hr⟩ := by
  unfold wv
  rw [s2_wires_input _ _ _ (by simpa using hr), s2_getD_ofFn, dite_eq_left hr]

theorem s2_wv_ge {m : ℕ} (C : Circuit) (y : Fin m → Bool) (w : ℕ) (h : m + C.size ≤ w) :
    wv C y w = false := by
  unfold wv
  exact s2_getD_ge _ _ _ (by rw [s2_wires_len, List.length_ofFn]; exact h)

theorem s2_clean_in {m : ℕ} {C : Circuit} (hcl : Clean m C) {q : ℕ} {g : Gate}
    (hg : C.gates[q]? = some g) : ∀ i ∈ g.inputs, i < m + q := by
  intro i hi
  rcases hcl.2.2.1 q g hg with ⟨-, a, ha, hlt⟩ | ⟨-, a, b, hab, h1, h2⟩
  · rw [ha] at hi; simp at hi; omega
  · rw [hab] at hi; simp at hi; omega

theorem s2_constW_k (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) : ConstW n C k c k.val := by
  refine ⟨c, fun x => ?_⟩
  rw [s2_wv_input _ _ _ k.isLt]
  simp

theorem s2_nc_of_eq {n : ℕ} {C : Circuit} {k : Fin (n + 1)} {c : Bool} {u v : ℕ}
    (h : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) u = wv C (Fin.insertNth k c x) v)
    (hu : ¬ ConstW n C k c u) : ¬ ConstW n C k c v := by
  rintro ⟨b, hb⟩
  exact hu ⟨b, fun x => (h x).trans (hb x)⟩

theorem s2_rc_copy (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (hcl : Clean (n + 1) C) (q : ℕ)
    (hrc : RC n C k c q) (hnc : ¬ ConstW n C k c (n + 1 + q)) :
    ∃ v, v < n + 1 + q ∧ ¬ ConstW n C k c v ∧
      ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) v = wv C (Fin.insertNth k c x) (n + 1 + q) := by
  obtain ⟨-, g, w, hg, hw, b0, hb0⟩ := hrc
  have hval := fun x : Fin n → Bool =>
    s2_gate_val C (Fin.insertNth k c x) q g hg (s2_clean_in hcl hg)
  rcases hcl.2.2.1 q g hg with ⟨hop, a, ha, -⟩ | ⟨hop, a, b, hab, h1, h2⟩
  · exfalso
    rw [ha] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    apply hnc
    refine ⟨!b0, fun x => ?_⟩
    rw [hval x, ha, hop]
    simp [GateOp.eval, hb0 x]
  · rw [hab] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hv2 : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) (n + 1 + q) =
        g.op.eval [wv C (Fin.insertNth k c x) a, wv C (Fin.insertNth k c x) b] := by
      intro x; rw [hval x, hab]; rfl
    rcases hw with rfl | rfl
    ·
      have hid : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) (n + 1 + q) =
          g.op.eval [b0, wv C (Fin.insertNth k c x) b] := by
        intro x; rw [hv2 x, hb0 x]
      rcases hop with hop | hop <;> cases b0
      · exact absurd ⟨false, fun x => by rw [hid x, hop]; simp [GateOp.eval]⟩ hnc
      · have he : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) b =
            wv C (Fin.insertNth k c x) (n + 1 + q) := by
          intro x; rw [hid x, hop]; simp [GateOp.eval]
        exact ⟨b, by omega, s2_nc_of_eq (fun x => (he x).symm) hnc, he⟩
      · have he : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) b =
            wv C (Fin.insertNth k c x) (n + 1 + q) := by
          intro x; rw [hid x, hop]; simp [GateOp.eval]
        exact ⟨b, by omega, s2_nc_of_eq (fun x => (he x).symm) hnc, he⟩
      · exact absurd ⟨true, fun x => by rw [hid x, hop]; simp [GateOp.eval]⟩ hnc
    ·
      have hid : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) (n + 1 + q) =
          g.op.eval [wv C (Fin.insertNth k c x) a, b0] := by
        intro x; rw [hv2 x, hb0 x]
      rcases hop with hop | hop <;> cases b0
      · exact absurd ⟨false, fun x => by rw [hid x, hop]; simp [GateOp.eval]⟩ hnc
      · have he : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) a =
            wv C (Fin.insertNth k c x) (n + 1 + q) := by
          intro x; rw [hid x, hop]; simp [GateOp.eval]
        exact ⟨a, by omega, s2_nc_of_eq (fun x => (he x).symm) hnc, he⟩
      · have he : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) a =
            wv C (Fin.insertNth k c x) (n + 1 + q) := by
          intro x; rw [hid x, hop]; simp [GateOp.eval]
        exact ⟨a, by omega, s2_nc_of_eq (fun x => (he x).symm) hnc, he⟩
      · exact absurd ⟨true, fun x => by rw [hid x, hop]; simp [GateOp.eval]⟩ hnc

open Classical in

noncomputable def s2_rep (A : ℕ → Prop) (Q : ℕ → ℕ → Prop) (w : ℕ) : ℕ :=
  if h : A w ∧ ∃ v, v < w ∧ Q w v then s2_rep A Q (Classical.choose h.2) else w
termination_by w
decreasing_by exact (Classical.choose_spec h.2).1

theorem s2_rep_spec (A : ℕ → Prop) (Q : ℕ → ℕ → Prop) (R : ℕ → ℕ → Prop) (hrefl : ∀ w, R w w)
    (hstep : ∀ w v u, A w → v < w → Q w v → R v u → R w u) :
    ∀ w, R w (s2_rep A Q w) ∧
      ¬ (A (s2_rep A Q w) ∧ ∃ v, v < s2_rep A Q w ∧ Q (s2_rep A Q w) v) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [s2_rep]
    split_ifs with h
    · have hs := Classical.choose_spec h.2
      obtain ⟨h1, h2⟩ := ih _ hs.1
      exact ⟨hstep w _ _ h.1 hs.1 hs.2 h1, h2⟩
    · exact ⟨hrefl w, h⟩

def s2_A (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (w : ℕ) : Prop :=
  n + 1 ≤ w ∧ RC n C k c (w - (n + 1))

def s2_Q (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (w v : ℕ) : Prop :=
  ¬ ConstW n C k c v ∧
    ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) v = wv C (Fin.insertNth k c x) w

theorem s2_rep_facts (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (hcl : Clean (n + 1) C) (w : ℕ)
    (hw : ¬ ConstW n C k c w) :
    s2_rep (s2_A n C k c) (s2_Q n C k c) w ≤ w ∧
    ¬ ConstW n C k c (s2_rep (s2_A n C k c) (s2_Q n C k c) w) ∧
    (∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) (s2_rep (s2_A n C k c) (s2_Q n C k c) w) =
      wv C (Fin.insertNth k c x) w) ∧
    ((s2_rep (s2_A n C k c) (s2_Q n C k c) w < n + 1 ∧
        s2_rep (s2_A n C k c) (s2_Q n C k c) w ≠ k.val) ∨
      (n + 1 ≤ s2_rep (s2_A n C k c) (s2_Q n C k c) w ∧
        s2_rep (s2_A n C k c) (s2_Q n C k c) w - (n + 1) < C.size ∧
        ¬ RC n C k c (s2_rep (s2_A n C k c) (s2_Q n C k c) w - (n + 1)))) := by
  obtain ⟨⟨hle, hR⟩, hfix⟩ := s2_rep_spec (s2_A n C k c) (s2_Q n C k c)
    (fun w u => u ≤ w ∧ (¬ ConstW n C k c w → ¬ ConstW n C k c u ∧
      ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) u = wv C (Fin.insertNth k c x) w))
    (fun w => ⟨le_rfl, fun h => ⟨h, fun _ => rfl⟩⟩)
    (fun w v u _ hvw hQ hR => ⟨by omega, fun _ =>
      ⟨(hR.2 hQ.1).1, fun x => ((hR.2 hQ.1).2 x).trans (hQ.2 x)⟩⟩) w
  set r := s2_rep (s2_A n C k c) (s2_Q n C k c) w with hr
  obtain ⟨hnr, hval⟩ := hR hw
  refine ⟨hle, hnr, hval, ?_⟩
  by_cases hin : r < n + 1
  · refine Or.inl ⟨hin, fun hk => hnr ?_⟩
    rw [hk]; exact s2_constW_k n C k c
  · right
    refine ⟨by omega, ?_, ?_⟩
    · by_contra hs
      exact hnr ⟨false, fun x => s2_wv_ge C _ _ (by omega)⟩
    · intro hrc
      have hr' : n + 1 + (r - (n + 1)) = r := by omega
      obtain ⟨v, hv, hvn, hvv⟩ := s2_rc_copy n C k c hcl (r - (n + 1)) hrc (by rw [hr']; exact hnr)
      rw [hr'] at hv hvv
      exact hfix ⟨⟨by omega, hrc⟩, v, hv, hvn, hvv⟩

open Classical in
noncomputable def s2_pos (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (q : ℕ) : ℕ :=
  ((List.range q).filter (fun p => ¬ RC n C k c p)).length

open Classical in
noncomputable def s2_keep (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) : List ℕ :=
  (List.range C.size).filter (fun p => ¬ RC n C k c p)

noncomputable def s2_ni (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (v : ℕ) : ℕ :=
  if v < n + 1 then (if v < k.val then v else v - 1) else n + s2_pos n C k c (v - (n + 1))

noncomputable def s2_phi (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (w : ℕ) : ℕ :=
  s2_ni n C k c (s2_rep (s2_A n C k c) (s2_Q n C k c) w)

def s2_dg : Gate := ⟨GateOp.and, []⟩

noncomputable def s2_ng (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (p : ℕ) : Gate :=
  ⟨((C.gates[p]?).getD s2_dg).op, ((C.gates[p]?).getD s2_dg).inputs.map (s2_phi n C k c)⟩

noncomputable def s2_C (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) : Circuit :=
  ⟨(s2_keep n C k c).map (s2_ng n C k c), s2_phi n C k c C.output⟩

open Classical in
theorem s2_pos_succ (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (q : ℕ) :
    s2_pos n C k c (q + 1) = s2_pos n C k c q + (if RC n C k c q then 0 else 1) := by
  classical
  unfold s2_pos
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : RC n C k c q <;> simp [h]

theorem s2_pos_mono (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) {a b : ℕ} (h : a ≤ b) :
    s2_pos n C k c a ≤ s2_pos n C k c b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [s2_pos_succ]; omega

theorem s2_pos_lt (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) {a b : ℕ} (h : a < b)
    (hrc : ¬ RC n C k c a) : s2_pos n C k c a < s2_pos n C k c b := by
  have h1 := s2_pos_succ n C k c a
  rw [ite_eq_right hrc] at h1
  have h2 := s2_pos_mono n C k c (show a + 1 ≤ b by omega)
  omega

theorem s2_keep_get (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) {q : ℕ} (hq : q < C.size)
    (hrc : ¬ RC n C k c q) : (s2_keep n C k c)[s2_pos n C k c q]? = some q := by
  classical
  unfold s2_keep s2_pos
  have hN : C.size = (q + 1) + (C.size - (q + 1)) := by omega
  rw [hN, List.range_add, List.range_succ, List.filter_append, List.filter_append]
  have hs : [q].filter (fun p => decide ¬ RC n C k c p) = [q] := by simp [hrc]
  rw [hs, List.getElem?_append_left (by simp)]
  simp

theorem s2_card (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) :
    (s2_keep n C k c).length + (RCset n C k c).card = C.size := by
  classical
  have key : ∀ N, ((List.range N).filter (fun p => decide ¬ RC n C k c p)).length +
      ((Finset.range N).filter (fun p => RC n C k c p)).card = N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
        Finset.filter_insert]
      by_cases h : RC n C k c N
      · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
        simp only [decide_not] at ih
        simp [h]; omega
      · rw [ite_eq_right h]
        simp only [decide_not] at ih
        simp [h]; omega
  have := key C.size
  unfold s2_keep RCset
  convert this using 3

theorem s2_phi_lt (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (hcl : Clean (n + 1) C)
    (w q : ℕ) (hw : ¬ ConstW n C k c w) (hwq : w < n + 1 + q) :
    s2_phi n C k c w < n + s2_pos n C k c q := by
  obtain ⟨hle, -, -, hcase⟩ := s2_rep_facts n C k c hcl w hw
  unfold s2_phi s2_ni
  set r := s2_rep (s2_A n C k c) (s2_Q n C k c) w
  have hk := k.isLt
  rcases hcase with ⟨hin, hne⟩ | ⟨hin, -, hrc⟩
  · rw [ite_eq_left hin]
    split_ifs <;> omega
  · rw [ite_eq_right (by omega)]
    have := s2_pos_lt n C k c (show r - (n + 1) < q by omega) hrc
    omega

theorem s2_main (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (hcl : Clean (n + 1) C) (x : Fin n → Bool) :
    ∀ w, ¬ ConstW n C k c w →
      wv (s2_C n C k c) x (s2_phi n C k c w) = wv C (Fin.insertNth k c x) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    obtain ⟨hle, hnr, hval, hcase⟩ := s2_rep_facts n C k c hcl w hw
    rw [← hval x]
    unfold s2_phi s2_ni
    set r := s2_rep (s2_A n C k c) (s2_Q n C k c) w with hr
    have hk := k.isLt
    rcases hcase with ⟨hin, hne⟩ | ⟨hin, hsz, hrc⟩
    · rw [ite_eq_left hin]
      have hn : (if r < k.val then r else r - 1) < n := by split_ifs <;> omega
      rw [s2_wv_input _ _ _ hn, s2_wv_input _ _ _ hin]
      have hfin : (⟨r, hin⟩ : Fin (n + 1)) = k.succAbove ⟨_, hn⟩ := by
        by_cases hrk : r < k.val
        · rw [Fin.succAbove_of_castSucc_lt]
          · ext; simp [hrk]
          · simp [Fin.lt_def, hrk]
        · rw [Fin.succAbove_of_le_castSucc]
          · ext; simp [hrk]; omega
          · simp [Fin.le_def, hrk]; omega
      rw [hfin, Fin.insertNth_apply_succAbove]
    · rw [ite_eq_right (by omega)]
      set q := r - (n + 1) with hq
      have hrq : r = n + 1 + q := by omega
      obtain ⟨g, hg⟩ : ∃ g, C.gates[q]? = some g :=
        ⟨_, List.getElem?_eq_getElem (show q < C.gates.length from hsz)⟩
      have hin' := s2_clean_in hcl hg
      have hgC : (s2_C n C k c).gates[s2_pos n C k c q]? = some ⟨g.op, g.inputs.map (s2_phi n C k c)⟩ := by
        unfold s2_C
        simp only [List.getElem?_map, s2_keep_get n C k c hsz hrc, Option.map_some, s2_ng, hg,
          Option.getD_some]
      have h1 := s2_wires_gate (s2_C n C k c) (List.ofFn x) _ _ hgC
      rw [List.length_ofFn] at h1
      unfold wv
      rw [h1, hrq]
      have h2 := s2_gate_val C (Fin.insertNth k c x) q g hg hin'
      unfold wv at h2
      rw [h2]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      have hinc : ¬ ConstW n C k c i := fun hc => hrc ⟨hsz, g, i, hg, hi, hc⟩
      have hil := hin' i hi
      simp only [Function.comp_apply]
      rw [ite_eq_left (s2_phi_lt n C k c hcl i q hinc hil)]
      exact ih i (by omega) hinc

theorem restrict_remove (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (C : Circuit) (hcl : Clean (n + 1) C)
    (hev : Computes (n + 1) C f) (k : Fin (n + 1)) (c : Bool) (hnc : NonConst (restr f k c))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n C k c p) :
    ∃ C' : Circuit, FanInTwo C' ∧ Computes n C' (restr f k c) ∧ C'.size + S.card ≤ C.size ∧
      ((∃ p, IsNot C p ∧ ¬ RC n C k c p) → ¬ Monotone2 C') := by
  classical

  have hout : ¬ ConstW n C k c C.output := by
    rintro ⟨b, hb⟩
    obtain ⟨x1, x2, h12⟩ := hnc
    apply h12
    have e1 := hev (Fin.insertNth k c x1)
    have e2 := hev (Fin.insertNth k c x2)
    have b1 := hb x1
    have b2 := hb x2
    unfold wv at b1 b2
    unfold Circuit.eval at e1 e2
    simp only [restr]
    rw [← e1, ← e2, b1, b2]
  refine ⟨s2_C n C k c, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg'
    have hp' : p < C.size := by
      unfold s2_keep at hp
      simpa using (List.mem_filter.1 hp).1
    obtain ⟨g, hg⟩ : ∃ g, C.gates[p]? = some g :=
      ⟨_, List.getElem?_eq_getElem (show p < C.gates.length from hp')⟩
    simp only [s2_ng, hg, Option.getD_some, List.length_map]
    rcases hcl.2.2.1 p g hg with ⟨hop, a, ha, -⟩ | ⟨hop, a, b, hab, -, -⟩
    · rw [hop, ha]; simp
    · rw [hab]
      rcases hop with hop | hop <;> rw [hop] <;> simp
  · intro x
    have := s2_main n C k c hcl x C.output hout
    unfold wv at this
    unfold Circuit.eval
    rw [show (s2_C n C k c).output = s2_phi n C k c C.output from rfl, this]
    exact hev _
  · have h1 := s2_card n C k c
    have h2 : S.card ≤ (RCset n C k c).card :=
      Finset.card_le_card (fun p hp => mem_RCset.2 (hS p hp))
    have h3 : (s2_C n C k c).size = (s2_keep n C k c).length := by
      simp [s2_C, Circuit.size]
    omega
  · rintro ⟨p, ⟨g, hg, hop⟩, hrc⟩ hmono
    have hp' : p < C.size := s2_lt_of_getElem_some hg
    have hmem : s2_ng n C k c p ∈ (s2_C n C k c).gates := by
      unfold s2_C s2_keep
      exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨List.mem_range.2 hp', by simpa using hrc⟩, rfl⟩
    have := (hmono _ hmem).1
    simp [s2_ng, hg, hop] at this

theorem s3_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s3_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s3_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s3_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s3_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s3_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s3_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s3_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s3_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s3_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s3_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s3_cstep w g).length := by
      simp only [s3_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s3_cstep w g) hlen]
    exact s3_getD_app_lt _ _ _ _ hi

theorem s3_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s3_cstep x := rfl

theorem s3_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s3_wires_eq]; exact s3_foldl_stable _ _ _ hj

theorem s3_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s3_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s3_cstep (s3_cstep (l1.foldl s3_cstep x) g) := by
    rw [s3_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s3_cstep x).length = x.length + k := by rw [s3_foldl_len, hl1]
  have key : ∀ j, j < x.length + k →
      (C.wires x).getD j false = (l1.foldl s3_cstep x).getD j false := by
    intro j hj
    rw [hw, s3_foldl_stable _ _ _
      (by simp only [s3_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s3_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s3_cstep x).getD i false) := by
    rw [hw, s3_foldl_stable _ _ _
      (by simp only [s3_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s3_cstep]
    rw [s3_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s3_getD_ge _ _ _ (by omega)

theorem s3_wv_input {m : ℕ} (C : Circuit) (x : Fin m → Bool) (i : ℕ) (hi : i < m) :
    wv C x i = x ⟨i, hi⟩ := by
  unfold wv
  rw [s3_wires_input C _ i (by rw [List.length_ofFn]; exact hi), s3_getD_ofFn]
  simp [hi]

theorem s3_wv_gate {m : ℕ} (C : Circuit) (x : Fin m → Bool) (p : ℕ) (g : Gate)
    (hg : C.gates[p]? = some g) (hin : ∀ i ∈ g.inputs, i < m + p) :
    wv C x (m + p) = g.op.eval (g.inputs.map (wv C x)) := by
  have h := s3_wires_gate C (List.ofFn x) p g hg
  rw [List.length_ofFn] at h
  unfold wv
  rw [h]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp [hin j hj]

theorem s3_inputs_lt {m : ℕ} {C : Circuit} {p : ℕ} {g : Gate} (hcl : Clean m C)
    (hg : C.gates[p]? = some g) : ∀ i ∈ g.inputs, i < m + p := by
  intro i hi
  rcases hcl.2.2.1 p g hg with ⟨-, a, ha, h⟩ | ⟨-, a, b, hab, h1, h2⟩
  · rw [ha, List.mem_singleton] at hi
    omega
  · rw [hab] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega

theorem s3_clean_gate {m : ℕ} {C : Circuit} {p : ℕ} {g : Gate} (hcl : Clean m C)
    (hg : C.gates[p]? = some g) :
    (g.op = GateOp.not ∧ ∃ a, g.inputs = [a] ∧
        ∀ x : Fin m → Bool, wv C x (m + p) = !wv C x a) ∨
    (g.op = GateOp.and ∧ ∃ a b, g.inputs = [a, b] ∧
        ∀ x : Fin m → Bool, wv C x (m + p) = (wv C x a && wv C x b)) ∨
    (g.op = GateOp.or ∧ ∃ a b, g.inputs = [a, b] ∧
        ∀ x : Fin m → Bool, wv C x (m + p) = (wv C x a || wv C x b)) := by
  have hin := s3_inputs_lt hcl hg
  rcases hcl.2.2.1 p g hg with ⟨hop, a, ha, -⟩ | ⟨hop | hop, a, b, hab, -, -⟩
  · refine Or.inl ⟨hop, a, ha, fun x => ?_⟩
    rw [s3_wv_gate C x p g hg hin, hop, ha]
    simp [GateOp.eval]
  · refine Or.inr (Or.inl ⟨hop, a, b, hab, fun x => ?_⟩)
    rw [s3_wv_gate C x p g hg hin, hop, hab]
    simp [GateOp.eval]
  · refine Or.inr (Or.inr ⟨hop, a, b, hab, fun x => ?_⟩)
    rw [s3_wv_gate C x p g hg hin, hop, hab]
    simp [GateOp.eval]

theorem s3_constk_val {n : ℕ} (C : Circuit) (k : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    wv C (Fin.insertNth k c x) (k : ℕ) = c := by
  rw [s3_wv_input C _ k k.isLt]
  simp

theorem s3_rc {n : ℕ} {C : Circuit} {k : Fin (n + 1)} {c : Bool} {q w : ℕ} {g : Gate}
    (hg : C.gates[q]? = some g) (hw : w ∈ g.inputs) (hc : ConstW n C k c w) : RC n C k c q :=
  ⟨s3_lt_of_getElem_some hg, g, w, hg, hw, hc⟩

theorem s3_kill {n : ℕ} {C : Circuit} {k : Fin (n + 1)} {c : Bool} {q w : ℕ} {g : Gate} {b : Bool}
    (hcl : Clean (n + 1) C) (hg : C.gates[q]? = some g) (hw : w ∈ g.inputs)
    (hb : ∀ x : Fin n → Bool, wv C (Fin.insertNth k c x) w = b)
    (hctl : (g.op = GateOp.or → b = true) ∧ (g.op = GateOp.and → b = false)) :
    ConstW n C k c (n + 1 + q) := by
  rcases s3_clean_gate hcl hg with ⟨hop, a, hin, hval⟩ | ⟨hop, a, a', hin, hval⟩ |
      ⟨hop, a, a', hin, hval⟩
  · rw [hin, List.mem_singleton] at hw
    subst hw
    exact ⟨!b, fun x => by rw [hval, hb]⟩
  · have hb' := hctl.2 hop
    subst hb'
    refine ⟨false, fun x => ?_⟩
    rw [hval]
    rw [hin] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hb x]
  · have hb' := hctl.1 hop
    subst hb'
    refine ⟨true, fun x => ?_⟩
    rw [hval]
    rw [hin] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hb x]

theorem s3_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (C : Circuit) (hcl : Clean (n + 1) C)
    (hev : Computes (n + 1) C f) (k : Fin (n + 1)) (c : Bool) (hnc : NonConst (restr f k c))
    (p : ℕ) (hp : p < C.size) (hconst : ConstW n C k c (n + 1 + p)) :
    ∃ q g, p < q ∧ C.gates[q]? = some g ∧ (n + 1 + p) ∈ g.inputs := by
  have hL := hcl.2.2.2.1 p hp
  generalize hw : n + 1 + p = w at hL hconst
  cases hL with
  | out =>
    exfalso
    obtain ⟨b, hb⟩ := hconst
    obtain ⟨x, y, hxy⟩ := hnc
    have h1 : ∀ z, restr f k c z = b := fun z => by
      simp only [restr]
      rw [← hev (Fin.insertNth k c z)]
      exact hb z
    exact hxy (by rw [h1, h1])
  | step hq hr =>
    rename_i q
    obtain ⟨g, hg, hwg⟩ := hr
    have := s3_inputs_lt hcl hg _ hwg
    exact ⟨q, g, by omega, hg, hw ▸ hwg⟩

theorem s3_not_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (C : Circuit) (hcl : Clean (n + 1) C)
    (hev : Computes (n + 1) C f) (k : Fin (n + 1)) (c : Bool) (hnc : NonConst (restr f k c))
    {p : ℕ} (hp : IsNot C p) (hrc : RC n C k c p) : ∃ q, p < q ∧ RC n C k c q := by
  obtain ⟨g, hg, hop⟩ := hp
  obtain ⟨hps, g', w, hg', hw, hcw⟩ := hrc
  rw [hg] at hg'
  cases hg'
  obtain ⟨b, hb⟩ := hcw
  have hc : ConstW n C k c (n + 1 + p) :=
    s3_kill hcl hg hw hb ⟨fun h => (by rw [hop] at h; cases h), fun h => (by rw [hop] at h; cases h)⟩
  obtain ⟨q, g1, hpq, hg1, hr⟩ := s3_succ n f C hcl hev k c hnc p hps hc
  exact ⟨q, hpq, s3_rc hg1 hr hc⟩

theorem s3_reader (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (C : Circuit) (hcl : Clean (n + 1) C)
    (hev : Computes (n + 1) C f) (k : Fin (n + 1)) (hdep : restr f k false ≠ restr f k true) :
    ∃ (p : ℕ) (g : Gate), C.gates[p]? = some g ∧ (k : ℕ) ∈ g.inputs := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f (Fin.insertNth k false x) ≠ f (Fin.insertNth k true x) := by
    by_contra h
    push Not at h
    exact hdep (funext h)
  have hP : ∃ p, p < C.size ∧
      wv C (Fin.insertNth k false x) (n + 1 + p) ≠ wv C (Fin.insertNth k true x) (n + 1 + p) := by
    refine ⟨C.size - 1, by have := hcl.1; omega, ?_⟩
    have ho : n + 1 + (C.size - 1) = C.output := by have := hcl.1; have := hcl.2.1; omega
    rw [ho]
    intro h
    apply hx
    rw [← hev, ← hev]
    exact h
  have hp := Nat.find_spec hP
  obtain ⟨g, hg⟩ : ∃ g, C.gates[Nat.find hP]? = some g :=
    ⟨C.gates[Nat.find hP]'hp.1, List.getElem?_eq_getElem hp.1⟩
  refine ⟨Nat.find hP, g, hg, ?_⟩
  by_contra hk
  apply hp.2
  have hin := s3_inputs_lt hcl hg
  rw [s3_wv_gate C _ _ g hg hin, s3_wv_gate C _ _ g hg hin]
  congr 1
  apply List.map_congr_left
  intro i hi
  by_cases him : i < n + 1
  · rw [s3_wv_input C _ i him, s3_wv_input C _ i him]
    have hne : (⟨i, him⟩ : Fin (n + 1)) ≠ k := by
      intro h
      apply hk
      rw [← h]
      exact hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  · obtain ⟨p', rfl⟩ : ∃ p', i = n + 1 + p' := ⟨i - (n + 1), by omega⟩
    have hlt : p' < Nat.find hP := by have := hin _ hi; omega
    have := Nat.find_min hP hlt
    push Not at this
    exact this (by have := hp.1; omega)

theorem s3_card2 {S : Finset ℕ} {p q : ℕ} (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S) : 2 ≤ S.card := by
  have hsub : ({p, q} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hpq] at this

theorem s3_card3 {S : Finset ℕ} {p q r : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) : 3 ≤ S.card := by
  have hsub : ({p, q, r} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩] at this

theorem tight_config (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (C : Circuit) (hcl : Clean (n + 1) C)
    (hev : Computes (n + 1) C f) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (hnc : ∀ c, NonConst (restr f k c)) (hdep : restr f k false ≠ restr f k true)
    (hcnt : ∀ c, cond c a1 a0 + (RCset n C k c).card ≤ C.size) (hsz : C.size ≤ bk a0 a1) :
    ∃ c : Bool, (c = true → a0 ≤ a1) ∧ (c = false → a1 ≤ a0) ∧
      C.size ≤ cond c a1 a0 + (RCset n C k c).card ∧ ∀ p, IsNot C p → ¬ RC n C k c p := by
  classical
  obtain ⟨p0, g0, hg0, hk0⟩ := s3_reader n f C hcl hev k hdep
  have hp0s : p0 < C.size := s3_lt_of_getElem_some hg0
  have hck : ∀ c, ConstW n C k c (k : ℕ) := fun c => ⟨c, fun x => s3_constk_val C k c x⟩
  have hRC0 : ∀ c, RC n C k c p0 := fun c => s3_rc hg0 hk0 (hck c)
  have hmem : ∀ c p, RC n C k c p → p ∈ RCset n C k c := fun c p h => mem_RCset.2 h

  have one : ∀ c, C.size ≤ cond c a1 a0 + 1 →
      C.size ≤ cond c a1 a0 + (RCset n C k c).card ∧ ∀ p, IsNot C p → ¬ RC n C k c p := by
    intro c hc
    have h1 : 0 < (RCset n C k c).card := Finset.card_pos.2 ⟨p0, hmem c p0 (hRC0 c)⟩
    refine ⟨by omega, ?_⟩
    intro p hp hrc
    obtain ⟨q, hpq, hq⟩ := s3_not_succ n f C hcl hev k c (hnc c) hp hrc
    have h2 := s3_card2 (ne_of_lt hpq) (hmem _ _ hrc) (hmem _ _ hq)
    have h3 := hcnt c
    omega
  unfold bk at hsz
  rcases lt_trichotomy a0 a1 with h | h | h
  · obtain ⟨h1, h2⟩ := one true (by simp only [Bool.cond_true]; omega)
    exact ⟨true, fun _ => h.le, fun h' => (by cases h'), h1, h2⟩
  · subst h
    have hcc : ∀ c : Bool, cond c a0 a0 = a0 := fun c => by cases c <;> rfl
    have hs2 : C.size ≤ a0 + 2 := by omega

    have two : ∀ c, ConstW n C k c (n + 1 + p0) → ¬ IsNot C p0 →
        ∃ c : Bool, (c = true → a0 ≤ a0) ∧ (c = false → a0 ≤ a0) ∧
          C.size ≤ cond c a0 a0 + (RCset n C k c).card ∧ ∀ p, IsNot C p → ¬ RC n C k c p := by
      intro c hc hnn
      obtain ⟨h, g1, hph, hg1, hr⟩ := s3_succ n f C hcl hev k c (hnc c) p0 hp0s hc
      have hRCh : RC n C k c h := s3_rc hg1 hr hc
      have h2 := s3_card2 (ne_of_lt hph) (hmem _ _ (hRC0 c)) (hmem _ _ hRCh)
      have h3 := hcnt c
      rw [hcc] at h3
      refine ⟨c, fun _ => le_rfl, fun _ => le_rfl, by rw [hcc]; omega, ?_⟩
      intro p hp hrc
      obtain ⟨q, hpq, hq⟩ := s3_not_succ n f C hcl hev k c (hnc c) hp hrc
      by_cases hpe : p = p0
      · subst hpe
        exact hnn hp
      by_cases hph' : p = h
      · subst hph'
        have := s3_card3 (ne_of_lt hph) (by omega) (ne_of_lt hpq) (hmem _ _ (hRC0 c))
          (hmem _ _ hRCh) (hmem _ _ hq)
        omega
      · have := s3_card3 (ne_of_lt hph) (Ne.symm hpe) (Ne.symm hph') (hmem _ _ (hRC0 c))
          (hmem _ _ hRCh) (hmem _ _ hrc)
        omega
    rcases s3_clean_gate hcl hg0 with ⟨hop, a, hin, hval⟩ | ⟨hop, a, b, hin, hval⟩ |
        ⟨hop, a, b, hin, hval⟩
    ·

      exfalso
      rw [hin, List.mem_singleton] at hk0
      subst hk0
      have hcp : ∀ c, ConstW n C k c (n + 1 + p0) :=
        fun c => ⟨!c, fun x => by rw [hval, s3_constk_val]⟩
      obtain ⟨q, g1, hpq, hg1, hr⟩ := s3_succ n f C hcl hev k true (hnc true) p0 hp0s (hcp true)
      have hRCq : ∀ c, RC n C k c q := fun c => s3_rc hg1 hr (hcp c)
      obtain ⟨c, hcq⟩ : ∃ c, ConstW n C k c (n + 1 + q) := by
        by_cases hor : g1.op = GateOp.or
        · refine ⟨false, s3_kill hcl hg1 hr (b := true) (fun x => by
            rw [hval, s3_constk_val]; rfl) ⟨fun _ => rfl, fun h' => ?_⟩⟩
          rw [hor] at h'
          cases h'
        · exact ⟨true, s3_kill hcl hg1 hr (b := false) (fun x => by
            rw [hval, s3_constk_val]; rfl) ⟨fun h' => absurd h' hor, fun _ => rfl⟩⟩
      obtain ⟨r, g2, hqr, hg2, hr2⟩ :=
        s3_succ n f C hcl hev k c (hnc c) q (s3_lt_of_getElem_some hg1) hcq
      have h3 := s3_card3 (ne_of_lt hpq) (by omega) (ne_of_lt hqr) (hmem _ _ (hRC0 c))
        (hmem _ _ (hRCq c)) (hmem _ _ (s3_rc hg2 hr2 hcq))
      have h4 := hcnt c
      rw [hcc] at h4
      omega
    · have hnn : ¬ IsNot C p0 := by
        rintro ⟨g, hg, hop'⟩
        rw [hg0] at hg
        cases hg
        rw [hop] at hop'
        cases hop'
      exact two false (s3_kill hcl hg0 hk0 (fun x => s3_constk_val C k false x)
        ⟨fun h' => (by rw [hop] at h'; cases h'), fun _ => rfl⟩) hnn
    · have hnn : ¬ IsNot C p0 := by
        rintro ⟨g, hg, hop'⟩
        rw [hg0] at hg
        cases hg
        rw [hop] at hop'
        cases hop'
      exact two true (s3_kill hcl hg0 hk0 (fun x => s3_constk_val C k true x)
        ⟨fun _ => rfl, fun h' => (by rw [hop] at h'; cases h')⟩) hnn
  · obtain ⟨h1, h2⟩ := one false (by simp only [Bool.cond_false]; omega)
    exact ⟨false, fun h' => (by cases h'), fun _ => h.le, h1, h2⟩

namespace s4_gate

inductive Rep where
  | const (b : Bool)
  | wire (j : ℕ)
  deriving DecidableEq

def Rep.val (w : List Bool) : Rep → Bool
  | .const b => b
  | .wire j => w.getD j false

def wiresOf : List Rep → List ℕ
  | [] => []
  | .const _ :: l => wiresOf l
  | .wire j :: l => j :: wiresOf l

def simpAnd (rs : List Rep) : Rep ⊕ Gate :=
  if Rep.const false ∈ rs then .inl (.const false) else
  match wiresOf rs with
  | [] => .inl (.const true)
  | [a] => .inl (.wire a)
  | l => .inr ⟨GateOp.and, l⟩

def simpOr (rs : List Rep) : Rep ⊕ Gate :=
  if Rep.const true ∈ rs then .inl (.const true) else
  match wiresOf rs with
  | [] => .inl (.const false)
  | [a] => .inl (.wire a)
  | l => .inr ⟨GateOp.or, l⟩

def simpNot : List Rep → Rep ⊕ Gate
  | [] => .inl (.const true)
  | .const b :: _ => .inl (.const (!b))
  | .wire a :: _ => .inr ⟨GateOp.not, [a]⟩

def look (ρ : List Rep) (i : ℕ) : Rep := ρ.getD i (.const false)

def simpGate (ρ : List Rep) (g : Gate) : Rep ⊕ Gate :=
  match g.op with
  | .and => simpAnd (g.inputs.map (look ρ))
  | .or => simpOr (g.inputs.map (look ρ))
  | .not => simpNot (g.inputs.map (look ρ))
  | _ => .inl (.const false)

def step (n' : ℕ) (s : List Rep × List Gate) (g : Gate) : List Rep × List Gate :=
  match simpGate s.1 g with
  | .inl r => (s.1 ++ [r], s.2)
  | .inr g' => (s.1 ++ [.wire (n' + s.2.length)], s.2 ++ [g'])

def run (n' : ℕ) (s : List Rep × List Gate) (gs : List Gate) : List Rep × List Gate :=
  gs.foldl (step n') s

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresL (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stepW x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresL C.gates x := rfl

theorem eval_eq (C : Circuit) (x : List Bool) :
    C.eval x = (wiresL C.gates x).getD C.output false := rfl

def Fan2 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem fanInTwo_iff (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, Fan2 g := Iff.rfl

def ResVal (w : List Bool) : Rep ⊕ Gate → Bool
  | .inl r => r.val w
  | .inr g => g.op.eval (g.inputs.map fun i => w.getD i false)

theorem wiresL_length : ∀ (gs : List Gate) (x : List Bool),
    (wiresL gs x).length = x.length + gs.length
  | [], x => by simp [wiresL]
  | g :: gs, x => by
    have := wiresL_length gs (stepW x g)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp [stepW]; omega

theorem wiresL_append (gs gs' : List Gate) (x : List Bool) :
    wiresL (gs ++ gs') x = wiresL gs' (wiresL gs x) := by
  simp [wiresL, List.foldl_append]

theorem wiresL_getD_lt : ∀ (gs : List Gate) (x : List Bool) (j : ℕ), j < x.length →
    (wiresL gs x).getD j false = x.getD j false
  | [], x, j, _ => rfl
  | g :: gs, x, j, hj => by
    have := wiresL_getD_lt gs (stepW x g) j (by simp [stepW]; omega)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp only [stepW]; exact List.getD_append _ _ _ _ hj

theorem getD_ofFn {α : Type} {n : ℕ} (F : Fin n → α) (k : Fin n) (d : α) :
    (List.ofFn F).getD k.val d = F k := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem mem_wiresOf {a : ℕ} : ∀ {rs : List Rep}, a ∈ wiresOf rs → Rep.wire a ∈ rs
  | [], h => by simp [wiresOf] at h
  | .const _ :: l, h => by
    simp only [wiresOf] at h; exact List.mem_cons_of_mem _ (mem_wiresOf h)
  | .wire j :: l, h => by
    simp only [wiresOf, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_wiresOf h)

theorem wiresOf_length_le : ∀ rs : List Rep, (wiresOf rs).length ≤ rs.length
  | [] => by simp [wiresOf]
  | .const _ :: l => by have := wiresOf_length_le l; simp [wiresOf]; omega
  | .wire j :: l => by have := wiresOf_length_le l; simpa [wiresOf] using this

theorem wiresOf_length_lt {b : Bool} : ∀ {rs : List Rep}, Rep.const b ∈ rs →
    (wiresOf rs).length < rs.length
  | [], h => by simp at h
  | .const _ :: l, _ => by have := wiresOf_length_le l; simp [wiresOf]; omega
  | .wire j :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
    · have := wiresOf_length_lt h; simp [wiresOf]; omega

theorem look_wire_mem {ρ : List Rep} {i j : ℕ} (h : look ρ i = .wire j) : Rep.wire j ∈ ρ := by
  unfold look at h
  by_cases hi : i < ρ.length
  · rw [List.getD_eq_getElem _ _ hi] at h; rw [← h]; exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h; cases h

theorem and_false (w : List Bool) : ∀ rs : List Rep, Rep.const false ∈ rs →
    (rs.map (Rep.val w)).all id = false
  | [], h => by simp at h
  | r :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h; simp [Rep.val]
    · have := and_false w l h; simp only [List.map_cons, List.all_cons, this, Bool.and_false]

theorem and_wires (w : List Bool) : ∀ rs : List Rep, Rep.const false ∉ rs →
    (rs.map (Rep.val w)).all id = ((wiresOf rs).map fun i => w.getD i false).all id
  | [], _ => rfl
  | .const b :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := and_wires w l h.2
    cases b
    · exact absurd rfl h.1
    · simp only [List.map_cons, List.all_cons, wiresOf, this, Rep.val, id, Bool.true_and]
  | .wire j :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := and_wires w l h.2
    simp only [List.map_cons, List.all_cons, wiresOf, this, Rep.val]

theorem or_true (w : List Bool) : ∀ rs : List Rep, Rep.const true ∈ rs →
    (rs.map (Rep.val w)).any id = true
  | [], h => by simp at h
  | r :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h; simp [Rep.val]
    · have := or_true w l h; simp only [List.map_cons, List.any_cons, this, Bool.or_true]

theorem or_wires (w : List Bool) : ∀ rs : List Rep, Rep.const true ∉ rs →
    (rs.map (Rep.val w)).any id = ((wiresOf rs).map fun i => w.getD i false).any id
  | [], _ => rfl
  | .const b :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := or_wires w l h.2
    cases b
    · simp only [List.map_cons, List.any_cons, wiresOf, this, Rep.val, id, Bool.false_or]
    · exact absurd rfl h.1
  | .wire j :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := or_wires w l h.2
    simp only [List.map_cons, List.any_cons, wiresOf, this, Rep.val]

theorem simpAnd_val (w : List Bool) (rs : List Rep) :
    ResVal w (simpAnd rs) = (rs.map (Rep.val w)).all id := by
  unfold simpAnd
  split_ifs with h
  · rw [and_false w rs h]; rfl
  · rw [and_wires w rs h]
    rcases hw : wiresOf rs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [ResVal, Rep.val, GateOp.eval]

theorem simpOr_val (w : List Bool) (rs : List Rep) :
    ResVal w (simpOr rs) = (rs.map (Rep.val w)).any id := by
  unfold simpOr
  split_ifs with h
  · rw [or_true w rs h]; rfl
  · rw [or_wires w rs h]
    rcases hw : wiresOf rs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [ResVal, Rep.val, GateOp.eval]

theorem simpNot_val (w : List Bool) : ∀ rs : List Rep,
    ResVal w (simpNot rs) = !((rs.map (Rep.val w)).headD false)
  | [] => rfl
  | .const b :: _ => rfl
  | .wire a :: _ => by simp [simpNot, ResVal, Rep.val, GateOp.eval]

theorem map_look (w : List Bool) (ρ : List Rep) (l : List ℕ) :
    (l.map fun i => (ρ.map (Rep.val w)).getD i false) = (l.map (look ρ)).map (Rep.val w) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact List.getD_map ρ (Rep.const false) (Rep.val w)

theorem simpGate_val (w : List Bool) (ρ : List Rep) (g : Gate) (hg : Fan2 g) :
    ResVal w (simpGate ρ g) = g.op.eval (g.inputs.map fun i => (ρ.map (Rep.val w)).getD i false) := by
  rw [map_look]
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · exact simpAnd_val w _
  · exact simpOr_val w _
  · exact simpNot_val w _

theorem simpGate_fan {ρ : List Rep} {g g' : Gate} (hg : Fan2 g) (h : simpGate ρ g = .inr g') :
    Fan2 g' := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have hl := wiresOf_length_le (ins.map (look ρ))
  simp only [List.length_map] at hl
  simp only at hlen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [simpGate, simpAnd] at h
    split_ifs at h
    rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
      simp only [reduceCtorEq, Sum.inr.injEq] at h
    subst h; rw [hw] at hl; exact ⟨by simp, by simpa using (by omega : (a :: b :: l).length ≤ 2)⟩
  · simp only [simpGate, simpOr] at h
    split_ifs at h
    rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
      simp only [reduceCtorEq, Sum.inr.injEq] at h
    subst h; rw [hw] at hl; exact ⟨by simp, by simpa using (by omega : (a :: b :: l).length ≤ 2)⟩
  · simp only [simpGate] at h
    rcases hr : ins.map (look ρ) with _ | ⟨_ | a, l⟩ <;> rw [hr] at h <;>
      simp only [simpNot, reduceCtorEq, Sum.inr.injEq] at h
    subst h; exact ⟨by simp, by simp⟩

theorem simpGate_wire_mem {ρ : List Rep} {g : Gate} {j : ℕ} (h : simpGate ρ g = .inl (.wire j)) :
    Rep.wire j ∈ ρ := by
  obtain ⟨op, ins⟩ := g
  have key : ∀ a, a ∈ wiresOf (ins.map (look ρ)) → Rep.wire a ∈ ρ := by
    intro a ha
    have := mem_wiresOf ha
    rw [List.mem_map] at this
    obtain ⟨i, -, hi⟩ := this
    exact look_wire_mem hi
  cases op
  · simp only [simpGate, simpAnd] at h
    split_ifs at h with hc
    · simp at h
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
        simp only [reduceCtorEq, Sum.inl.injEq, Rep.wire.injEq] at h
      subst h; exact key a (by rw [hw]; simp)
  · simp only [simpGate, simpOr] at h
    split_ifs at h with hc
    · simp at h
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
        simp only [reduceCtorEq, Sum.inl.injEq, Rep.wire.injEq] at h
      subst h; exact key a (by rw [hw]; simp)
  · simp only [simpGate] at h
    rcases hr : ins.map (look ρ) with _ | ⟨_ | a, l⟩ <;> rw [hr] at h <;>
      simp [simpNot] at h
  · simp [simpGate] at h
  · simp [simpGate] at h

def Bdd (m : ℕ) (ρ : List Rep) : Prop := ∀ j, Rep.wire j ∈ ρ → j < m

theorem val_append {w : List Bool} {r : Rep} (v : List Bool)
    (h : ∀ j, r = .wire j → j < w.length) : r.val (w ++ v) = r.val w := by
  cases r with
  | const b => rfl
  | wire j => exact List.getD_append _ _ _ _ (h j rfl)

theorem step_inv (n' : ℕ) (y : List Bool) (hy : y.length = n') (s : List Rep × List Gate)
    (g : Gate) (hg : Fan2 g) (hb : Bdd (n' + s.2.length) s.1) :
    Bdd (n' + (step n' s g).2.length) (step n' s g).1 ∧
    stepW (s.1.map (Rep.val (wiresL s.2 y))) g =
      (step n' s g).1.map (Rep.val (wiresL (step n' s g).2 y)) := by
  have hv := simpGate_val (wiresL s.2 y) s.1 g hg
  unfold step
  cases h : simpGate s.1 g with
  | inl r =>
    rw [h] at hv
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | hj
      · exact hb j hj
      · subst hj; exact hb j (simpGate_wire_mem h)
    · simp only [stepW, List.map_append, List.map_cons, List.map_nil]
      rw [← hv]; rfl
  | inr g' =>
    rw [h] at hv
    have hlen : (wiresL s.2 y).length = n' + s.2.length := by rw [wiresL_length, hy]
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [List.mem_append, List.mem_singleton, Rep.wire.injEq] at hj
      simp only [List.length_append, List.length_singleton]
      rcases hj with hj | hj
      · have := hb j hj; omega
      · omega
    · simp only [stepW, List.map_append, List.map_cons, List.map_nil, wiresL_append]
      have e1 : wiresL [g'] (wiresL s.2 y) = wiresL s.2 y ++ [ResVal (wiresL s.2 y) (.inr g')] := rfl
      rw [e1, hv]
      congr 1
      · apply List.map_congr_left
        intro r hr
        symm
        apply val_append
        intro j hj; subst hj; rw [hlen]; exact hb j hr
      · simp only [Rep.val, List.cons.injEq, and_true]
        rw [← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
        simp

theorem run_inv (n' : ℕ) (y : List Bool) (hy : y.length = n') : ∀ (gs : List Gate)
    (s : List Rep × List Gate), (∀ g ∈ gs, Fan2 g) → Bdd (n' + s.2.length) s.1 →
    Bdd (n' + (run n' s gs).2.length) (run n' s gs).1 ∧
    wiresL gs (s.1.map (Rep.val (wiresL s.2 y))) =
      (run n' s gs).1.map (Rep.val (wiresL (run n' s gs).2 y))
  | [], s, _, hb => ⟨hb, rfl⟩
  | g :: gs, s, hg, hb => by
    obtain ⟨hb1, h1⟩ := step_inv n' y hy s g (hg g List.mem_cons_self) hb
    have := run_inv n' y hy gs (step n' s g) (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) hb1
    refine ⟨this.1, ?_⟩
    have e : wiresL (g :: gs) (s.1.map (Rep.val (wiresL s.2 y))) =
        wiresL gs (stepW (s.1.map (Rep.val (wiresL s.2 y))) g) := rfl
    rw [e, h1]
    exact this.2

theorem step_fan (n' : ℕ) (s : List Rep × List Gate) (g : Gate) (hg : Fan2 g)
    (hs : ∀ g' ∈ s.2, Fan2 g') : ∀ g' ∈ (step n' s g).2, Fan2 g' := by
  unfold step
  cases h : simpGate s.1 g with
  | inl r => exact hs
  | inr g1 =>
    intro g' hg'
    simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h' | h'
    · exact hs g' h'
    · subst h'; exact simpGate_fan hg h

theorem run_fan (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate), (∀ g ∈ gs, Fan2 g) →
    (∀ g' ∈ s.2, Fan2 g') → ∀ g' ∈ (run n' s gs).2, Fan2 g'
  | [], _, _, hs => hs
  | g :: gs, s, hg, hs =>
    run_fan n' gs (step n' s g) (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))
      (step_fan n' s g (hg g List.mem_cons_self) hs)

theorem step_len (n' : ℕ) (s : List Rep × List Gate) (g : Gate) :
    (step n' s g).2.length ≤ s.2.length + 1 := by
  unfold step; cases simpGate s.1 g <;> simp

theorem run_len (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate),
    (run n' s gs).2.length ≤ s.2.length + gs.length
  | [], _ => by simp [run]
  | g :: gs, s => by
    have h1 := run_len n' gs (step n' s g)
    have h2 := step_len n' s g
    simp only [run, List.foldl_cons, List.length_cons] at h1 ⊢
    omega

theorem run_append (n' : ℕ) (s : List Rep × List Gate) (gs gs' : List Gate) :
    run n' s (gs ++ gs') = run n' (run n' s gs) gs' := by
  simp [run, List.foldl_append]

theorem run_cons (n' : ℕ) (s : List Rep × List Gate) (g : Gate) (gs : List Gate) :
    run n' s (g :: gs) = run n' (step n' s g) gs := rfl

theorem step_prefix (n' : ℕ) (s : List Rep × List Gate) (g : Gate) :
    ∃ r, (step n' s g).1 = s.1 ++ [r] := by
  unfold step; cases simpGate s.1 g <;> exact ⟨_, rfl⟩

theorem run_prefix (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate),
    ∃ l, (run n' s gs).1 = s.1 ++ l ∧ l.length = gs.length
  | [], s => ⟨[], by simp [run]⟩
  | g :: gs, s => by
    obtain ⟨r, hr⟩ := step_prefix n' s g
    obtain ⟨l, hl, hll⟩ := run_prefix n' gs (step n' s g)
    refine ⟨r :: l, ?_, by simp [hll]⟩
    rw [run_cons, hl, hr]; simp

theorem run_look_lt (n' : ℕ) (gs : List Gate) (s : List Rep × List Gate) (a : ℕ)
    (ha : a < s.1.length) : look (run n' s gs).1 a = look s.1 a := by
  obtain ⟨l, hl, -⟩ := run_prefix n' gs s
  unfold look; rw [hl]; exact List.getD_append _ _ _ _ ha

theorem run_length (n' : ℕ) (gs : List Gate) (s : List Rep × List Gate) :
    (run n' s gs).1.length = s.1.length + gs.length := by
  obtain ⟨l, hl, hll⟩ := run_prefix n' gs s
  rw [hl, List.length_append, hll]

theorem run_eval (n' : ℕ) (C : Circuit) (hC : FanInTwo C) (ρ0 : List Rep) (out0 : List Gate)
    (hb : Bdd (n' + out0.length) ρ0) (y : Fin n' → Bool) :
    C.eval (ρ0.map (Rep.val (wiresL out0 (List.ofFn y)))) =
      (look (run n' (ρ0, out0) C.gates).1 C.output).val
        (wiresL (run n' (ρ0, out0) C.gates).2 (List.ofFn y)) := by
  obtain ⟨-, h⟩ := run_inv n' (List.ofFn y) (by simp) C.gates (ρ0, out0) hC hb
  rw [eval_eq, h]
  exact List.getD_map _ (Rep.const false) (Rep.val _)

def reads (g : Gate) (a : ℕ) : Prop :=
  match g.op with
  | .not => g.inputs.head? = some a
  | _ => a ∈ g.inputs

theorem simpGate_skip {ρ : List Rep} {g : Gate} (hg : Fan2 g) {a : ℕ} {b : Bool}
    (hr : reads g a) (ha : look ρ a = .const b) : ∃ r, simpGate ρ g = .inl r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hlen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [reads] at hr
    have hm : Rep.const b ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    have hl := wiresOf_length_lt hm
    simp only [List.length_map] at hl
    simp only [simpGate, simpAnd]
    split_ifs
    · exact ⟨_, rfl⟩
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rw [hw] at hl; simp at hl; omega
  · simp only [reads] at hr
    have hm : Rep.const b ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    have hl := wiresOf_length_lt hm
    simp only [List.length_map] at hl
    simp only [simpGate, simpOr]
    split_ifs
    · exact ⟨_, rfl⟩
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rw [hw] at hl; simp at hl; omega
  · simp only [reads] at hr
    cases ins with
    | nil => simp at hr
    | cons a' l =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      simp only [simpGate, List.map_cons, ha, simpNot]
      exact ⟨_, rfl⟩

theorem step_skip {n' : ℕ} {s : List Rep × List Gate} {g : Gate} {r : Rep}
    (h : simpGate s.1 g = .inl r) : step n' s g = (s.1 ++ [r], s.2) := by
  unfold step; rw [h]

theorem run_skip1 (n' : ℕ) (s : List Rep × List Gate) (A B : List Gate) (g : Gate)
    (h : (step n' (run n' s A) g).2 = (run n' s A).2) :
    (run n' s (A ++ g :: B)).2.length + 1 ≤ s.2.length + (A ++ g :: B).length := by
  rw [run_append, run_cons]
  have h1 := run_len n' B (step n' (run n' s A) g)
  have h2 := run_len n' A s
  rw [h] at h1
  simp only [List.length_append, List.length_cons]
  omega

theorem split_at {α : Type} (l : List α) (p : ℕ) (hp : p < l.length) :
    l = l.take p ++ l[p] :: l.drop (p + 1) := by
  rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]

theorem eval_congr_reads (D : Set ℕ) (g : Gate) (w w' : List Bool)
    (hag : ∀ j, j ∉ D → w.getD j false = w'.getD j false) (hr : ∀ a ∈ D, ¬ reads g a) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w'.getD i false) := by
  obtain ⟨op, ins⟩ := g
  have gen : (∀ a ∈ D, a ∉ ins) →
      (ins.map fun i => w.getD i false) = (ins.map fun i => w'.getD i false) := by
    intro h
    apply List.map_congr_left
    intro i hi
    exact hag i (fun hD => h i hD hi)
  cases op with
  | not =>
    cases ins with
    | nil => rfl
    | cons a l =>
      have : a ∉ D := fun hD => hr a hD (by simp [reads])
      simp only [GateOp.eval, List.map_cons, List.headD_cons, hag a this]
  | and => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | or => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | mod m => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | maj => rw [gen (fun a ha => by simpa [reads] using hr a ha)]

theorem indep (D : Set ℕ) : ∀ (gs : List Gate) (w w' : List Bool), w.length = w'.length →
    (∀ j, j ∉ D → w.getD j false = w'.getD j false) →
    (∀ p (hp : p < gs.length), (∀ a ∈ D, ¬ reads gs[p] a) ∨ w.length + p ∈ D) →
    ∀ j, j ∉ D → (wiresL gs w).getD j false = (wiresL gs w').getD j false
  | [], _, _, _, hag, _ => hag
  | g :: gs, w, w', hlen, hag, hr => by
    have e : ∀ v : List Bool, wiresL (g :: gs) v = wiresL gs (stepW v g) := fun _ => rfl
    rw [e, e]
    apply indep D gs (stepW w g) (stepW w' g)
    · simp [stepW, hlen]
    · intro j hj
      simp only [stepW]
      rcases lt_trichotomy j w.length with h | h | h
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]; exact hag j hj
      · rw [List.getD_append_right _ _ _ _ (le_of_eq h.symm),
          List.getD_append_right _ _ _ _ (le_of_eq (hlen ▸ h.symm))]
        rcases hr 0 (by simp) with h0 | h0
        · have := eval_congr_reads D g w w' hag h0
          simp only [h, ← hlen, Nat.sub_self, List.getD_cons_zero]
          exact this
        · exact absurd (by simpa [h] using h0) hj
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro p hp
      have := hr (p + 1) (by simpa using hp)
      simp only [List.getElem_cons_succ] at this
      have e2 : (stepW w g).length + p = w.length + (p + 1) := by simp [stepW]; omega
      rw [e2]; exact this

def rho0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) : List Rep :=
  List.ofFn (fun j : Fin (n + 1) =>
    (i.insertNth (α := fun _ => Rep) (Rep.const c) (fun k : Fin n => Rep.wire k.val)) j)

theorem rho0_length {n : ℕ} (i : Fin (n + 1)) (c : Bool) : (rho0 i c).length = n + 1 := by
  simp [rho0]

theorem rho0_look {n : ℕ} (i : Fin (n + 1)) (c : Bool) : look (rho0 i c) i.val = .const c := by
  unfold look rho0
  rw [getD_ofFn]; simp

theorem rho0_bdd {n : ℕ} (i : Fin (n + 1)) (c : Bool) : Bdd (n + ([] : List Gate).length) (rho0 i c) := by
  intro j hj
  unfold rho0 at hj
  rw [List.mem_ofFn] at hj
  obtain ⟨j', hj'⟩ := hj
  rcases Fin.eq_self_or_eq_succAbove i j' with h | ⟨k, h⟩
  · subst h; simp at hj'
  · subst h; simp at hj'; simp [← hj']

theorem rho0_map {n : ℕ} (i : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    List.ofFn (i.insertNth (α := fun _ => Bool) c y) =
      (rho0 i c).map (Rep.val (wiresL [] (List.ofFn y))) := by
  unfold rho0
  rw [List.map_ofFn]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
  · subst h; simp [Rep.val]
  · subst h
    simp only [Function.comp, Fin.insertNth_apply_succAbove, Rep.val]
    exact (getD_ofFn y k false).symm

theorem ofFn_update_getD {n : ℕ} (x : Fin n → Bool) (i : Fin n) (v : Bool) (j : ℕ)
    (hj : j ≠ i.val) :
    (List.ofFn x).getD j false = (List.ofFn (Function.update x i v)).getD j false := by
  by_cases h : j < n
  · have e1 := getD_ofFn x ⟨j, h⟩ false
    have e2 := getD_ofFn (Function.update x i v) ⟨j, h⟩ false
    simp only at e1 e2
    rw [e1, e2, Function.update_of_ne]
    intro hh; exact hj (by rw [← hh])
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem no_read_indep {n : ℕ} (C : Circuit) (i : Fin n)
    (hr : ∀ p (hp : p < C.gates.length), ¬ reads C.gates[p] i.val) (ho : C.output ≠ i.val)
    (x : Fin n → Bool) (v : Bool) :
    C.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x i v)) := by
  rw [eval_eq, eval_eq]
  apply indep {i.val} C.gates _ _ (by simp)
  · intro j hj; exact ofFn_update_getD x i v j hj
  · intro p hp; left; intro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha; exact hr p hp
  · exact ho

theorem output_input {n : ℕ} (C : Circuit) (i : Fin n) (ho : C.output = i.val) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = x i := by
  rw [eval_eq, ho, wiresL_getD_lt _ _ _ (by simp), getD_ofFn]

theorem finishL (n' : ℕ) (out : List Gate) (r : Rep) (f : (Fin n' → Bool) → Bool)
    (hval : ∀ y : Fin n' → Bool, r.val (wiresL out (List.ofFn y)) = f y)
    (hnt : ∃ y, f y = false) :
    ∃ o' : ℕ, ∀ y : Fin n' → Bool, Circuit.eval ⟨out, o'⟩ (List.ofFn y) = f y := by
  cases r with
  | const b =>
    obtain ⟨y0, hy0⟩ := hnt
    have hb : b = false := by rw [← hy0, ← hval y0]; rfl
    subst hb
    refine ⟨n' + out.length, fun y => ?_⟩
    rw [eval_eq, ← hval y]
    exact List.getD_eq_default _ _ (by rw [wiresL_length]; simp)
  | wire j =>
    exact ⟨j, fun y => by rw [eval_eq, ← hval y]; rfl⟩

theorem masterL {n n' : ℕ} (gs : List Gate) (o : ℕ) (hC : ∀ g ∈ gs, Fan2 g) (ρ0 : List Rep)
    (out0 : List Gate) (hb : Bdd (n' + out0.length) ρ0)
    (f : (Fin n → Bool) → Bool) (hCf : ∀ x, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x)
    (f' : (Fin n' → Bool) → Bool) (X : (Fin n' → Bool) → (Fin n → Bool))
    (hX : ∀ y, List.ofFn (X y) = ρ0.map (Rep.val (wiresL out0 (List.ofFn y))))
    (hf' : ∀ y, f' y = f (X y)) (hnt : ∃ y, f' y = false) :
    ∃ o' : ℕ, ∀ y : Fin n' → Bool,
      Circuit.eval ⟨(run n' (ρ0, out0) gs).2, o'⟩ (List.ofFn y) = f' y := by
  apply finishL n' _ (look (run n' (ρ0, out0) gs).1 o) f' _ hnt
  intro y
  rw [← run_eval n' ⟨gs, o⟩ hC ρ0 out0 hb y, ← hX y, hCf, hf']

def Kill (g : Gate) (b : Bool) : Prop :=
  g.op = GateOp.not ∨ (g.op = GateOp.and ∧ b = false) ∨ (g.op = GateOp.or ∧ b = true)

theorem simpGate_kill {ρ : List Rep} {g : Gate} {a : ℕ} {b : Bool}
    (hr : reads g a) (ha : look ρ a = .const b) (hk : Kill g b) :
    ∃ b', simpGate ρ g = .inl (.const b') := by
  obtain ⟨op, ins⟩ := g
  simp only [Kill] at hk
  rcases hk with h | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> change op = _ at h <;> subst h
  · simp only [reads] at hr
    cases ins with
    | nil => simp at hr
    | cons a' l =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      exact ⟨!b, by simp only [simpGate, List.map_cons, ha, simpNot]⟩
  · simp only [reads] at hr
    have hm : Rep.const false ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    exact ⟨false, by simp only [simpGate, simpAnd, hm, ↓reduceIte]⟩
  · simp only [reads] at hr
    have hm : Rep.const true ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    exact ⟨true, by simp only [simpGate, simpOr, hm, ↓reduceIte]⟩

theorem run_skip_at (n' : ℕ) (s : List Rep × List Gate) (L : List Gate) (i : ℕ) (hi : i < L.length)
    (h : (step n' (run n' s (L.take i)) L[i]).2 = (run n' s (L.take i)).2) :
    (run n' s L).2.length + 1 ≤ s.2.length + L.length := by
  have := run_skip1 n' s (L.take i) (L.drop (i + 1)) L[i] h
  rwa [← split_at L i hi] at this

theorem run_skip_two (n' : ℕ) (s : List Rep × List Gate) (L : List Gate) (i j : ℕ) (hij : i < j)
    (hj : j < L.length)
    (hi' : (step n' (run n' s (L.take i)) (L[i]'(by omega))).2 = (run n' s (L.take i)).2)
    (hj' : (step n' (run n' s (L.take j)) L[j]).2 = (run n' s (L.take j)).2) :
    (run n' s L).2.length + 2 ≤ s.2.length + L.length := by
  have e1 : (L.take j).take i = L.take i := by rw [List.take_take]; congr 1; omega
  have h1 : (run n' s (L.take j)).2.length + 1 ≤ s.2.length + (L.take j).length := by
    apply run_skip_at n' s (L.take j) i (by simp; omega)
    simp only [e1, List.getElem_take]
    exact hi'
  have h2 := run_len n' (L.drop (j + 1)) (step n' (run n' s (L.take j)) L[j])
  rw [hj'] at h2
  have e : run n' s L = run n' (step n' (run n' s (L.take j)) L[j]) (L.drop (j + 1)) := by
    conv_lhs => rw [split_at L j hj]
    rw [run_append, run_cons]
  rw [e]
  simp only [List.length_take, List.length_drop] at h1 h2 ⊢
  omega

theorem look_gate (n' : ℕ) (s : List Rep × List Gate) (L : List Gate) (p q : ℕ) (hpq : p < q)
    (hq : q ≤ L.length) (r : Rep)
    (hr : simpGate (run n' s (L.take p)).1 (L[p]'(by omega)) = .inl r) :
    look (run n' s (L.take q)).1 (s.1.length + p) = r := by
  have hp : p < L.length := by omega
  have e : L.take q = L.take (p + 1) ++ (L.take q).drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop (p + 1) (L.take q)]
    rw [List.take_take]; congr 2; omega
  have hx : run n' s (L.take (p + 1)) =
      ((run n' s (L.take p)).1 ++ [r], (run n' s (L.take p)).2) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, run_append]
    exact step_skip hr
  have hl : (run n' s (L.take p)).1.length = s.1.length + p := by
    rw [run_length, List.length_take]; omega
  rw [e, run_append, hx, run_look_lt _ _ _ _ (by simp [hl])]
  unfold look
  rw [List.getD_append_right _ _ _ _ (by omega), hl]
  simp

theorem take_skip {n : ℕ} (k : Fin (n + 1)) (c : Bool) (L : List Gate) (q : ℕ) (hq : q < L.length)
    (hF : ∀ a ∈ L, Fan2 a) (hr : reads L[q] k.val) :
    (step n (run n (rho0 k c, []) (L.take q)) L[q]).2 = (run n (rho0 k c, []) (L.take q)).2 := by
  have hlook : look (run n (rho0 k c, []) (L.take q)).1 k.val = .const c := by
    rw [run_look_lt _ _ _ _ (by rw [rho0_length]; exact k.isLt)]; exact rho0_look k c
  obtain ⟨r, hr'⟩ := simpGate_skip (hF _ (List.getElem_mem hq)) hr hlook
  rw [step_skip hr']

theorem restr_bound {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool)
    (C : Circuit) (hC : ∀ g ∈ C.gates, Fan2 g) (hev : ∀ x, C.eval (List.ofFn x) = f x)
    (hnt : ∃ y, f (k.insertNth (α := fun _ => Bool) c y) = false) (t : ℕ)
    (ht : (run n (rho0 k c, []) C.gates).2.length + t ≤ C.gates.length) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + t ≤ C.size ∧
      ∀ y, D.eval (List.ofFn y) = f (k.insertNth (α := fun _ => Bool) c y) := by
  obtain ⟨o1, ho1⟩ := masterL (n := n + 1) (n' := n) C.gates C.output hC (rho0 k c) [] (rho0_bdd k c)
    f hev (fun y => f (k.insertNth (α := fun _ => Bool) c y))
    (fun y => k.insertNth (α := fun _ => Bool) c y) (rho0_map k c) (fun y => rfl) hnt
  exact ⟨⟨_, o1⟩, run_fan n C.gates (rho0 k c, []) hC (by simp), ht, ho1⟩

theorem restr_val {n : ℕ} (k : Fin (n + 1)) (c : Bool) (C : Circuit) (hC : ∀ g ∈ C.gates, Fan2 g)
    (y : Fin n → Bool) :
    C.eval (List.ofFn (k.insertNth (α := fun _ => Bool) c y)) =
      (look (run n (rho0 k c, []) C.gates).1 C.output).val
        (wiresL (run n (rho0 k c, []) C.gates).2 (List.ofFn y)) := by
  rw [rho0_map k c y]
  exact run_eval n C hC (rho0 k c) [] (rho0_bdd k c) y

theorem rule_main {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (C : Circuit)
    (hC : ∀ g ∈ C.gates, Fan2 g) (hev : ∀ x, C.eval (List.ofFn x) = f x)
    (hnc : ∀ c, ∃ x y, f (k.insertNth (α := fun _ => Bool) c x) ≠
      f (k.insertNth (α := fun _ => Bool) c y))
    (hdep : (fun y => f (k.insertNth (α := fun _ => Bool) false y)) ≠
      (fun y => f (k.insertNth (α := fun _ => Bool) true y))) :
    (∀ c, ∃ D : Circuit, FanInTwo D ∧ D.size + 1 ≤ C.size ∧
      ∀ y, D.eval (List.ofFn y) = f (k.insertNth (α := fun _ => Bool) c y)) ∧
    (∃ c, ∃ D : Circuit, FanInTwo D ∧ D.size + 2 ≤ C.size ∧
      ∀ y, D.eval (List.ofFn y) = f (k.insertNth (α := fun _ => Bool) c y)) := by
  have hnt : ∀ c, ∃ y, f (k.insertNth (α := fun _ => Bool) c y) = false := by
    intro c
    obtain ⟨x, y, hxy⟩ := hnc c
    cases hx : f (k.insertNth (α := fun _ => Bool) c x)
    · exact ⟨x, hx⟩
    · exact ⟨y, by rw [hx] at hxy; simpa using hxy⟩

  have hind : ¬ ∀ (x : Fin (n + 1) → Bool) (v : Bool),
      C.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x k v)) := by
    intro h
    apply hdep
    funext y
    have := h (k.insertNth (α := fun _ => Bool) false y) true
    rw [Fin.update_insertNth, hev, hev] at this
    exact this

  have hconst : ∀ c b, ¬ ∀ y, f (k.insertNth (α := fun _ => Bool) c y) = b := by
    intro c b h
    obtain ⟨x, y, hxy⟩ := hnc c
    exact hxy (by rw [h, h])
  have hok : C.output ≠ k.val := by
    intro ho
    apply hconst true true
    intro y
    rw [← hev, output_input C k ho]; simp
  have hrd : ∃ p, ∃ hp : p < C.gates.length, reads C.gates[p] k.val := by
    by_contra hr
    push Not at hr
    exact hind (fun x v => no_read_indep C k (fun p hp => hr p hp) hok x v)
  obtain ⟨p, hp, hrp⟩ := hrd
  refine ⟨fun c => ?_, ?_⟩
  · apply restr_bound f k c C hC hev (hnt c) 1
    have := run_skip_at n (rho0 k c, []) C.gates p hp (take_skip k c C.gates p hp hC hrp)
    simpa using this
  by_cases h2 : ∃ q, ∃ hq : q < C.gates.length, q ≠ p ∧ reads C.gates[q] k.val
  · obtain ⟨q, hq, hqp, hrq⟩ := h2
    refine ⟨false, restr_bound f k false C hC hev (hnt false) 2 ?_⟩
    rcases lt_or_gt_of_ne hqp with h | h
    · have := run_skip_two n (rho0 k false, []) C.gates q p h hp
        (take_skip k false C.gates q hq hC hrq) (take_skip k false C.gates p hp hC hrp)
      simpa using this
    · have := run_skip_two n (rho0 k false, []) C.gates p q h hq
        (take_skip k false C.gates p hp hC hrp) (take_skip k false C.gates q hq hC hrq)
      simpa using this
  push Not at h2

  obtain ⟨c, hkill⟩ : ∃ c, Kill C.gates[p] c := by
    obtain ⟨hop, -⟩ := hC _ (List.getElem_mem hp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · exact ⟨false, Or.inr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨true, Or.inr (Or.inr ⟨h, rfl⟩)⟩
    · exact ⟨false, Or.inl h⟩
  have hlook : look (run n (rho0 k c, []) (C.gates.take p)).1 k.val = .const c := by
    rw [run_look_lt _ _ _ _ (by rw [rho0_length]; exact k.isLt)]; exact rho0_look k c
  obtain ⟨b, hb⟩ := simpGate_kill hrp hlook hkill
  have hsp : (step n (run n (rho0 k c, []) (C.gates.take p)) C.gates[p]).2 =
      (run n (rho0 k c, []) (C.gates.take p)).2 := by rw [step_skip hb]
  have hlen0 : (rho0 k c).length = n + 1 := rho0_length k c
  refine ⟨c, restr_bound f k c C hC hev (hnt c) 2 ?_⟩
  by_cases h3 : ∃ q, ∃ hq : q < C.gates.length, q ≠ p ∧ reads C.gates[q] (n + 1 + p)
  · obtain ⟨q, hq, hqp, hrq⟩ := h3
    have hlq : look (run n (rho0 k c, []) (C.gates.take q)).1 (n + 1 + p) = .const (if p < q then b else false) := by
      split_ifs with hpq
      · have := look_gate n (rho0 k c, []) C.gates p q hpq hq.le _ hb
        rwa [hlen0] at this
      · unfold look
        rw [List.getD_eq_default _ _ (by rw [run_length, hlen0, List.length_take]; omega)]
    obtain ⟨r, hr'⟩ := simpGate_skip (hC _ (List.getElem_mem hq)) hrq hlq
    have hsq : (step n (run n (rho0 k c, []) (C.gates.take q)) C.gates[q]).2 =
        (run n (rho0 k c, []) (C.gates.take q)).2 := by rw [step_skip hr']
    rcases lt_or_gt_of_ne hqp with h | h
    · have := run_skip_two n (rho0 k c, []) C.gates q p h hp hsq hsp
      simpa using this
    · have := run_skip_two n (rho0 k c, []) C.gates p q h hq hsp hsq
      simpa using this
  push Not at h3
  exfalso
  by_cases ho : C.output = n + 1 + p
  · apply hconst c b
    intro y
    rw [← hev, restr_val k c C hC y, ho]
    have := look_gate n (rho0 k c, []) C.gates p C.gates.length hp le_rfl _ hb
    rw [hlen0, List.take_length] at this
    rw [this]; rfl
  · apply hind
    intro x v
    rw [eval_eq, eval_eq]
    apply indep {k.val, n + 1 + p} C.gates _ _ (by simp)
    · intro j hj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
      exact ofFn_update_getD x k v j hj.1
    · intro q hq
      by_cases hqp : q = p
      · right; subst hqp; simp
      · left
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        · exact h2 q hq hqp
        · exact h3 q hq hqp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hok, ho⟩

end s4_gate

theorem ruleR (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (ha : ∀ c, IsSize n (restr f k c) (cond c a1 a0)) (hnc : ∀ c, NonConst (restr f k c))
    (hdep : restr f k false ≠ restr f k true) (s : ℕ) (h : HasCircuitSize (n + 1) f s) :
    bk a0 a1 ≤ s := by
  obtain ⟨C, hC, hs, hev⟩ := h
  obtain ⟨h1, c2, D2, hD2, hs2, hev2⟩ := s4_gate.rule_main f k C hC hev (fun c => hnc c) hdep
  have hlow : ∀ c (D : Circuit), FanInTwo D →
      (∀ y, D.eval (List.ofFn y) = f (k.insertNth (α := fun _ => Bool) c y)) → cond c a1 a0 ≤ D.size :=
    fun c D hD hevD => (ha c).2 D.size ⟨D, hD, le_rfl, hevD⟩
  obtain ⟨D0, hD0, hs0, hev0⟩ := h1 false
  obtain ⟨D1, hD1, hs1, hev1⟩ := h1 true
  have l0 := hlow false D0 hD0 hev0
  have l1 := hlow true D1 hD1 hev1
  have l2 := hlow c2 D2 hD2 hev2
  have m0 := min_le_left a0 a1
  have m1 := min_le_right a0 a1
  simp only [Circuit.size, Bool.cond_false, Bool.cond_true] at *
  unfold bk
  refine max_le ?_ ?_
  · cases c2 <;> simp only [Bool.cond_false, Bool.cond_true] at l2 <;> omega
  · have := max_le (show a0 ≤ s - 1 by omega) (show a1 ≤ s - 1 by omega)
    omega

def s5_W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem s5_wires (C : Circuit) (x : List Bool) : C.wires x = s5_W C.gates x := rfl

theorem s5_W_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    s5_W (g :: gs) x = s5_W gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

theorem s5_getD_snoc (w : List Bool) (v : Bool) (i : ℕ) :
    (w ++ [v]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then v else false := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  · rw [List.getD_eq_default]; simp; omega

theorem s5_W_getD_lt : ∀ (gs : List Gate) (x : List Bool) (j : ℕ), j < x.length →
    (s5_W gs x).getD j false = x.getD j false
  | [], _, _, _ => rfl
  | g :: gs, x, j, hj => by
    rw [s5_W_cons, s5_W_getD_lt gs _ j (by simp; omega)]
    exact List.getD_append _ _ _ _ hj

theorem s5_W_gate : ∀ (gs : List Gate) (x : List Bool) (p : ℕ) (g : Gate), gs[p]? = some g →
    (∀ i ∈ g.inputs, i < x.length + p) →
    (s5_W gs x).getD (x.length + p) false =
      g.op.eval (g.inputs.map fun i => (s5_W gs x).getD i false)
  | [], _, _, _, h, _ => by simp at h
  | g0 :: gs, x, 0, g, h, hin => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [s5_W_cons, Nat.add_zero, s5_W_getD_lt gs _ _ (by simp), s5_getD_snoc, ite_eq_right (lt_irrefl _),
      ite_eq_left rfl]
    congr 1
    apply List.map_congr_left
    intro i hi
    have := hin i hi
    rw [s5_W_getD_lt gs _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega)]
  | g0 :: gs, x, p + 1, g, h, hin => by
    simp only [List.getElem?_cons_succ] at h
    rw [s5_W_cons]
    have := s5_W_gate gs (x ++ [g0.op.eval (g0.inputs.map fun i => x.getD i false)]) p g h
      (by intro i hi; have := hin i hi; simp; omega)
    simp only [List.length_append, List.length_singleton] at this
    rw [show x.length + (p + 1) = x.length + 1 + p by omega]
    exact this

theorem s5_W_indep (k : ℕ) : ∀ (gs : List Gate) (w w' : List Bool), w.length = w'.length →
    (∀ i, i ≠ k → w.getD i false = w'.getD i false) → (∀ g ∈ gs, k ∉ g.inputs) →
    ∀ i, i ≠ k → (s5_W gs w).getD i false = (s5_W gs w').getD i false
  | [], _, _, _, h, _ => h
  | g :: gs, w, w', hl, h, hg => by
    rw [s5_W_cons, s5_W_cons]
    have hv : (g.inputs.map fun i => w.getD i false) = (g.inputs.map fun i => w'.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact h i (fun e => hg g (by simp) (e ▸ hi))
    rw [hv]
    apply s5_W_indep k gs
    · simp [hl]
    · intro i hi
      rw [s5_getD_snoc, s5_getD_snoc, hl, h i hi]
    · exact fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')

theorem s5_getD_ofFn {n : ℕ} (F : Fin n → Bool) (k : Fin n) :
    (List.ofFn F).getD k.val false = F k := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem s5_wv_input {m : ℕ} (C : Circuit) (x : Fin m → Bool) (i : Fin m) : wv C x i.val = x i := by
  unfold wv; rw [s5_wires, s5_W_getD_lt _ _ _ (by simp), s5_getD_ofFn]

theorem s5_ofFn_ins {n : ℕ} (k : Fin (n + 1)) (x : Fin n → Bool) (b b' : Bool) (i : ℕ)
    (hi : i ≠ k.val) :
    (List.ofFn (Fin.insertNth k b x : Fin (n + 1) → Bool)).getD i false =
      (List.ofFn (Fin.insertNth k b' x : Fin (n + 1) → Bool)).getD i false := by
  by_cases hlt : i < n + 1
  · have key : ∀ j : Fin (n + 1), j ≠ k → Fin.insertNth (α := fun _ => Bool) k b x j =
        Fin.insertNth (α := fun _ => Bool) k b' x j := by
      intro j hj
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.insertNth_apply_succAbove]
    have h1 := s5_getD_ofFn (Fin.insertNth (α := fun _ => Bool) k b x) ⟨i, hlt⟩
    have h2 := s5_getD_ofFn (Fin.insertNth (α := fun _ => Bool) k b' x) ⟨i, hlt⟩
    simp only at h1 h2
    rw [h1, h2]
    exact key _ (fun e => hi (congrArg Fin.val e))
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem s5_reader (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool)
    (hconst : ∀ x, restr f k (!c) x = !c) (hnc : NonConst (restr f k c)) (D : Circuit)
    (hcl : Clean (n + 1) D) (hev : Computes (n + 1) D f) :
    ∃ (q : ℕ) (g : Gate), D.gates[q]? = some g ∧ k.val ∈ g.inputs := by
  by_contra hno
  push Not at hno
  have hg : ∀ g ∈ D.gates, k.val ∉ g.inputs := by
    intro g hgm
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hgm
    exact hno q g hq
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  have hout : D.output ≠ k.val := by
    have h1 := hcl.2.1; have h2 := hcl.1; have h3 := k.isLt; omega
  have key : ∀ z : Fin n → Bool, restr f k c z = !c := by
    intro z
    rw [← hconst z]
    unfold restr
    rw [← hev (Fin.insertNth k c z), ← hev (Fin.insertNth k (!c) z)]
    show (D.wires _).getD D.output false = (D.wires _).getD D.output false
    rw [s5_wires, s5_wires]
    exact s5_W_indep k.val D.gates _ _ (by simp) (fun i hi => s5_ofFn_ins k z c (!c) i hi) hg _ hout
  rw [key x, key y]

theorem s5_not_inputs (n : ℕ) (D : Circuit) (hcl : Clean (n + 1) D) (k : Fin (n + 1)) (p : ℕ)
    (g : Gate) (hp : D.gates[p]? = some g) (hnot : g.op = GateOp.not) (hk : k.val ∈ g.inputs) :
    g.inputs = [k.val] := by
  rcases hcl.2.2.1 p g hp with ⟨-, a, ha, -⟩ | ⟨hop, -⟩
  · rw [ha] at hk ⊢; simp at hk; rw [hk]
  · rcases hop with h | h <;> rw [h] at hnot <;> cases hnot

theorem s5_not_wire (n : ℕ) (D : Circuit) (hcl : Clean (n + 1) D) (k : Fin (n + 1)) (p : ℕ)
    (g : Gate) (hp : D.gates[p]? = some g) (hnot : g.op = GateOp.not) (hk : k.val ∈ g.inputs)
    (x : Fin (n + 1) → Bool) : wv D x (n + 1 + p) = !(x k) := by
  have hin := s5_not_inputs n D hcl k p g hp hnot hk
  unfold wv
  rw [s5_wires]
  have := s5_W_gate D.gates (List.ofFn x) p g hp
    (by intro i hi; rw [hin] at hi; simp at hi; subst hi; simp; have := k.isLt; omega)
  simp only [List.length_ofFn] at this
  rw [this, hnot, hin]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
  rw [s5_W_getD_lt _ _ _ (by simp [k.isLt]), s5_getD_ofFn]

theorem lemmaT_unit (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hconst : ∀ x, restr f k (!c) x = !c) (hnc : NonConst (restr f k c)) (hrig : Rig n (restr f k c) a)
    (C : Circuit) (hC : FanInTwo C) (hev : Computes (n + 1) C f) (hs : C.size ≤ a + 1) : Monotone2 C := by
  have hncf : NonConst f := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨_, _, hxy⟩
  have hnp : ∀ i : Fin (n + 1), ∃ x, f x ≠ x i := by
    intro i
    by_contra h
    push Not at h
    by_cases hik : i = k
    · subst hik
      obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      simp only [restr, h, Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      have h1 := hconst (fun _ => c)
      simp only [restr, h, Fin.insertNth_apply_succAbove] at h1
      cases c <;> simp at h1
  have hRCk : ∀ (D : Circuit) (q : ℕ) (g : Gate), D.gates[q]? = some g → k.val ∈ g.inputs →
      RC n D k c q := fun D q g hq hk =>
    ⟨(List.getElem?_eq_some_iff.1 hq).1, g, k.val, hq, hk, c, fun x => by
      rw [s5_wv_input, Fin.insertNth_apply_same]⟩
  have hlow : ∀ s, HasCircuitSize (n + 1) f s → a + 1 ≤ s := by
    intro s hs
    classical
    have hex : ∃ s, HasCircuitSize (n + 1) f s := ⟨s, hs⟩
    obtain ⟨D, hD, hDs, hDev⟩ := Nat.find_spec hex
    have hopt : ∀ s', HasCircuitSize (n + 1) f s' → D.size ≤ s' :=
      fun s' h' => le_trans hDs (Nat.find_min' hex h')
    obtain ⟨D', hcl, hev', hsz, -⟩ := optimal_clean (n + 1) f hncf hnp D hD hDev hopt
    obtain ⟨q, g, hq, hk⟩ := s5_reader n f k c hconst hnc D' hcl hev'
    obtain ⟨E, hE, hEev, hEs, -⟩ :=
      restrict_remove n f D' hcl hev' k c hnc {q} (by simpa using hRCk D' q g hq hk)
    have h1 := hrig.1.2 E.size ⟨E, hE, le_rfl, hEev⟩
    have h2 := Nat.find_min' hex hs
    rw [Finset.card_singleton] at hEs
    omega
  have hCopt : ∀ s, HasCircuitSize (n + 1) f s → C.size ≤ s := fun s h => le_trans hs (hlow s h)
  obtain ⟨C', hcl, hev', hsz, hnot⟩ := optimal_clean (n + 1) f hncf hnp C hC hev hCopt
  apply mono_of_noNot C hC
  intro hN
  obtain ⟨p, gp, hp, hpop⟩ := hnot hN
  obtain ⟨q, g, hq, hk⟩ := s5_reader n f k c hconst hnc C' hcl hev'
  have hRCq := hRCk C' q g hq hk
  have hcard : (RCset n C' k c).card ≤ 1 := by
    obtain ⟨E, hE, hEev, hEs, -⟩ :=
      restrict_remove n f C' hcl hev' k c hnc (RCset n C' k c) (fun p hp => mem_RCset.1 hp)
    have := hrig.1.2 E.size ⟨E, hE, le_rfl, hEev⟩
    omega
  have hpair : ∀ r r', RC n C' k c r → RC n C' k c r' → r ≠ r' → False := by
    intro r r' hr hr' hne
    have hsub : ({r, r'} : Finset ℕ) ⊆ RCset n C' k c := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_RCset.2 hr
      · exact mem_RCset.2 hr'
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    omega
  by_cases hpRC : RC n C' k c p
  · have hpq : p = q := by
      by_contra hne
      exact hpair p q hpRC hRCq hne
    subst hpq
    obtain rfl : gp = g := Option.some.inj (hp.symm.trans hq)
    have hin := s5_not_inputs n C' hcl k p gp hp hpop hk
    have hwire := s5_not_wire n C' hcl k p gp hp hpop hk
    have hlive := hcl.2.2.2.1 p hpRC.1
    generalize hw : n + 1 + p = w at hlive
    cases hlive with
    | out =>
      obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      have e : ∀ z, restr f k c z = !c := by
        intro z
        unfold restr
        rw [← hev' (Fin.insertNth k c z)]
        show wv C' _ C'.output = _
        rw [← hw, hwire, Fin.insertNth_apply_same]
      rw [e, e]
    | @step r w hr hg =>
      obtain ⟨g', hg', hmem⟩ := hg
      have hRCr : RC n C' k c r :=
        ⟨(List.getElem?_eq_some_iff.1 hg').1, g', w, hg', hmem, !c, fun x => by
          rw [← hw, hwire, Fin.insertNth_apply_same]⟩
      apply hpair p r hpRC hRCr
      rintro rfl
      obtain rfl : gp = g' := Option.some.inj (hp.symm.trans hg')
      rw [hin, List.mem_singleton] at hmem
      have := k.isLt
      omega
  · obtain ⟨E, hE, hEev, hEs, hmono⟩ :=
      restrict_remove n f C' hcl hev' k c hnc {q} (by simpa using hRCq)
    rw [Finset.card_singleton] at hEs
    have hM := hrig.2 E hE (by omega) hEev
    exact hmono ⟨p, ⟨gp, hp, hpop⟩, hpRC⟩ hM

theorem lemmaT (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (ha : ∀ c, IsSize n (restr f k c) (cond c a1 a0)) (hnc : ∀ c, NonConst (restr f k c))
    (hdep : restr f k false ≠ restr f k true)
    (hT : ∀ c : Bool, (c = true → a0 ≤ a1) → (c = false → a1 ≤ a0) → Rig n (restr f k c) (cond c a1 a0))
    (C : Circuit) (hC : FanInTwo C) (hev : Computes (n + 1) C f) (hs : C.size ≤ bk a0 a1) :
    Monotone2 C := by
  have hopt : ∀ s, HasCircuitSize (n + 1) f s → C.size ≤ s :=
    fun s h => le_trans hs (ruleR n f k a0 a1 ha hnc hdep s h)
  have hncf : NonConst f := by
    obtain ⟨x, y, hxy⟩ := hnc false
    exact ⟨_, _, hxy⟩
  have hnp : ∀ i : Fin (n + 1), ∃ x, f x ≠ x i := by
    intro i
    by_contra h
    push Not at h
    by_cases hik : i = k
    · subst hik
      obtain ⟨x, y, hxy⟩ := hnc false
      apply hxy
      simp only [restr, h, Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      apply hdep
      funext x
      simp only [restr, h, Fin.insertNth_apply_succAbove]
  obtain ⟨C', hcl, hev', hsz', hnot⟩ := optimal_clean (n + 1) f hncf hnp C hC hev hopt
  have hcnt : ∀ c, cond c a1 a0 + (RCset n C' k c).card ≤ C'.size := by
    intro c
    obtain ⟨C'', hC'', hev'', hsz'', -⟩ :=
      restrict_remove n f C' hcl hev' k c (hnc c) (RCset n C' k c) (fun p hp => mem_RCset.1 hp)
    have := (ha c).2 C''.size ⟨C'', hC'', le_rfl, hev''⟩
    omega
  obtain ⟨c, hc1, hc0, hle, hnn⟩ :=
    tight_config n f C' hcl hev' k a0 a1 hnc hdep hcnt (by rw [hsz']; exact hs)
  obtain ⟨C'', hC'', hev'', hsz'', hmono⟩ :=
    restrict_remove n f C' hcl hev' k c (hnc c) (RCset n C' k c) (fun p hp => mem_RCset.1 hp)
  have hM : Monotone2 C'' := (hT c hc1 hc0).2 C'' hC'' (by omega) hev''
  apply mono_of_noNot C hC
  intro hN
  obtain ⟨p, hp⟩ := hnot hN
  exact hmono ⟨p, hp, hnn p hp⟩ hM

theorem rplus1_row (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ)
    (ha : ∀ c, IsSize n (restr f k c) (cond c a1 a0)) (hnc : ∀ c, NonConst (restr f k c))
    (hdep : restr f k false ≠ restr f k true)
    (hT : ∀ c : Bool, (c = true → a0 ≤ a1) → (c = false → a1 ≤ a0) → Rig n (restr f k c) (cond c a1 a0))
    (D : Circuit) (hD : Monotone2 D) (hDs : D.size ≤ bk a0 a1 + 1) (hevD : Computes (n + 1) D f) :
    Row (n + 1) f := by
  rintro s ⟨C, hC, hCs, hev⟩
  by_cases h : C.size ≤ bk a0 a1
  · exact ⟨C, lemmaT n f k a0 a1 ha hnc hdep hT C hC hev h, hCs, hev⟩
  · exact ⟨D, hD, by omega, hevD⟩

theorem rplus1_row_unit (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hconst : ∀ x, restr f k (!c) x = !c) (hnc : NonConst (restr f k c)) (hrig : Rig n (restr f k c) a)
    (D : Circuit) (hD : Monotone2 D) (hDs : D.size ≤ a + 2) (hevD : Computes (n + 1) D f) :
    Row (n + 1) f := by
  rintro s ⟨C, hC, hCs, hev⟩
  by_cases h : C.size ≤ a + 1
  · exact ⟨C, lemmaT_unit n f k c a hconst hnc hrig C hC hev h, hCs, hev⟩
  · exact ⟨D, hD, by omega, hevD⟩


theorem rp1_lb :
    ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ),
      (∀ c : Bool, ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n (fun x => f (Fin.insertNth k c x)) s → cond c a1 a0 ≤ s) →
      (∀ c : Bool, ∃ x y : Fin n → Bool, f (Fin.insertNth k c x) ≠ f (Fin.insertNth k c y)) →
      (fun x : Fin n → Bool => f (Fin.insertNth k false x)) ≠ (fun x : Fin n → Bool => f (Fin.insertNth k true x)) →
      (∀ c : Bool, (c = true → a0 ≤ a1) → (c = false → a1 ≤ a0) →
          ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ cond c a1 a0 →
            (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth k c x)) →
            PEqualNP.MetaComplexity.Monotone2 C) →
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
          (∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) →
          C.size ≤ max (min a0 a1 + 2) (max a0 a1 + 1) → PEqualNP.MetaComplexity.Monotone2 C) ∧
      (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
          D.size ≤ max (min a0 a1 + 2) (max a0 a1 + 1) + 1 →
          (∀ x : Fin (n + 1) → Bool, D.eval (List.ofFn x) = f x) →
          ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (n + 1) f s →
            ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
              ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :=
  fun n f k a0 a1 ha hnc hdep hT =>
    ⟨fun C hC hev hs => PEqualNP.Outside.L_lib_7723.lemmaT n f k a0 a1 (fun c => ⟨trivial, ha c⟩) hnc hdep (fun c h1 h0 => ⟨⟨trivial, ha c⟩, hT c h1 h0⟩) C hC hev hs,
     fun D hD hDs hevD => PEqualNP.Outside.L_lib_7723.rplus1_row n f k a0 a1 (fun c => ⟨trivial, ha c⟩) hnc hdep (fun c h1 h0 => ⟨⟨trivial, ha c⟩, hT c h1 h0⟩) D hD hDs hevD⟩

end PEqualNP.Outside.L_lib_7723

theorem PEqualNP.Outside.L_lib_7723 :
    ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a0 a1 : ℕ),
      let f0 : (Fin n → Bool) → Bool := fun x => f (Fin.insertNth (α := fun _ => Bool) k false x);
      let f1 : (Fin n → Bool) → Bool := fun x => f (Fin.insertNth (α := fun _ => Bool) k true x);
      let b : ℕ := max (min a0 a1 + 2) (max a0 a1 + 1);
      (∃ x y : Fin n → Bool, f0 x ≠ f0 y) →
      (∃ x y : Fin n → Bool, f1 x ≠ f1 y) →
      (∃ x : Fin n → Bool, f0 x ≠ f1 x) →
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
        (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f0 x) → a0 ≤ C.size) →
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
        (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f1 x) → a1 ≤ C.size) →
      (a1 ≤ a0 → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ a0 →
        (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f0 x) →
        PEqualNP.MetaComplexity.Monotone2 C) →
      (a0 ≤ a1 → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ a1 →
        (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f1 x) →
        PEqualNP.MetaComplexity.Monotone2 C) →
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ b →
        (∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) →
        PEqualNP.MetaComplexity.Monotone2 C) ∧
      ((∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
        M.size ≤ b + 1 ∧ ∀ x : Fin (n + 1) → Bool, M.eval (List.ofFn x) = f x) →
      ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (n + 1) f s →
        ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
          M.size ≤ s ∧ ∀ x : Fin (n + 1) → Bool, M.eval (List.ofFn x) = f x) := by
  intro n f k a0 a1
  dsimp only
  intro hnc0 hnc1 hdiff hlb0 hlb1 hr0 hr1
  have ha : ∀ c : Bool, ∀ s : ℕ,
      PEqualNP.MetaComplexity.HasCircuitSize n (fun x => f (Fin.insertNth k c x)) s → cond c a1 a0 ≤ s := by
    intro c s hs
    obtain ⟨C, hC, hCs, hev⟩ := hs
    cases c
    · exact le_trans (hlb0 C hC hev) hCs
    · exact le_trans (hlb1 C hC hev) hCs
  have hnc : ∀ c : Bool, ∃ x y : Fin n → Bool, f (Fin.insertNth k c x) ≠ f (Fin.insertNth k c y) := by
    intro c
    cases c
    · exact hnc0
    · exact hnc1
  have hdep : (fun x : Fin n → Bool => f (Fin.insertNth k false x)) ≠
      (fun x : Fin n → Bool => f (Fin.insertNth k true x)) := by
    intro h
    obtain ⟨x, hx⟩ := hdiff
    exact hx (congrFun h x)
  have hT : ∀ c : Bool, (c = true → a0 ≤ a1) → (c = false → a1 ≤ a0) →
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ cond c a1 a0 →
        (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (Fin.insertNth k c x)) →
        PEqualNP.MetaComplexity.Monotone2 C := by
    intro c h1 h0
    cases c
    · exact hr0 (h0 rfl)
    · exact hr1 (h1 rfl)
  obtain ⟨hTb, hRow⟩ := PEqualNP.Outside.L_lib_7723.rp1_lb n f k a0 a1 ha hnc hdep hT
  refine ⟨fun C hC hs hev => hTb C hC hev hs, ?_⟩
  rintro ⟨M, hM, hMs, hev⟩
  exact hRow M hM hMs hev

