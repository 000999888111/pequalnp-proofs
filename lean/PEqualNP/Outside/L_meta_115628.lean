import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115628

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Computes (m : ℕ) (C : Circuit) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x

def restr {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (Fin.insertNth k c x)

def NonConst {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop := ∃ x y, f x ≠ f y

def HasMono (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x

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

theorem s1_shrink {m : ℕ} {f : (Fin m → Bool) → Bool} (D : Circuit) (hD : FanInTwo D) (hDm : Monotone2 D)
    (hev : Computes m D f) (hopt : ∀ s, HasMono m f s → D.size ≤ s) (p r : ℕ)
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
  have hEm : Monotone2 E := by
    intro g hg
    simp only [E, s1_del, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g0, hg0, rfl⟩
    · exact hDm g (List.mem_of_mem_take hg)
    · have := hDm g0 (List.mem_of_mem_drop hg0)
      simpa [s1_relab] using this
  have := hopt E.size ⟨E, hEm, le_rfl, hEv⟩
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
    (hnp : ∀ i : Fin m, ∃ x, f x ≠ x i) (D : Circuit) (hD : FanInTwo D) (hDm : Monotone2 D)
    (hP : ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g →
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 ∧
      (g.op = GateOp.not → g.inputs.length ≤ 1) ∧ ∀ a b, g.inputs = [a, b] → a ≤ b)
    (hev : Computes m D f) (hopt : ∀ s, HasMono m f s → D.size ≤ s) : Clean m D := by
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
    exact s1_shrink D hD hDm hev hopt p _ hp (fun x _ _ _ _ _ => hr x) (Or.inr hr)
  have hA2 : ∀ p, p < D.size → ∀ w, w < m + p →
      ¬ ∀ x : Fin m → Bool, s1_V D.gates m (s1_ext x) (fun _ => none) (m + p) =
        s1_V D.gates m (s1_ext x) (fun _ => none) w := by
    intro p hp w hw h
    have hr : ∀ x : Fin m → Bool, s1_Good D.gates m p w (s1_ext x) :=
      fun x => Or.inl ⟨hw, (h x).symm⟩
    exact s1_shrink D hD hDm hev hopt p _ hp (fun x _ _ _ _ _ => hr x) (Or.inr hr)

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
    apply s1_shrink D hD hDm hev hopt (S.max' hS) (m + D.gates.length) hp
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
    apply s1_shrink D hD hDm hev hopt (S.max' hS) (m + D.gates.length) hp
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
    (hCm : Monotone2 C) (hev : Computes m C f) (hopt : ∀ s, HasMono m f s → C.size ≤ s) :
    ∃ C' : Circuit, Clean m C' ∧ Computes m C' f ∧ C'.size = C.size ∧ Monotone2 C' := by
  have hC : FanInTwo C := fanInTwo_of_mono C hCm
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
  have hDm : Monotone2 D := by
    intro g hg
    simp only [D, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    refine ⟨?_, (s1_nrm_props g0 (hops g0 hg0) (hC g0 hg0).2).2.1⟩
    rw [(s1_nrm_props g0 (hops g0 hg0) (hC g0 hg0).2).1]
    exact (hCm g0 hg0).1
  exact ⟨D, s1_clean m f hnc hnp D hD hDm hP hevD (by rw [hsz]; exact hopt), hevD, hsz, hDm⟩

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
      ((∃ p, IsNot C p ∧ ¬ RC n C k c p) → ¬ Monotone2 C') ∧ (Monotone2 C → Monotone2 C') := by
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
  refine ⟨s2_C n C k c, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro hm g' hg'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg'
    have hp' : p < C.size := by
      unfold s2_keep at hp
      simpa using (List.mem_filter.1 hp).1
    obtain ⟨g, hg⟩ : ∃ g, C.gates[p]? = some g :=
      ⟨_, List.getElem?_eq_getElem (show p < C.gates.length from hp')⟩
    have hgm := hm g (List.mem_of_getElem? hg)
    simp only [s2_ng, hg, Option.getD_some, List.length_map]
    exact hgm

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

def LB (m : ℕ) (f : (Fin m → Bool) → Bool) (a : ℕ) : Prop :=
  ∀ C : Circuit, Monotone2 C → Computes m C f → a ≤ C.size

def NonProj {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop := ∀ i : Fin m, ∃ x, f x ≠ x i

def DepFix {m : ℕ} (f : (Fin m → Bool) → Bool) (w : Fin m) (d : Bool) (k : Fin m) : Prop :=
  ∃ x : Fin m → Bool, x w = d ∧ f x ≠ f (Function.update x k (!x k))

theorem LB_congr {m : ℕ} {f g : (Fin m → Bool) → Bool} {a : ℕ} (h : ∀ x, f x = g x)
    (hf : LB m f a) : LB m g a :=
  fun C hC hev => hf C hC (fun x => (hev x).trans (h x).symm)

theorem min_clean {m : ℕ} {f : (Fin m → Bool) → Bool} {s : ℕ} (hnc : NonConst f) (hnp : NonProj f)
    (h : HasMono m f s) :
    ∃ D : Circuit, Clean m D ∧ Computes m D f ∧ Monotone2 D ∧ D.size ≤ s := by
  classical
  have hex : ∃ s, HasMono m f s := ⟨s, h⟩
  obtain ⟨C, hCm, hCs, hCev⟩ := Nat.find_spec hex
  have hopt : ∀ s', HasMono m f s' → C.size ≤ s' :=
    fun s' hs' => le_trans hCs (Nat.find_min' hex hs')
  obtain ⟨D, hcl, hev, hsz, hDm⟩ := optimal_clean m f hnc hnp C hCm hCev hopt
  exact ⟨D, hcl, hev, hDm, by rw [hsz]; exact le_trans hCs (Nat.find_min' hex h)⟩

theorem elim {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hnc : NonConst f) (hnp : NonProj f) (hrnc : NonConst (restr f k c))
    (hdep : restr f k false ≠ restr f k true) (hlb : LB n (restr f k c) a) :
    LB (n + 1) f (a + 1) := by
  intro C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ := min_clean hnc hnp ⟨C, hCm, le_rfl, hCev⟩
  obtain ⟨p, g, hg, hk⟩ := s3_reader n f D hcl hev k hdep
  have hrc : RC n D k c p := s3_rc hg hk (s2_constW_k n D k c)
  obtain ⟨C', -, hev', hsz', -, hm'⟩ :=
    restrict_remove n f D hcl hev k c hrnc {p} (by simpa using hrc)
  have := hlb C' (hm' hDm) hev'
  simp only [Finset.card_singleton] at hsz'
  omega

theorem kill2 {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) (hDm : Monotone2 D) (k : Fin (n + 1)) (c : Bool)
    (hrnc : NonConst (restr f k c)) {q : ℕ} {g : Gate} (hg : D.gates[q]? = some g)
    (hk : (k : ℕ) ∈ g.inputs) (hctl : (g.op = GateOp.or → c = true) ∧ (g.op = GateOp.and → c = false)) :
    ∃ C' : Circuit, Monotone2 C' ∧ Computes n C' (restr f k c) ∧ C'.size + 2 ≤ D.size := by
  have hconst : ConstW n D k c (n + 1 + q) :=
    s3_kill hcl hg hk (fun x => s3_constk_val D k c x) hctl
  obtain ⟨q2, g2, hq, hg2, hr⟩ :=
    s3_succ n f D hcl hev k c hrnc q (s3_lt_of_getElem_some hg) hconst
  obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev k c hrnc {q, q2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact s3_rc hg hk (s2_constW_k n D k c)
    · exact s3_rc hg2 hr hconst)
  refine ⟨C', hm' hDm, hev', ?_⟩
  rw [Finset.card_pair (by omega)] at hsz'
  omega

theorem two_readers {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) (hDm : Monotone2 D) (k : Fin (n + 1)) (c : Bool)
    (hrnc : NonConst (restr f k c)) {q1 q2 : ℕ} {g1 g2 : Gate} (hne : q1 ≠ q2)
    (hg1 : D.gates[q1]? = some g1) (hk1 : (k : ℕ) ∈ g1.inputs)
    (hg2 : D.gates[q2]? = some g2) (hk2 : (k : ℕ) ∈ g2.inputs) :
    ∃ C' : Circuit, Monotone2 C' ∧ Computes n C' (restr f k c) ∧ C'.size + 2 ≤ D.size := by
  obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev k c hrnc {q1, q2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact s3_rc hg1 hk1 (s2_constW_k n D k c)
    · exact s3_rc hg2 hk2 (s2_constW_k n D k c))
  refine ⟨C', hm' hDm, hev', ?_⟩
  rw [Finset.card_pair hne] at hsz'
  omega

theorem op_of_mono {D : Circuit} (hDm : Monotone2 D) {q : ℕ} {g : Gate} (hg : D.gates[q]? = some g) :
    g.op = GateOp.and ∨ g.op = GateOp.or := by
  have := (hDm g (List.mem_of_getElem? hg)).1
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem ruleRm {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (a : ℕ)
    (hnc : NonConst f) (hnp : NonProj f) (h0 : NonConst (restr f k false))
    (h1 : NonConst (restr f k true)) (hdep : restr f k false ≠ restr f k true)
    (l0 : LB n (restr f k false) a) (l1 : LB n (restr f k true) a) : LB (n + 1) f (a + 2) := by
  intro C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ := min_clean hnc hnp ⟨C, hCm, le_rfl, hCev⟩
  obtain ⟨p, g, hg, hk⟩ := s3_reader n f D hcl hev k hdep
  rcases op_of_mono hDm hg with hop | hop
  · obtain ⟨C', hm, he, hs⟩ := kill2 hcl hev hDm k false h0 hg hk
      ⟨fun h => (by rw [hop] at h; cases h), fun _ => rfl⟩
    have := l0 C' hm he
    omega
  · obtain ⟨C', hm, he, hs⟩ := kill2 hcl hev hDm k true h1 hg hk
      ⟨fun _ => rfl, fun h => (by rw [hop] at h; cases h)⟩
    have := l1 C' hm he
    omega

theorem indep_wire {m : ℕ} {D : Circuit} (hcl : Clean m D) (i : ℕ) (x x' : Fin m → Bool)
    (hx : ∀ j : Fin m, (j : ℕ) ≠ i → x j = x' j)
    (hg : ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g → i ∈ g.inputs → wv D x (m + q) = wv D x' (m + q)) :
    ∀ w, w ≠ i → wv D x w = wv D x' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwm : w < m
    · rw [s3_wv_input D x w hwm, s3_wv_input D x' w hwm]
      exact hx _ hw
    · obtain ⟨q, rfl⟩ : ∃ q, w = m + q := ⟨w - m, by omega⟩
      by_cases hq : q < D.gates.length
      · obtain ⟨g, hgq⟩ : ∃ g, D.gates[q]? = some g := ⟨D.gates[q], List.getElem?_eq_getElem hq⟩
        by_cases hig : i ∈ g.inputs
        · exact hg q g hgq hig
        · have hin := s3_inputs_lt hcl hgq
          rw [s3_wv_gate D x q g hgq hin, s3_wv_gate D x' q g hgq hin]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact ih j (hin j hj) (fun h => hig (h ▸ hj))
      · rw [s2_wv_ge D x _ (by unfold Circuit.size; omega), s2_wv_ge D x' _ (by unfold Circuit.size; omega)]

theorem eval_wv {m : ℕ} (D : Circuit) (x : Fin m → Bool) : D.eval (List.ofFn x) = wv D x D.output := rfl

theorem gate0_indep {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) {g0 : Gate} (hg0 : D.gates[0]? = some g0)
    (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or) {a b : ℕ} (hin : g0.inputs = [a, b])
    (i j : ℕ) (hij : (i = a ∧ j = b) ∨ (i = b ∧ j = a)) (hi : i < n + 1) (hj : j < n + 1) (hji : j ≠ i)
    (huniq : ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g → i ∈ g.inputs → q = 0) (x x' : Fin (n + 1) → Bool)
    (hx : ∀ l : Fin (n + 1), (l : ℕ) ≠ i → x l = x' l)
    (hjv : (g0.op = GateOp.and → x ⟨j, hj⟩ = false) ∧ (g0.op = GateOp.or → x ⟨j, hj⟩ = true)) :
    f x = f x' := by
  rw [← hev x, ← hev x', eval_wv, eval_wv]
  have hin0 := s3_inputs_lt hcl hg0
  have hxj : x' ⟨j, hj⟩ = x ⟨j, hj⟩ := (hx ⟨j, hj⟩ hji).symm
  have hwj : ∀ y : Fin (n + 1) → Bool, wv D y j = y ⟨j, hj⟩ := fun y => s3_wv_input D y j hj
  apply indep_wire hcl i x x' hx
  · intro q g hg hig
    have := huniq q g hg hig
    subst this
    rw [hg0] at hg
    cases hg
    rw [s3_wv_gate D x 0 g0 hg0 hin0, s3_wv_gate D x' 0 g0 hg0 hin0, hin]
    rcases hop with hop | hop
    · rw [hop]
      have hv := hjv.1 hop
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [GateOp.eval, hwj, hxj, hv]
      · simp [GateOp.eval, hwj, hxj, hv]
    · rw [hop]
      have hv := hjv.2 hop
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [GateOp.eval, hwj, hxj, hv]
      · simp [GateOp.eval, hwj, hxj, hv]
  · have h1 := hcl.1
    have h2 := hcl.2.1
    omega

theorem lock {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (t : ℕ) (c : Fin (n + 1) → Bool)
    (hnc : NonConst f) (hnp : NonProj f) (hlb : LB (n + 1) f (t + 1))
    (hs : ∀ k : Fin (n + 1), k ≠ 0 → NonConst (restr f k (c k)) ∧ LB n (restr f k (c k)) t)
    (hfact : ∀ u v : Fin (n + 1), u < v → (u = 0 ∨ c u = c v) →
      DepFix f u (!c v) v ∨ (u ≠ 0 ∧ DepFix f v (!c v) u)) :
    LB (n + 1) f (t + 2) := by
  intro C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ := min_clean hnc hnp ⟨C, hCm, le_rfl, hCev⟩
  have hDl := hlb D hDm hev

  have hA : ∀ k : Fin (n + 1), k ≠ 0 → ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g → (k : ℕ) ∈ g.inputs →
      (g.op = GateOp.and → c k = true) ∧ (g.op = GateOp.or → c k = false) := by
    intro k hk q g hg hkg
    obtain ⟨hnck, hlbk⟩ := hs k hk
    constructor
    · intro hop
      by_contra hck
      have hck' : c k = false := by simpa using hck
      obtain ⟨C', hm, he, hsz⟩ := kill2 hcl hev hDm k (c k) hnck hg hkg
        ⟨fun h => (by rw [hop] at h; cases h), fun _ => hck'⟩
      have := hlbk C' hm he
      omega
    · intro hop
      by_contra hck
      have hck' : c k = true := by simpa using hck
      obtain ⟨C', hm, he, hsz⟩ := kill2 hcl hev hDm k (c k) hnck hg hkg
        ⟨fun _ => hck', fun h => (by rw [hop] at h; cases h)⟩
      have := hlbk C' hm he
      omega

  have hB : ∀ k : Fin (n + 1), k ≠ 0 → ∀ (q1 : ℕ) (g1 : Gate) (q2 : ℕ) (g2 : Gate), D.gates[q1]? = some g1 → (k : ℕ) ∈ g1.inputs →
      D.gates[q2]? = some g2 → (k : ℕ) ∈ g2.inputs → q1 = q2 := by
    intro k hk q1 g1 q2 g2 hg1 hk1 hg2 hk2
    by_contra hne
    obtain ⟨hnck, hlbk⟩ := hs k hk
    obtain ⟨C', hm, he, hsz⟩ := two_readers hcl hev hDm k (c k) hnck hne hg1 hk1 hg2 hk2
    have := hlbk C' hm he
    omega

  have hpos := hcl.1
  obtain ⟨g0, hg0⟩ : ∃ g, D.gates[0]? = some g :=
    ⟨D.gates[0]'(by unfold Circuit.size at hpos; omega), List.getElem?_eq_getElem _⟩
  have hop := op_of_mono hDm hg0
  obtain ⟨a, b, hin, hab, hb⟩ : ∃ a b, g0.inputs = [a, b] ∧ a < b ∧ b < n + 1 + 0 := by
    rcases hcl.2.2.1 0 g0 hg0 with ⟨hn, -⟩ | ⟨-, a, b, h1, h2, h3⟩
    · rcases hop with h | h <;> rw [h] at hn <;> cases hn
    · exact ⟨a, b, h1, h2, h3⟩
  have hamem : a ∈ g0.inputs := by rw [hin]; simp
  have hbmem : b ∈ g0.inputs := by rw [hin]; simp
  set u : Fin (n + 1) := ⟨a, by omega⟩ with hu
  set v : Fin (n + 1) := ⟨b, by omega⟩ with hv
  have huv : u < v := by rw [Fin.lt_def]; exact hab
  have hv0 : v ≠ 0 := by intro h; rw [Fin.ext_iff] at h; simp [hv] at h; omega
  have hcv := hA v hv0 0 g0 hg0 hbmem
  have hcase : u = 0 ∨ c u = c v := by
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      have hcu := hA u hu0 0 g0 hg0 hamem
      rcases hop with h | h
      · rw [hcu.1 h, hcv.1 h]
      · rw [hcu.2 h, hcv.2 h]
  have hctl : ∀ y : Fin (n + 1) → Bool, y = y → ∀ e : Bool, e = !c v →
      (g0.op = GateOp.and → e = false) ∧ (g0.op = GateOp.or → e = true) := by
    intro y _ e he
    subst he
    constructor
    · intro h; rw [hcv.1 h]; rfl
    · intro h; rw [hcv.2 h]; rfl
  rcases hfact u v huv hcase with ⟨x, hxu, hne⟩ | ⟨hu0, x, hxv, hne⟩
  · apply hne
    refine gate0_indep hcl hev hg0 hop hin b a (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega)
      (fun q g hg hig => (hB v hv0 q g 0 g0 hg hig hg0 hbmem)) x _ ?_ ?_
    · intro l hl
      rw [Function.update_of_ne]
      intro h; apply hl; rw [h]
    · exact hctl x rfl _ hxu
  · apply hne
    refine gate0_indep hcl hev hg0 hop hin a b (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by omega)
      (fun q g hg hig => (hB u hu0 q g 0 g0 hg hig hg0 hamem)) x _ ?_ ?_
    · intro l hl
      rw [Function.update_of_ne]
      intro h; apply hl; rw [h]
    · exact hctl x rfl _ hxv

def ext {n : ℕ} (x : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false

def insZ (k : ℕ) (c : Bool) (z : ℕ → Bool) : ℕ → Bool :=
  fun i => if i < k then z i else if i = k then c else z (i - 1)

def zf (n : ℕ) (Φ : (ℕ → Bool) → Bool) : (Fin n → Bool) → Bool := fun x => Φ (ext x)

def bz (n M : ℕ) : ℕ → Bool := fun i => if i < n then M.testBit i else false

def dec (n M : ℕ) : Fin n → Bool := fun i => M.testBit i

theorem ext_dec (n M : ℕ) : ext (dec n M) = bz n M := by
  funext i
  unfold ext dec bz
  by_cases h : i < n <;> simp [h]

theorem ext_insertNth {n : ℕ} (k : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    ext (Fin.insertNth k c x) = insZ k c (ext x) := by
  funext i
  simp only [ext, insZ]
  by_cases hik : i < (k : ℕ)
  · have hi : i < n := by omega
    have hi1 : i < n + 1 := by omega
    simp only [hi1, hik, hi, ↓reduceDIte, ↓reduceIte]
    have : (⟨i, hi1⟩ : Fin (n + 1)) = k.succAbove ⟨i, hi⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using hik)]
      rfl
    rw [this, Fin.insertNth_apply_succAbove]
  · by_cases hik' : i = (k : ℕ)
    · subst hik'
      simp only [k.isLt, hik, ↓reduceDIte, ↓reduceIte]
      simp
    · simp only [hik, hik', ↓reduceIte]
      by_cases hi : i < n + 1
      · have hi' : i - 1 < n := by omega
        simp only [hi, hi', ↓reduceDIte]
        have : (⟨i, hi⟩ : Fin (n + 1)) = k.succAbove ⟨i - 1, hi'⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
          ext; simp; omega
        rw [this, Fin.insertNth_apply_succAbove]
      · simp only [hi, ↓reduceDIte]
        rw [eq_comm, dite_eq_right_iff]
        intro h
        omega

theorem restr_zf {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) :
    restr (zf (n + 1) Φ) k c = zf n (fun z => Φ (insZ k c z)) := by
  funext x
  simp only [restr, zf, ext_insertNth]

def encL : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * encL l

theorem testBit_encL : ∀ (l : List Bool) (i : ℕ), (encL l).testBit i = l.getD i false
  | [], i => by simp [encL]
  | b :: l, 0 => by
    cases b <;> simp [encL, Nat.testBit_zero]
  | b :: l, i + 1 => by
    rw [Nat.testBit_succ]
    have : (encL (b :: l)) / 2 = encL l := by
      have := Bool.toNat_le b
      simp only [encL]
      omega
    rw [this, testBit_encL l i]
    simp

theorem encL_lt : ∀ l : List Bool, encL l < 2 ^ l.length
  | [] => by simp [encL]
  | b :: l => by
    have := encL_lt l
    cases b <;> simp [encL, pow_succ] <;> omega

theorem ext_eq_bz {n : ℕ} (x : Fin n → Bool) : ∃ M, M < 2 ^ n ∧ ext x = bz n M := by
  refine ⟨encL (List.ofFn x), by simpa using encL_lt (List.ofFn x), ?_⟩
  funext i
  unfold ext bz
  rw [testBit_encL]
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | N + 1, g => g N && allBelow N g

theorem allBelow_sound : ∀ (N : ℕ) (g : ℕ → Bool), allBelow N g = true → ∀ M, M < N → g M = true
  | 0, _, _, M, hM => absurd hM (Nat.not_lt_zero M)
  | N + 1, g, h, M, hM => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hM with hM | rfl
    · exact allBelow_sound N g h.2 M hM
    · exact h.1

theorem zf_eq_of_check {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool)
    (h : allBelow (2 ^ n) (fun M => Φ (bz n M) == Ψ (bz n M)) = true) :
    ∀ x, zf n Φ x = zf n Ψ x := by
  intro x
  obtain ⟨M, hM, hx⟩ := ext_eq_bz x
  have := allBelow_sound _ _ h M hM
  simp only [zf, hx]
  simpa using this

theorem nonConst_zf {n : ℕ} (Φ : (ℕ → Bool) → Bool) (M1 M2 : ℕ)
    (h : Φ (bz n M1) ≠ Φ (bz n M2)) : NonConst (zf n Φ) :=
  ⟨dec n M1, dec n M2, by simpa only [zf, ext_dec] using h⟩

theorem nonProj_zf {n : ℕ} (Φ : (ℕ → Bool) → Bool) (W : ℕ → ℕ)
    (h : ∀ i : Fin n, Φ (bz n (W i)) ≠ (W i).testBit i) : NonProj (zf n Φ) := by
  intro i
  refine ⟨dec n (W i), ?_⟩
  simpa only [zf, ext_dec, dec] using h i

theorem dep_zf {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (M : ℕ)
    (h : Φ (insZ k false (bz n M)) ≠ Φ (insZ k true (bz n M))) :
    restr (zf (n + 1) Φ) k false ≠ restr (zf (n + 1) Φ) k true := by
  rw [restr_zf, restr_zf]
  intro he
  have := congrFun he (dec n M)
  simp only [zf, ext_dec] at this
  exact h this

theorem depFix_zf {n : ℕ} (Φ : (ℕ → Bool) → Bool) (w k : Fin n) (d : Bool) (M M' : ℕ)
    (hw : M.testBit w = d) (hM' : ∀ i : Fin n, M'.testBit i = (if i = k then !M.testBit k else M.testBit i))
    (h : Φ (bz n M) ≠ Φ (bz n M')) : DepFix (zf n Φ) w d k := by
  refine ⟨dec n M, hw, ?_⟩
  have : Function.update (dec n M) k (!dec n M k) = dec n M' := by
    funext i
    rw [show dec n M' i = M'.testBit i from rfl, hM' i]
    by_cases hi : i = k
    · subst hi; simp [dec]
    · rw [Function.update_of_ne hi]; simp only [hi, ↓reduceIte]; rfl
  rw [this]
  simpa only [zf, ext_dec] using h

def bitsOf (g : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, N + 1 => (g i).toNat + 2 * bitsOf g (i + 1) N

theorem testBit_bitsOf (g : ℕ → Bool) : ∀ (N i r : ℕ),
    (bitsOf g i N).testBit r = (decide (r < N) && g (i + r))
  | 0, i, r => by simp [bitsOf]
  | N + 1, i, 0 => by
    cases h : g i <;> simp [bitsOf, h, Nat.testBit_zero]
  | N + 1, i, r + 1 => by
    rw [Nat.testBit_succ]
    have : bitsOf g i (N + 1) / 2 = bitsOf g (i + 1) N := by
      have := Bool.toNat_le (g i)
      simp only [bitsOf]
      omega
    rw [this, testBit_bitsOf g N (i + 1) r]
    simp only [Nat.add_lt_add_iff_right]
    congr 2
    omega

def opv (o : Bool) (a b : ℕ) : ℕ := if o then a &&& b else a ||| b

def stepS (T FULL : ℕ) (rec : List ℕ → Bool) (ws : List ℕ) : Bool :=
  (List.range ws.length).all fun b => (List.range b).all fun a => [true, false].all fun o =>
    (opv o (ws.getD a 0) (ws.getD b 0) == 0) || (opv o (ws.getD a 0) (ws.getD b 0) == FULL) ||
    ws.contains (opv o (ws.getD a 0) (ws.getD b 0)) ||
    ((opv o (ws.getD a 0) (ws.getD b 0) != T) && rec (ws ++ [opv o (ws.getD a 0) (ws.getD b 0)]))

def noExt (T FULL : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | r + 1, ws => stepS T FULL (noExt T FULL r) ws

def ttm (m : ℕ) (D : Circuit) (w : ℕ) : ℕ := bitsOf (fun r => wv D (dec m r) w) 0 (2 ^ m)

theorem dec_surj {m : ℕ} (x : Fin m → Bool) : ∃ r, r < 2 ^ m ∧ dec m r = x := by
  obtain ⟨M, hM, hx⟩ := ext_eq_bz x
  refine ⟨M, hM, ?_⟩
  funext i
  have := congrFun hx i
  simp only [ext, bz, i.isLt, ↓reduceDIte, ↓reduceIte] at this
  exact this.symm

theorem ttm_eq {m : ℕ} {D : Circuit} {w1 w2 : ℕ} (h : ttm m D w1 = ttm m D w2) :
    ∀ x : Fin m → Bool, wv D x w1 = wv D x w2 := by
  intro x
  obtain ⟨r, hr, rfl⟩ := dec_surj x
  have := congrArg (fun t => t.testBit r) h
  simpa [ttm, testBit_bitsOf, hr] using this

theorem ttm_const {m : ℕ} {D : Circuit} {w : ℕ} {b : Bool} (h : ttm m D w = bitsOf (fun _ => b) 0 (2 ^ m)) :
    ∀ x : Fin m → Bool, wv D x w = b := by
  intro x
  obtain ⟨r, hr, rfl⟩ := dec_surj x
  have := congrArg (fun t => t.testBit r) h
  simpa [ttm, testBit_bitsOf, hr] using this

theorem ttm_gate {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) {q : ℕ} {g : Gate}
    (hg : D.gates[q]? = some g) :
    ∃ a b o, a < b ∧ b < m + q ∧ ttm m D (m + q) = opv o (ttm m D a) (ttm m D b) := by
  rcases s3_clean_gate hcl hg with ⟨hn, -⟩ | ⟨-, a, b, hin, hv⟩ | ⟨-, a, b, hin, hv⟩
  · rcases op_of_mono hDm hg with h | h <;> rw [h] at hn <;> cases hn
  · obtain ⟨hab, hb⟩ : a < b ∧ b < m + q := by
      rcases hcl.2.2.1 q g hg with ⟨-, a', h, -⟩ | ⟨-, a', b', h1, h2, h3⟩
      · rw [hin] at h; cases h
      · rw [hin] at h1; injection h1 with e1 e2; injection e2 with e2; subst e1; subst e2; exact ⟨h2, h3⟩
    refine ⟨a, b, true, hab, hb, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [opv, ↓reduceIte, Nat.testBit_and, ttm, testBit_bitsOf, hv]
    cases decide (r < 2 ^ m) <;> simp
  · obtain ⟨hab, hb⟩ : a < b ∧ b < m + q := by
      rcases hcl.2.2.1 q g hg with ⟨-, a', h, -⟩ | ⟨-, a', b', h1, h2, h3⟩
      · rw [hin] at h; cases h
      · rw [hin] at h1; injection h1 with e1 e2; injection e2 with e2; subst e1; subst e2; exact ⟨h2, h3⟩
    refine ⟨a, b, false, hab, hb, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [opv, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, ttm, testBit_bitsOf, hv]
    cases decide (r < 2 ^ m) <;> simp

def wsOf (m : ℕ) (D : Circuit) (j : ℕ) : List ℕ := (List.range (m + j)).map (ttm m D)

theorem stepS_get {T FULL : ℕ} {rec : List ℕ → Bool} {ws : List ℕ} {a b : ℕ} (o : Bool)
    (hb : b < ws.length) (hab : a < b) (h : stepS T FULL rec ws = true) :
    ((opv o (ws.getD a 0) (ws.getD b 0) == 0) || (opv o (ws.getD a 0) (ws.getD b 0) == FULL) ||
    ws.contains (opv o (ws.getD a 0) (ws.getD b 0)) ||
    ((opv o (ws.getD a 0) (ws.getD b 0) != T) && rec (ws ++ [opv o (ws.getD a 0) (ws.getD b 0)]))) = true := by
  unfold stepS at h
  rw [List.all_eq_true] at h
  have h1 := h b (List.mem_range.2 hb)
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.2 hab)
  rw [List.all_eq_true] at h2
  exact h2 o (by cases o <;> simp)

theorem search_step {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) (T FULL : ℕ)
    (hF : bitsOf (fun _ => true) 0 (2 ^ m) = FULL) (r j : ℕ)
    (hj : j < D.size) (h : noExt T FULL (r + 1) (wsOf m D j) = true) :
    ttm m D (m + j) ≠ T ∧ noExt T FULL r (wsOf m D (j + 1)) = true := by
  obtain ⟨g, hg⟩ : ∃ g, D.gates[j]? = some g :=
    ⟨D.gates[j]'hj, List.getElem?_eq_getElem _⟩
  obtain ⟨a, b, o, hab, hb, hv⟩ := ttm_gate hcl hDm hg
  have hlen : (wsOf m D j).length = m + j := by simp [wsOf]
  have hga : (wsOf m D j).getD a 0 = ttm m D a := by
    simp [wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show a < m + j by omega)]
  have hgb : (wsOf m D j).getD b 0 = ttm m D b := by
    simp [wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  have h1 := stepS_get (rec := noExt T FULL r) o (by rw [hlen]; exact hb) hab h
  rw [hga, hgb, ← hv] at h1
  have hne0 : ttm m D (m + j) ≠ 0 := by
    intro h0
    have hc := hcl.2.2.2.2.1 j hj false
    apply hc
    refine ttm_const ?_
    rw [h0]
    apply Nat.eq_of_testBit_eq
    intro r
    simp [testBit_bitsOf]
  have hneF : ttm m D (m + j) ≠ FULL := by
    intro h0
    have hc := hcl.2.2.2.2.1 j hj true
    apply hc
    exact ttm_const (by rw [h0, hF])
  have hnem : (wsOf m D j).contains (ttm m D (m + j)) = false := by
    by_contra hc
    simp only [Bool.not_eq_false, List.contains_iff_mem, wsOf, List.mem_map, List.mem_range] at hc
    obtain ⟨w, hw, hweq⟩ := hc
    exact hcl.2.2.2.2.2 j hj w hw (ttm_eq hweq.symm)
  simp only [hne0, hneF, hnem, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    false_or, Bool.false_eq_true] at h1
  refine ⟨h1.1, ?_⟩
  have : wsOf m D (j + 1) = wsOf m D j ++ [ttm m D (m + j)] := by
    simp [wsOf, show m + (j + 1) = (m + j) + 1 by omega, List.range_succ]
  rw [this]
  exact h1.2

theorem search_iter {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) (T FULL : ℕ)
    (hF : bitsOf (fun _ => true) 0 (2 ^ m) = FULL)
    (hT : ttm m D D.output = T) : ∀ d j, j + d + 1 = D.size →
    noExt T FULL (d + 1) (wsOf m D j) = true → False := by
  intro d
  induction d with
  | zero =>
    intro j hj h
    have hout : D.output = m + j := by rw [hcl.2.1]; omega
    exact (search_step hcl hDm T FULL hF 0 j (by omega) h).1 (by rw [← hout]; exact hT)
  | succ d ih =>
    intro j hj h
    exact ih (j + 1) (by omega) (search_step hcl hDm T FULL hF (d + 1) j (by omega) h).2

theorem lb_search {m : ℕ} (f : (Fin m → Bool) → Bool) (T FULL s : ℕ) (ws0 : List ℕ)
    (hnc : NonConst f) (hnp : NonProj f)
    (hF : bitsOf (fun _ => true) 0 (2 ^ m) = FULL)
    (hw : (List.range m).map (fun i => bitsOf (fun r => r.testBit i) 0 (2 ^ m)) = ws0)
    (hT : bitsOf (fun r => f (dec m r)) 0 (2 ^ m) = T)
    (hs : ∀ r, r ≤ s → noExt T FULL r ws0 = true) :
    LB m f (s + 1) := by
  intro C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ := min_clean (s := C.size) hnc hnp ⟨C, hCm, le_rfl, hCev⟩
  have hpos := hcl.1
  have hw0 : wsOf m D 0 = ws0 := by
    rw [← hw]
    simp only [wsOf, Nat.add_zero]
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun g => bitsOf g 0 (2 ^ m))
      (funext fun r => by rw [s3_wv_input D _ i (List.mem_range.1 hi)]; rfl)
  have hTD : ttm m D D.output = T := by
    rw [← hT]
    exact congrArg (fun g => bitsOf g 0 (2 ^ m)) (funext fun r => (hev (dec m r)))
  have h := hs D.size (by omega)
  rw [← hw0] at h
  exact search_iter hcl hDm T FULL hF hTD (D.size - 1) 0 (by omega)
    (by rw [show D.size - 1 + 1 = D.size by omega]; exact h)

def pAux (z : ℕ → Bool) : ℕ → ℕ → Bool → Bool
  | 0, _, c => c
  | r + 1, i, c => if i % 2 = 1 then (z i && pAux z r (i + 1) c) else (z i || pAux z r (i + 1) c)

def qAux (z : ℕ → Bool) (L : ℕ) : ℕ → Bool → Bool
  | 0, u => u
  | j + 1, u => if j % 2 = 0 then (z (L + j + 1) && qAux z L j u) else (z (L + j + 1) || qAux z L j u)

def gadZ (L K : ℕ) (z : ℕ → Bool) : Bool :=
  (z 0 && pAux z L 1 false) || qAux z L K (z 0 || pAux z L 1 true)

theorem elimZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LB n (zf n (fun z => Φ (insZ k c z))) a) (M1 M2 : ℕ)
    (hnc : Φ (bz (n + 1) M1) ≠ Φ (bz (n + 1) M2)) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), Φ (bz (n + 1) (W i)) ≠ (W i).testBit i) (M3 M4 : ℕ)
    (hrnc : Φ (insZ k c (bz n M3)) ≠ Φ (insZ k c (bz n M4))) (M5 : ℕ)
    (hdep : Φ (insZ k false (bz n M5)) ≠ Φ (insZ k true (bz n M5))) :
    LB (n + 1) (zf (n + 1) Φ) (a + 1) := by
  refine elim (zf (n + 1) Φ) k c a (nonConst_zf Φ M1 M2 hnc) (nonProj_zf Φ W hnp) ?_
    (dep_zf Φ k M5 hdep) (by rw [restr_zf]; exact hlb)
  rw [restr_zf]
  exact nonConst_zf _ M3 M4 hrnc

theorem lbZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (a : ℕ) (hlb : LB n (zf n Ψ) a)
    (h : allBelow (2 ^ n) (fun M => Ψ (bz n M) == Φ (bz n M)) = true) : LB n (zf n Φ) a :=
  LB_congr (zf_eq_of_check Ψ Φ h) hlb

theorem ruleRZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (a : ℕ)
    (l0 : LB n (zf n (fun z => Φ (insZ k false z))) a) (l1 : LB n (zf n (fun z => Φ (insZ k true z))) a)
    (M1 M2 : ℕ) (hnc : Φ (bz (n + 1) M1) ≠ Φ (bz (n + 1) M2)) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), Φ (bz (n + 1) (W i)) ≠ (W i).testBit i) (M3 M4 M6 M7 : ℕ)
    (h0 : Φ (insZ k false (bz n M3)) ≠ Φ (insZ k false (bz n M4)))
    (h1 : Φ (insZ k true (bz n M6)) ≠ Φ (insZ k true (bz n M7))) (M5 : ℕ)
    (hdep : Φ (insZ k false (bz n M5)) ≠ Φ (insZ k true (bz n M5))) :
    LB (n + 1) (zf (n + 1) Φ) (a + 2) := by
  refine ruleRm (zf (n + 1) Φ) k a (nonConst_zf Φ M1 M2 hnc) (nonProj_zf Φ W hnp) ?_ ?_
    (dep_zf Φ k M5 hdep) (by rw [restr_zf]; exact l0) (by rw [restr_zf]; exact l1)
  · rw [restr_zf]; exact nonConst_zf _ M3 M4 h0
  · rw [restr_zf]; exact nonConst_zf _ M6 M7 h1

def depChk (Φ : (ℕ → Bool) → Bool) (n w : ℕ) (d : Bool) (k M : ℕ) : Bool :=
  (M.testBit w == d) && (Φ (bz n M) != Φ (bz n (M ^^^ 2 ^ k)))

theorem depFix_of_chk {n : ℕ} (Φ : (ℕ → Bool) → Bool) (w k : Fin n) (d : Bool) (M : ℕ)
    (h : depChk Φ n w d k M = true) : DepFix (zf n Φ) w d k := by
  simp only [depChk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine depFix_zf Φ w k d M (M ^^^ 2 ^ (k : ℕ)) h.1 ?_ h.2
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst hi; simp
  · have : (k : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
    simp [hi, this]

theorem lockZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (t : ℕ) (c : Fin (n + 1) → Bool)
    (hlb : LB (n + 1) (zf (n + 1) Φ) (t + 1))
    (hs : ∀ k : Fin (n + 1), k ≠ 0 → NonConst (restr (zf (n + 1) Φ) k (c k)) ∧
      LB n (restr (zf (n + 1) Φ) k (c k)) t)
    (M1 M2 : ℕ) (hnc : Φ (bz (n + 1) M1) ≠ Φ (bz (n + 1) M2)) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), Φ (bz (n + 1) (W i)) ≠ (W i).testBit i) (W1 W2 : ℕ → ℕ → ℕ)
    (hf : ∀ u v : Fin (n + 1), u < v → (u = 0 ∨ c u = c v) →
      depChk Φ (n + 1) u (!c v) v (W1 u v) = true ∨ (u ≠ 0 ∧ depChk Φ (n + 1) v (!c v) u (W2 u v) = true)) :
    LB (n + 1) (zf (n + 1) Φ) (t + 2) := by
  refine lock (zf (n + 1) Φ) t c (nonConst_zf Φ M1 M2 hnc) (nonProj_zf Φ W hnp) hlb hs ?_
  intro u v huv hc
  rcases hf u v huv hc with h | ⟨h0, h⟩
  · exact Or.inl (depFix_of_chk Φ u v _ _ h)
  · exact Or.inr ⟨h0, depFix_of_chk Φ v u _ _ h⟩

theorem singleZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 2)) (c : Bool) (a : ℕ)
    (hlb : LB (n + 1) (zf (n + 1) (fun z => Φ (insZ k c z))) a) (M1 M2 : ℕ)
    (hnc : Φ (insZ k c (bz (n + 1) M1)) ≠ Φ (insZ k c (bz (n + 1) M2))) :
    NonConst (restr (zf (n + 2) Φ) k c) ∧ LB (n + 1) (restr (zf (n + 2) Φ) k c) a := by
  rw [restr_zf]
  exact ⟨nonConst_zf _ M1 M2 hnc, hlb⟩

def g2 (o : GateOp) (a b : ℕ) : Gate := ⟨o, [a, b]⟩
def g1 (a : ℕ) : Gate := ⟨GateOp.not, [a]⟩

def not16 : Circuit where
  gates := [g1 0, g2 .and 7 13, g2 .or 6 14, g2 .and 5 15, g2 .or 4 16, g2 .and 3 17, g2 .or 2 18,
    g2 .and 1 19, g2 .and 0 20, g2 .or 0 20, g2 .and 8 22, g2 .or 9 23, g2 .and 10 24, g2 .or 11 25,
    g2 .and 12 26, g2 .or 21 27]
  output := 28

theorem not16_list : ∀ l : List Bool, l.length = 13 → not16.eval l = gadZ 7 5 (fun i => l.getD i false)
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12], _ => by
    cases a0 <;> simp [Circuit.eval, Circuit.wires, not16, g1, g2, GateOp.eval, gadZ, pAux, qAux]

theorem lbH0m : LB 3 (zf 3 (fun z => (fun z => (gadZ 3 1) (insZ 3 false z)) (insZ 1 true z))) 4 :=
  lb_search _ 232 255 3 [170, 204, 240] (nonConst_zf _ 0 7 (by decide +kernel))
    (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem lbH0 : LB 4 (zf 4 (fun z => (gadZ 3 1) (insZ 3 false z))) 5 :=
  (elimZ (n := 3) (fun z => (gadZ 3 1) (insZ 3 false z)) 1 true 4 (lbH0m) 0 15 (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0)
      (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel))

theorem lbH1m : LB 3 (zf 3 (fun z => (fun z => (gadZ 3 1) (insZ 3 true z)) (insZ 2 true z))) 4 :=
  lb_search _ 232 255 3 [170, 204, 240] (nonConst_zf _ 0 7 (by decide +kernel))
    (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem lbH1 : LB 4 (zf 4 (fun z => (gadZ 3 1) (insZ 3 true z))) 5 :=
  (elimZ (n := 3) (fun z => (gadZ 3 1) (insZ 3 true z)) 2 true 4 (lbH1m) 0 15 (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0)
      (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel))

theorem lb31 : LB 5 (zf 5 (gadZ 3 1)) 7 :=
  ruleRZ (n := 4) (gadZ 3 1) 3 5 lbH0 lbH1 0 31 (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0)
    (by decide +kernel) 0 15 0 15 (by decide +kernel) (by decide +kernel) 10 (by decide +kernel)

theorem lb41 : LB 6 (zf 6 (gadZ 4 1)) 8 :=
  (elimZ (n := 5) (gadZ 4 1) 4 false 7 ((lbZ (n := 5) (fun z => (gadZ 4 1) (insZ 4 false z)) (gadZ 3 1) 7 lb31 (by decide +kernel))) 0 63 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 31 (by decide +kernel) 11 (by decide +kernel))

theorem lb51 : LB 7 (zf 7 (gadZ 5 1)) 9 :=
  (elimZ (n := 6) (gadZ 5 1) 5 true 8 ((lbZ (n := 6) (fun z => (gadZ 5 1) (insZ 5 true z)) (gadZ 4 1) 8 lb41 (by decide +kernel))) 0 127 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 63 (by decide +kernel) 42 (by decide +kernel))

theorem lb32 : LB 6 (zf 6 (gadZ 3 2)) 8 :=
  (elimZ (n := 5) (gadZ 3 2) 5 false 7 ((lbZ (n := 5) (fun z => (gadZ 3 2) (insZ 5 false z)) (gadZ 3 1) 7 lb31 (by decide +kernel))) 0 63 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 31 (by decide +kernel) 0 (by decide +kernel))

theorem lb33 : LB 7 (zf 7 (gadZ 3 3)) 9 :=
  (elimZ (n := 6) (gadZ 3 3) 6 true 8 ((lbZ (n := 6) (fun z => (gadZ 3 3) (insZ 6 true z)) (gadZ 3 2) 8 lb32 (by decide +kernel))) 0 127 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 63 (by decide +kernel) 17 (by decide +kernel))

theorem lb53a : LB 9 (zf 9 (gadZ 5 3)) 11 :=
  (elimZ (n := 8) (gadZ 5 3) 5 true 10 ((elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 5 true z)) 4 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 5 true z)) (insZ 4 false z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 11 (by decide +kernel))) 0 511 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 255 (by decide +kernel) 170 (by decide +kernel))

theorem lb53_s1 : NonConst (restr (zf 9 (gadZ 5 3)) 1 true) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 1 true) 10 :=
  singleZ (n := 7) (gadZ 5 3) 1 true 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 1 true z)) 1 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 1 true z)) (insZ 1 false z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 1 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s2 : NonConst (restr (zf 9 (gadZ 5 3)) 2 false) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 2 false) 10 :=
  singleZ (n := 7) (gadZ 5 3) 2 false 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 2 false z)) 1 true 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 2 false z)) (insZ 1 true z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 8, 15, 15, 15, 15].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 7 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s3 : NonConst (restr (zf 9 (gadZ 5 3)) 3 true) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 3 true) 10 :=
  singleZ (n := 7) (gadZ 5 3) 3 true 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 3 true z)) 2 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 3 true z)) (insZ 2 false z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 3 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s4 : NonConst (restr (zf 9 (gadZ 5 3)) 4 false) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 4 false) 10 :=
  singleZ (n := 7) (gadZ 5 3) 4 false 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 4 false z)) 3 true 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 4 false z)) (insZ 3 true z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 90 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s5 : NonConst (restr (zf 9 (gadZ 5 3)) 5 true) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 5 true) 10 :=
  singleZ (n := 7) (gadZ 5 3) 5 true 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 5 true z)) 4 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 5 true z)) (insZ 4 false z)) (gadZ 3 3) 9 lb33 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 11 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s6 : NonConst (restr (zf 9 (gadZ 5 3)) 6 true) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 6 true) 10 :=
  singleZ (n := 7) (gadZ 5 3) 6 true 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 6 true z)) 6 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 6 true z)) (insZ 6 false z)) (gadZ 5 1) 9 lb51 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 64 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s7 : NonConst (restr (zf 9 (gadZ 5 3)) 7 false) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 7 false) 10 :=
  singleZ (n := 7) (gadZ 5 3) 7 false 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 7 false z)) 6 true 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 7 false z)) (insZ 6 true z)) (gadZ 5 1) 9 lb51 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 65 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53_s8 : NonConst (restr (zf 9 (gadZ 5 3)) 8 true) ∧
    LB 8 (restr (zf 9 (gadZ 5 3)) 8 true) 10 :=
  singleZ (n := 7) (gadZ 5 3) 8 true 10
    (elimZ (n := 7) (fun z => (gadZ 5 3) (insZ 8 true z)) 7 false 9 ((lbZ (n := 7) (fun z => (fun z => (gadZ 5 3) (insZ 8 true z)) (insZ 7 false z)) (gadZ 5 1) 9 lb51 (by decide +kernel))) 0 255 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 127 (by decide +kernel) 0 (by decide +kernel))
    0 255 (by decide +kernel)

theorem lb53 : LB 9 (zf 9 (gadZ 5 3)) 12 :=
  lockZ (n := 8) (gadZ 5 3) 10 (fun i : Fin 9 => [true, true, false, true, false, true, true, false, true].getD i true) lb53a
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => absurd rfl hk
      | ⟨1, _⟩, _ => lb53_s1 | ⟨2, _⟩, _ => lb53_s2 | ⟨3, _⟩, _ => lb53_s3 | ⟨4, _⟩, _ => lb53_s4 | ⟨5, _⟩, _ => lb53_s5 | ⟨6, _⟩, _ => lb53_s6 | ⟨7, _⟩, _ => lb53_s7 | ⟨8, _⟩, _ => lb53_s8
      | ⟨_ + 9, h⟩, _ => absurd h (by omega))
    0 511 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun u v => [0, 324, 3, 338, 11, 330, 262, 257, 70, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 260, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 272, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0)
    (by decide +kernel)

theorem lb55 : LB 11 (zf 11 (gadZ 5 5)) 14 :=
  (elimZ (n := 10) (gadZ 5 5) 10 true 13 ((elimZ (n := 9) (fun z => (gadZ 5 5) (insZ 10 true z)) 9 false 12 ((lbZ (n := 9) (fun z => (fun z => (gadZ 5 5) (insZ 10 true z)) (insZ 9 false z)) (gadZ 5 3) 12 lb53 (by decide +kernel))) 0 1023 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 511 (by decide +kernel) 0 (by decide +kernel))) 0 2047 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 1023 (by decide +kernel) 321 (by decide +kernel))

theorem lb73 : LB 11 (zf 11 (gadZ 7 3)) 14 :=
  (elimZ (n := 10) (gadZ 7 3) 7 true 13 ((elimZ (n := 9) (fun z => (gadZ 7 3) (insZ 7 true z)) 6 false 12 ((lbZ (n := 9) (fun z => (fun z => (gadZ 7 3) (insZ 7 true z)) (insZ 6 false z)) (gadZ 5 3) 12 lb53 (by decide +kernel))) 0 1023 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 511 (by decide +kernel) 43 (by decide +kernel))) 0 2047 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 1023 (by decide +kernel) 682 (by decide +kernel))

theorem lb75a : LB 13 (zf 13 (gadZ 7 5)) 16 :=
  (elimZ (n := 12) (gadZ 7 5) 12 true 15 ((elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 12 true z)) 11 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 12 true z)) (insZ 11 false z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 0 (by decide +kernel))) 0 8191 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 4095 (by decide +kernel) 1281 (by decide +kernel))

theorem lb75_s1 : NonConst (restr (zf 13 (gadZ 7 5)) 1 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 1 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 1 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 1 true z)) 1 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 1 true z)) (insZ 1 false z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s2 : NonConst (restr (zf 13 (gadZ 7 5)) 2 false) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 2 false) 15 :=
  singleZ (n := 11) (gadZ 7 5) 2 false 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 2 false z)) 1 true 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 2 false z)) (insZ 1 true z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 8, 15, 15, 15, 15, 15, 15, 15, 15].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 7 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s3 : NonConst (restr (zf 13 (gadZ 7 5)) 3 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 3 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 3 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 3 true z)) 2 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 3 true z)) (insZ 2 false z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 3 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s4 : NonConst (restr (zf 13 (gadZ 7 5)) 4 false) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 4 false) 15 :=
  singleZ (n := 11) (gadZ 7 5) 4 false 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 4 false z)) 3 true 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 4 false z)) (insZ 3 true z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 27 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s5 : NonConst (restr (zf 13 (gadZ 7 5)) 5 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 5 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 5 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 5 true z)) 4 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 5 true z)) (insZ 4 false z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 11 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s6 : NonConst (restr (zf 13 (gadZ 7 5)) 6 false) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 6 false) 15 :=
  singleZ (n := 11) (gadZ 7 5) 6 false 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 6 false z)) 5 true 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 6 false z)) (insZ 5 true z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1386 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s7 : NonConst (restr (zf 13 (gadZ 7 5)) 7 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 7 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 7 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 7 true z)) 6 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 7 true z)) (insZ 6 false z)) (gadZ 5 5) 14 lb55 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 43 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s8 : NonConst (restr (zf 13 (gadZ 7 5)) 8 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 8 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 8 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 8 true z)) 8 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 8 true z)) (insZ 8 false z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1280 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s9 : NonConst (restr (zf 13 (gadZ 7 5)) 9 false) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 9 false) 15 :=
  singleZ (n := 11) (gadZ 7 5) 9 false 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 9 false z)) 8 true 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 9 false z)) (insZ 8 true z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1281 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s10 : NonConst (restr (zf 13 (gadZ 7 5)) 10 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 10 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 10 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 10 true z)) 9 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 10 true z)) (insZ 9 false z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1024 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s11 : NonConst (restr (zf 13 (gadZ 7 5)) 11 false) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 11 false) 15 :=
  singleZ (n := 11) (gadZ 7 5) 11 false 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 11 false z)) 10 true 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 11 false z)) (insZ 10 true z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 1281 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75_s12 : NonConst (restr (zf 13 (gadZ 7 5)) 12 true) ∧
    LB 12 (restr (zf 13 (gadZ 7 5)) 12 true) 15 :=
  singleZ (n := 11) (gadZ 7 5) 12 true 15
    (elimZ (n := 11) (fun z => (gadZ 7 5) (insZ 12 true z)) 11 false 14 ((lbZ (n := 11) (fun z => (fun z => (gadZ 7 5) (insZ 12 true z)) (insZ 11 false z)) (gadZ 7 3) 14 lb73 (by decide +kernel))) 0 4095 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0)
      (by decide +kernel) 0 2047 (by decide +kernel) 0 (by decide +kernel))
    0 4095 (by decide +kernel)

theorem lb75 : LB 13 (zf 13 (gadZ 7 5)) 17 :=
  lockZ (n := 12) (gadZ 7 5) 15 (fun i : Fin 13 => [true, true, false, true, false, true, false, true, true, false, true, false, true].getD i true) lb75a
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => absurd rfl hk
      | ⟨1, _⟩, _ => lb75_s1 | ⟨2, _⟩, _ => lb75_s2 | ⟨3, _⟩, _ => lb75_s3 | ⟨4, _⟩, _ => lb75_s4 | ⟨5, _⟩, _ => lb75_s5 | ⟨6, _⟩, _ => lb75_s6 | ⟨7, _⟩, _ => lb75_s7 | ⟨8, _⟩, _ => lb75_s8 | ⟨9, _⟩, _ => lb75_s9 | ⟨10, _⟩, _ => lb75_s10 | ⟨11, _⟩, _ => lb75_s11 | ⟨12, _⟩, _ => lb75_s12
      | ⟨_ + 13, h⟩, _ => absurd h (by omega))
    0 8191 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun u v => [0, 5380, 3, 5394, 11, 5450, 43, 5418, 5126, 5121, 4358, 4097, 1286, 0, 0, 0, 0, 0, 0, 0, 0, 5121, 0, 4353, 0, 1281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5124, 0, 4100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5121, 0, 4353, 0, 1281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5136, 0, 4112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5121, 0, 4353, 0, 1281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 0, 4160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5121, 0, 4353, 0, 1281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 0, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 13 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 13 + v) 0)
    (by decide +kernel)

theorem pAux_mono {z z' : ℕ → Bool} (hz : ∀ i, z i = true → z' i = true) :
    ∀ (r i : ℕ) (c c' : Bool), (c = true → c' = true) → pAux z r i c = true → pAux z' r i c' = true
  | 0, _, _, _, hc, h => hc h
  | r + 1, i, c, c', hc, h => by
    have ih := pAux_mono hz r (i + 1) c c' hc
    simp only [pAux] at h ⊢
    by_cases hi : i % 2 = 1
    · simp only [hi, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨hz i h.1, ih h.2⟩
    · simp only [hi, ↓reduceIte, Bool.or_eq_true] at h ⊢
      exact h.elim (fun h => Or.inl (hz i h)) (fun h => Or.inr (ih h))

theorem qAux_mono {z z' : ℕ → Bool} (hz : ∀ i, z i = true → z' i = true) (L : ℕ) :
    ∀ (j : ℕ) (u u' : Bool), (u = true → u' = true) → qAux z L j u = true → qAux z' L j u' = true
  | 0, _, _, hu, h => hu h
  | j + 1, u, u', hu, h => by
    have ih := qAux_mono hz L j u u' hu
    simp only [qAux] at h ⊢
    by_cases hj : j % 2 = 0
    · simp only [hj, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨hz _ h.1, ih h.2⟩
    · simp only [hj, ↓reduceIte, Bool.or_eq_true] at h ⊢
      exact h.elim (fun h => Or.inl (hz _ h)) (fun h => Or.inr (ih h))

theorem gadZ_mono (L K : ℕ) {z z' : ℕ → Bool} (hz : ∀ i, z i = true → z' i = true)
    (h : gadZ L K z = true) : gadZ L K z' = true := by
  unfold gadZ at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨h0, hp⟩ | hq
  · exact Or.inl ⟨hz 0 h0, pAux_mono hz L 1 false false id hp⟩
  · refine Or.inr (qAux_mono hz L K _ _ ?_ hq)
    intro hu
    simp only [Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun h => Or.inl (hz 0 h)) (fun h => Or.inr (pAux_mono hz L 1 true true id h))

theorem zf_monotone : Monotone (zf 13 (gadZ 7 5)) := by
  intro x y hxy
  have hz : ∀ i, ext x i = true → ext y i = true := by
    intro i hi
    unfold ext at hi ⊢
    by_cases h : i < 13
    · simp only [h, ↓reduceDIte] at hi ⊢
      exact (Bool.le_iff_imp.1 (hxy ⟨i, h⟩)) hi
    · simp [h] at hi
  exact Bool.le_iff_imp.2 (gadZ_mono 7 5 hz)

theorem not16_computes : ∀ x : Fin 13 → Bool, not16.eval (List.ofFn x) = zf 13 (gadZ 7 5) x := by
  intro x
  rw [not16_list (List.ofFn x) (by simp)]
  unfold zf
  congr 1
  funext i
  unfold ext
  by_cases h : i < 13
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, ↓reduceDIte]
    rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, ↓reduceDIte]
    rfl

theorem not16_fanInTwo : FanInTwo not16 := by
  intro g hg
  simp only [not16, g1, g2, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem not16_one_not : (not16.gates.filter (fun g => g.op.eval [true] = false)).length = 1 := by
  decide

theorem main_result : ∃ (k s : ℕ) (f : (Fin k → Bool) → Bool), Monotone f ∧
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧
      ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) ∧
    ¬ (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) := by
  refine ⟨13, 16, zf 13 (gadZ 7 5), zf_monotone, ⟨not16, not16_fanInTwo, by decide, not16_one_not,
    not16_computes⟩, ?_⟩
  rintro ⟨C, hC, hs, hev⟩
  have := lb75 C hC hev
  omega

end PEqualNP.Outside.L_meta_115628

theorem PEqualNP.Outside.L_meta_115628 :
    ∃ (k s : ℕ) (f : (Fin k → Bool) → Bool), Monotone f ∧
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
        (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧
        ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) ∧
      ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
        ∀ x : Fin k → Bool, C.eval (List.ofFn x) = f x) :=
  PEqualNP.Outside.L_meta_115628.main_result
