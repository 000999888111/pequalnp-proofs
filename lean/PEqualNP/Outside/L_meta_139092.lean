import PEqualNP.Defs
import Mathlib.Tactic

namespace PEqualNP.Outside.L_meta_139092

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace P115628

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

theorem pAux_succ (z : ℕ → Bool) (r i : ℕ) (c : Bool) :
    pAux z (r + 1) i c = if i % 2 = 1 then (z i && pAux z r (i + 1) c) else (z i || pAux z r (i + 1) c) :=
  rfl

theorem qAux_succ (z : ℕ → Bool) (L j : ℕ) (u : Bool) :
    qAux z L (j + 1) u = if j % 2 = 0 then (z (L + j + 1) && qAux z L j u) else (z (L + j + 1) || qAux z L j u) :=
  rfl

theorem pAux_congr {z z' : ℕ → Bool} (c : Bool) :
    ∀ (r i : ℕ), (∀ t, i ≤ t → t < i + r → z t = z' t) → pAux z r i c = pAux z' r i c
  | 0, _, _ => rfl
  | r + 1, i, h => by
    rw [pAux_succ, pAux_succ, h i le_rfl (by omega),
      pAux_congr c r (i + 1) (fun t h1 h2 => h t (by omega) (by omega))]

theorem pAux_pt {z : ℕ → Bool} (c : Bool) :
    ∀ (r i : ℕ), (∀ t, i ≤ t → t < i + r → z t = decide (t % 2 = 1)) → pAux z r i c = c
  | 0, _, _ => rfl
  | r + 1, i, h => by
    rw [pAux_succ, h i le_rfl (by omega), pAux_pt c r (i + 1) (fun t h1 h2 => h t (by omega) (by omega))]
    by_cases hi : i % 2 = 1 <;> simp [hi]

theorem pAux_ctl {z : ℕ → Bool} (c : Bool) (r i : ℕ) (h : z i ≠ decide (i % 2 = 1)) :
    pAux z (r + 1) i c = z i := by
  rw [pAux_succ]
  by_cases hi : i % 2 = 1
  · simp only [hi, decide_true, ne_eq] at h ⊢
    simp at h; simp [h]
  · simp only [hi, decide_false, ne_eq] at h ⊢
    simp at h; simp [h]

theorem pAux_skip {z : ℕ → Bool} (c : Bool) :
    ∀ (d r i : ℕ), (∀ t, i ≤ t → t < i + d → z t = decide (t % 2 = 1)) →
      pAux z (d + r) i c = pAux z r (i + d) c
  | 0, r, i, _ => by simp
  | d + 1, r, i, h => by
    rw [show d + 1 + r = (d + r) + 1 by omega, pAux_succ, h i le_rfl (by omega),
      pAux_skip c d r (i + 1) (fun t h1 h2 => h t (by omega) (by omega)), show i + 1 + d = i + (d + 1) by omega]
    by_cases hi : i % 2 = 1 <;> simp [hi]

theorem pAux_split (z : ℕ → Bool) (c : Bool) :
    ∀ (r1 r2 i : ℕ), pAux z (r1 + r2) i c = pAux z r1 i (pAux z r2 (i + r1) c)
  | 0, r2, i => by simp [pAux]
  | r1 + 1, r2, i => by
    rw [show r1 + 1 + r2 = (r1 + r2) + 1 by omega, pAux_succ, pAux_succ, pAux_split z c r1 r2 (i + 1),
      show i + 1 + r1 = i + (r1 + 1) by omega]

theorem pAux_shift {z w : ℕ → Bool} (c : Bool) :
    ∀ (r i : ℕ), (∀ t, i ≤ t → t < i + r → w (t + 2) = z t) → pAux w r (i + 2) c = pAux z r i c
  | 0, _, _ => rfl
  | r + 1, i, h => by
    rw [pAux_succ, pAux_succ, h i le_rfl (by omega), show i + 2 + 1 = (i + 1) + 2 by omega,
      pAux_shift c r (i + 1) (fun t h1 h2 => h t (by omega) (by omega)),
      show (i + 2) % 2 = i % 2 by omega]

theorem qAux_congr {z z' : ℕ → Bool} (L L' : ℕ) (u : Bool) :
    ∀ j : ℕ, (∀ t, t < j → z (L + t + 1) = z' (L' + t + 1)) → qAux z L j u = qAux z' L' j u
  | 0, _ => rfl
  | j + 1, h => by
    rw [qAux_succ, qAux_succ, h j (by omega), qAux_congr L L' u j (fun t ht => h t (by omega))]

theorem qAux_pt {z : ℕ → Bool} (L : ℕ) (u : Bool) :
    ∀ j : ℕ, (∀ t, t < j → z (L + t + 1) = decide (t % 2 = 0)) → qAux z L j u = u
  | 0, _ => rfl
  | j + 1, h => by
    rw [qAux_succ, h j (by omega), qAux_pt L u j (fun t ht => h t (by omega))]
    by_cases hj : j % 2 = 0 <;> simp [hj]

theorem qAux_ctl {z : ℕ → Bool} (L j : ℕ) (u : Bool) (h : z (L + j + 1) ≠ decide (j % 2 = 0)) :
    qAux z L (j + 1) u = z (L + j + 1) := by
  rw [qAux_succ]
  by_cases hj : j % 2 = 0
  · simp only [hj, decide_true, ne_eq] at h ⊢
    simp at h; simp [h]
  · simp only [hj, decide_false, ne_eq] at h ⊢
    simp at h; simp [h]

theorem qAux_skip {z : ℕ → Bool} (L : ℕ) (u : Bool) (a : ℕ) :
    ∀ d : ℕ, (∀ t, a ≤ t → t < a + d → z (L + t + 1) = decide (t % 2 = 0)) → qAux z L (a + d) u = qAux z L a u
  | 0, _ => rfl
  | d + 1, h => by
    rw [show a + (d + 1) = (a + d) + 1 by omega, qAux_succ, h (a + d) (by omega) (by omega),
      qAux_skip L u a d (fun t h1 h2 => h t h1 (by omega))]
    by_cases hj : (a + d) % 2 = 0 <;> simp [hj]

theorem insZ_insZ_apply (i : ℕ) (a b : Bool) (z : ℕ → Bool) (t : ℕ) :
    insZ i a (insZ i b z) t = if t < i then z t else if t = i then a else if t = i + 1 then b else z (t - 2) := by
  simp only [insZ]
  by_cases h1 : t < i
  · simp [h1]
  · by_cases h2 : t = i
    · simp [h2]
    · simp only [h1, h2, ↓reduceIte]
      by_cases h3 : t = i + 1
      · simp [h3]
      · have h4 : ¬ t - 1 < i := by omega
        have h5 : ¬ t - 1 = i := by omega
        simp only [h4, h5, h3, ↓reduceIte]
        congr 1

theorem iz_lo {i t : ℕ} (a b : Bool) (z : ℕ → Bool) (h : t < i) : insZ i a (insZ i b z) t = z t := by
  rw [insZ_insZ_apply]; simp [h]

theorem iz_a (i : ℕ) (a b : Bool) (z : ℕ → Bool) : insZ i a (insZ i b z) i = a := by
  rw [insZ_insZ_apply]; simp

theorem iz_b (i : ℕ) (a b : Bool) (z : ℕ → Bool) : insZ i a (insZ i b z) (i + 1) = b := by
  rw [insZ_insZ_apply]; simp

theorem iz_hi {i t : ℕ} (a b : Bool) (z : ℕ → Bool) (h : i + 2 ≤ t) : insZ i a (insZ i b z) t = z (t - 2) := by
  rw [insZ_insZ_apply, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem qAux_pair (L j0 : ℕ) (z : ℕ → Bool) (u : Bool) :
    ∀ d : ℕ, qAux (insZ (L + j0 + 1) (decide (j0 % 2 = 0)) (insZ (L + j0 + 1) (decide ((j0 + 1) % 2 = 0)) z)) L
      (j0 + 2 + d) u = qAux z L (j0 + d) u
  | 0 => by
    rw [show j0 + 2 + 0 = (j0 + 1) + 1 by omega, qAux_succ, qAux_succ, show L + (j0 + 1) + 1 = L + j0 + 1 + 1 by omega,
      iz_b, iz_a, qAux_congr L L u j0 (fun t ht => iz_lo _ _ _ (by omega)), Nat.add_zero]
    by_cases hj : j0 % 2 = 0
    · simp [hj, show ¬ (j0 + 1) % 2 = 0 by omega]
    · simp [hj, show (j0 + 1) % 2 = 0 by omega]
  | d + 1 => by
    rw [show j0 + 2 + (d + 1) = (j0 + 2 + d) + 1 by omega, qAux_succ, qAux_pair L j0 z u d,
      show j0 + (d + 1) = (j0 + d) + 1 by omega, qAux_succ, iz_hi _ _ _ (by omega),
      show (j0 + 2 + d) % 2 = (j0 + d) % 2 by omega, show L + (j0 + 2 + d) + 1 - 2 = L + (j0 + d) + 1 by omega]

theorem gadZ_pairQ (L K j0 : ℕ) (hK : j0 + 2 ≤ K) (z : ℕ → Bool) :
    gadZ L K (insZ (L + j0 + 1) (decide (j0 % 2 = 0)) (insZ (L + j0 + 1) (decide ((j0 + 1) % 2 = 0)) z)) =
      gadZ L (K - 2) z := by
  obtain ⟨d, rfl⟩ : ∃ d, K = j0 + 2 + d := ⟨K - j0 - 2, by omega⟩
  unfold gadZ
  rw [qAux_pair, show j0 + 2 + d - 2 = j0 + d by omega, iz_lo _ _ _ (by omega),
    pAux_congr (z' := z) false L 1 (fun t h1 h2 => iz_lo _ _ _ (by omega)),
    pAux_congr (z' := z) true L 1 (fun t h1 h2 => iz_lo _ _ _ (by omega))]

theorem gadZ_pairP (L K i : ℕ) (hi : 1 ≤ i) (hiL : i + 1 ≤ L + 2) (z : ℕ → Bool) :
    gadZ (L + 2) K (insZ i (decide (i % 2 = 1)) (insZ i (decide ((i + 1) % 2 = 1)) z)) = gadZ L K z := by
  set w := insZ i (decide (i % 2 = 1)) (insZ i (decide ((i + 1) % 2 = 1)) z) with hw
  have hpa : ∀ c, pAux w (L + 2) 1 c = pAux z L 1 c := by
    intro c
    obtain ⟨e, he⟩ : ∃ e, L = (i - 1) + e := ⟨L + 1 - i, by omega⟩
    rw [show L + 2 = (i - 1) + (2 + e) by omega, pAux_split, show 1 + (i - 1) = i by omega,
      show 2 + e = e + 1 + 1 by omega, pAux_succ, pAux_succ, hw, iz_a, iz_b, ← hw]
    have hshift : pAux w e (i + 1 + 1) c = pAux z e i c := by
      rw [show i + 1 + 1 = i + 2 by omega]
      exact pAux_shift c e i (fun t h1 h2 => by rw [hw, iz_hi _ _ _ (by omega)]; congr 1)
    rw [hshift]
    have hsame : pAux w (i - 1) 1 (pAux z e i c) = pAux z (i - 1) 1 (pAux z e i c) :=
      pAux_congr _ (i - 1) 1 (fun t h1 h2 => by rw [hw, iz_lo _ _ _ (by omega)])
    have hmid : (if i % 2 = 1 then (decide (i % 2 = 1) &&
        (if (i + 1) % 2 = 1 then (decide ((i + 1) % 2 = 1) && pAux z e i c)
          else (decide ((i + 1) % 2 = 1) || pAux z e i c)))
      else (decide (i % 2 = 1) || (if (i + 1) % 2 = 1 then (decide ((i + 1) % 2 = 1) && pAux z e i c)
          else (decide ((i + 1) % 2 = 1) || pAux z e i c)))) = pAux z e i c := by
      by_cases h : i % 2 = 1
      · simp [h, show ¬ (i + 1) % 2 = 1 by omega]
      · simp [h, show (i + 1) % 2 = 1 by omega]
    have hsp := pAux_split z c (i - 1) e 1
    rw [show 1 + (i - 1) = i by omega] at hsp
    rw [hmid, hsame, ← hsp, he]
  unfold gadZ
  rw [hpa, hpa]
  have h0 : w 0 = z 0 := by rw [hw, iz_lo _ _ _ (by omega)]
  rw [h0, qAux_congr (z' := z) (L + 2) L _ K (fun t ht => by
    rw [hw, iz_hi _ _ _ (by omega)]; congr 1; omega)]

def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (i : Fin m) : Prop :=
  ∃ x, f x ≠ f (Function.update x i (!x i))

theorem dep_nonConst {m : ℕ} {f : (Fin m → Bool) → Bool} {i : Fin m} (h : Dep f i) : NonConst f := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩

theorem dep_nonProj {m : ℕ} {f : (Fin m → Bool) → Bool} {i j : Fin m} (hi : Dep f i) (hj : Dep f j)
    (hij : i ≠ j) : NonProj f := by
  intro l
  by_contra hc
  push Not at hc
  have key : ∀ a : Fin m, a ≠ l → ¬ Dep f a := by
    rintro a hal ⟨x, hx⟩
    apply hx
    rw [hc x, hc (Function.update x a (!x a)), Function.update_of_ne (Ne.symm hal)]
  by_cases hil : i = l
  · exact key j (fun h => hij (hil.trans h.symm)) hj
  · exact key i hil hi

theorem dep_restr_ne {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {k : Fin (n + 1)} (h : Dep f k) :
    restr f k false ≠ restr f k true := by
  obtain ⟨x, hx⟩ := h
  intro he
  have e := congrFun he (Fin.removeNth k x)
  simp only [restr, Fin.insertNth_removeNth] at e
  have e2 : ∀ b, f (Function.update x k b) = f (Function.update x k false) := by
    intro b
    cases b
    · rfl
    · exact e.symm
  apply hx
  rw [e2, ← e2 (x k), Function.update_eq_self]

theorem elimD {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    {i1 i2 : Fin (n + 1)} (h1 : Dep f i1) (h2 : Dep f i2) (h12 : i1 ≠ i2) (hk : Dep f k) {j : Fin n}
    (hj : Dep (restr f k c) j) (hlb : LB n (restr f k c) a) : LB (n + 1) f (a + 1) :=
  elim f k c a (dep_nonConst h1) (dep_nonProj h1 h2 h12) (dep_nonConst hj) (dep_restr_ne hk) hlb

def Reads (N : ℕ) (Φ : (ℕ → Bool) → Bool) : Prop :=
  ∀ z z' : ℕ → Bool, (∀ i, i < N → z i = z' i) → Φ z = Φ z'

theorem zf_eval {N : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads N Φ) (z : ℕ → Bool) :
    zf N Φ (fun j : Fin N => z j) = Φ z := by
  unfold zf
  apply hR
  intro i hi
  simp [ext, hi]

theorem upd_fin {N : ℕ} (z : ℕ → Bool) (i : ℕ) (hi : i < N) (b c : Bool) :
    Function.update (fun j : Fin N => Function.update z i c j) ⟨i, hi⟩ b = fun j : Fin N => Function.update z i b j := by
  funext j
  by_cases hj : (j : ℕ) = i
  · have : j = ⟨i, hi⟩ := Fin.ext hj
    subst this
    simp
  · rw [Function.update_of_ne (fun h => hj (by rw [h]))]
    simp [hj]

theorem depZ {N : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads N Φ) (i : ℕ) (hi : i < N) (z : ℕ → Bool)
    (h : Φ (Function.update z i false) ≠ Φ (Function.update z i true)) : Dep (zf N Φ) ⟨i, hi⟩ := by
  refine ⟨fun j : Fin N => Function.update z i false j, ?_⟩
  rw [upd_fin, zf_eval hR, zf_eval hR]
  simpa using h

theorem depFixZ {N : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads N Φ) (w k : ℕ) (hw : w < N) (hk : k < N)
    (hwk : w ≠ k) (d : Bool) (z : ℕ → Bool) (hzw : z w = d)
    (h : Φ (Function.update z k false) ≠ Φ (Function.update z k true)) :
    DepFix (zf N Φ) ⟨w, hw⟩ d ⟨k, hk⟩ := by
  refine ⟨fun j : Fin N => Function.update z k false j, ?_, ?_⟩
  · simp only
    rw [Function.update_of_ne hwk, hzw]
  · rw [upd_fin, zf_eval hR, zf_eval hR]
    simpa using h

def delZ (k : ℕ) (z : ℕ → Bool) : ℕ → Bool := fun t => if t < k then z t else z (t + 1)

theorem insZ_update_delZ (k j j' : ℕ) (hjj : (j < k ∧ j' = j) ∨ (k < j ∧ j = j' + 1)) (z : ℕ → Bool)
    (b : Bool) : insZ k (z k) (Function.update (delZ k z) j' b) = Function.update z j b := by
  funext t
  simp only [insZ, delZ, Function.update_apply]
  rcases hjj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem reads_insZ {n : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads (n + 1) Φ) (k : ℕ) (hk : k < n + 1)
    (c : Bool) : Reads n (fun z => Φ (insZ k c z)) := by
  intro z z' h
  apply hR
  intro i hi
  simp only [insZ]
  split_ifs with h1 h2
  · exact h i (by omega)
  · rfl
  · exact h (i - 1) (by omega)

theorem depZ_restr {n : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads (n + 1) Φ) (k : ℕ) (hk : k < n + 1) (c : Bool)
    (j j' : ℕ) (hj' : j' < n) (hjj : (j < k ∧ j' = j) ∨ (k < j ∧ j = j' + 1)) (z : ℕ → Bool) (hzk : z k = c)
    (h : Φ (Function.update z j false) ≠ Φ (Function.update z j true)) :
    Dep (restr (zf (n + 1) Φ) ⟨k, hk⟩ c) ⟨j', hj'⟩ := by
  rw [restr_zf]
  refine depZ (reads_insZ hR k hk c) j' hj' (delZ k z) ?_
  show Φ (insZ k c _) ≠ Φ (insZ k c _)
  rw [← hzk, insZ_update_delZ k j j' hjj, insZ_update_delZ k j j' hjj]
  exact h

theorem reads_mono {N N' : ℕ} {Φ : (ℕ → Bool) → Bool} (hR : Reads N Φ) (h : N ≤ N') : Reads N' Φ :=
  fun z z' hz => hR z z' (fun i hi => hz i (by omega))

theorem reads_gadZ (L K : ℕ) : Reads (L + K + 1) (gadZ L K) := by
  intro z z' h
  unfold gadZ
  rw [h 0 (by omega), pAux_congr false L 1 (fun t h1 h2 => h t (by omega)),
    pAux_congr true L 1 (fun t h1 h2 => h t (by omega)),
    qAux_congr (z' := z') L L _ K (fun t ht => h _ (by omega))]

theorem wv_mono {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) (x x' : Fin m → Bool)
    (hx : ∀ j, x j = true → x' j = true) : ∀ w, wv D x w = true → wv D x' w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwm : w < m
    · rw [s3_wv_input D x w hwm] at hw
      rw [s3_wv_input D x' w hwm]
      exact hx _ hw
    · obtain ⟨q, rfl⟩ : ∃ q, w = m + q := ⟨w - m, by omega⟩
      by_cases hq : q < D.gates.length
      · obtain ⟨g, hgq⟩ : ∃ g, D.gates[q]? = some g := ⟨D.gates[q], List.getElem?_eq_getElem hq⟩
        have hin := s3_inputs_lt hcl hgq
        rw [s3_wv_gate D x q g hgq hin] at hw
        rw [s3_wv_gate D x' q g hgq hin]
        obtain ⟨a, b, hab, -, -⟩ : ∃ a b, g.inputs = [a, b] ∧ a < b ∧ b < m + q := by
          rcases hcl.2.2.1 q g hgq with ⟨hn, -⟩ | ⟨-, a, b, h1, h2, h3⟩
          · rcases op_of_mono hDm hgq with h | h <;> rw [h] at hn <;> cases hn
          · exact ⟨a, b, h1, h2, h3⟩
        have ha : a < m + q := hin a (by rw [hab]; simp)
        have hb : b < m + q := hin b (by rw [hab]; simp)
        rw [hab] at hw ⊢
        rcases op_of_mono hDm hgq with hop | hop <;> rw [hop] at hw ⊢
        · simp only [GateOp.eval, List.map_cons, List.map_nil] at hw ⊢
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw ⊢
          exact ⟨ih a ha hw.1, ih b hb hw.2⟩
        · simp only [GateOp.eval, List.map_cons, List.map_nil] at hw ⊢
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hw ⊢
          rcases hw with h | h
          · exact Or.inl (ih a ha h)
          · exact Or.inr (ih b hb h)
      · rw [s2_wv_ge D x _ (by unfold Circuit.size; omega)] at hw
        cases hw

theorem indep_below {m : ℕ} {D : Circuit} (hcl : Clean m D) (S : Fin m → Prop) (q : ℕ)
    (hno : ∀ (p : ℕ) (g : Gate), p < q → D.gates[p]? = some g → ∀ i ∈ g.inputs, ∀ hi : i < m, ¬ S ⟨i, hi⟩)
    (x x' : Fin m → Bool) (hx : ∀ j, ¬ S j → x j = x' j) :
    ∀ w, w < m + q → (∀ hw : w < m, ¬ S ⟨w, hw⟩) → wv D x w = wv D x' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwq hwS
    by_cases hwm : w < m
    · rw [s3_wv_input D x w hwm, s3_wv_input D x' w hwm]
      exact hx _ (hwS hwm)
    · obtain ⟨p, rfl⟩ : ∃ p, w = m + p := ⟨w - m, by omega⟩
      have hpq : p < q := by omega
      by_cases hp : p < D.gates.length
      · obtain ⟨g, hgp⟩ : ∃ g, D.gates[p]? = some g := ⟨D.gates[p], List.getElem?_eq_getElem hp⟩
        have hin := s3_inputs_lt hcl hgp
        rw [s3_wv_gate D x p g hgp hin, s3_wv_gate D x' p g hgp hin]
        congr 1
        apply List.map_congr_left
        intro j hj
        exact ih j (hin j hj) (by have := hin j hj; omega) (hno p g hpq hgp j hj)
      · rw [s2_wv_ge D x _ (by unfold Circuit.size; omega), s2_wv_ge D x' _ (by unfold Circuit.size; omega)]

theorem below_val {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) (S : Fin m → Prop) (q : ℕ)
    (hno : ∀ (p : ℕ) (g : Gate), p < q → D.gates[p]? = some g → ∀ i ∈ g.inputs, ∀ hi : i < m, ¬ S ⟨i, hi⟩)
    (p : ℕ) (hp : p < q) (hpD : p < D.size) (d : Bool) (x : Fin m → Bool) (hxd : ∀ j, ¬ S j → x j = d) :
    wv D x (m + p) = d := by
  have hdep : ∀ y y' : Fin m → Bool, (∀ j, ¬ S j → y j = y' j) → wv D y (m + p) = wv D y' (m + p) :=
    fun y y' h => indep_below hcl S q hno y y' h (m + p) (by omega) (fun hw => absurd hw (by omega))

  have hx0 : wv D x (m + p) = wv D (fun _ : Fin m => d) (m + p) := hdep _ _ (fun j hj => hxd j hj)
  rw [hx0]
  by_contra hne
  apply hcl.2.2.2.2.1 p hpD (!d)
  intro y
  have hv : wv D (fun _ : Fin m => d) (m + p) = !d := by cases d <;> simp_all
  cases d
  ·
    exact wv_mono hcl hDm (fun _ : Fin m => false) y (fun j h => by cases h) _ hv
  ·
    by_contra hy
    have hy' : wv D y (m + p) = true := by simpa using hy
    have := wv_mono hcl hDm y (fun _ : Fin m => true) (fun _ _ => rfl) _ hy'
    simp_all

theorem gateq_indep {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) {q : ℕ} {g : Gate} (hg : D.gates[q]? = some g)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) {a b : ℕ} (hin : g.inputs = [a, b])
    (i j : ℕ) (hij : (i = a ∧ j = b) ∨ (i = b ∧ j = a)) (hi : i < n + 1)
    (huniq : ∀ (q' : ℕ) (g' : Gate), D.gates[q']? = some g' → i ∈ g'.inputs → q' = q) (x x' : Fin (n + 1) → Bool)
    (hx : ∀ l : Fin (n + 1), (l : ℕ) ≠ i → x l = x' l) (hjx : wv D x' j = wv D x j)
    (hjv : (g.op = GateOp.and → wv D x j = false) ∧ (g.op = GateOp.or → wv D x j = true)) :
    f x = f x' := by
  rw [← hev x, ← hev x', eval_wv, eval_wv]
  have hin0 := s3_inputs_lt hcl hg
  apply indep_wire hcl i x x' hx
  · intro q' g' hg' hig
    have := huniq q' g' hg' hig
    subst this
    rw [hg] at hg'
    cases hg'
    rw [s3_wv_gate D x q' g hg hin0, s3_wv_gate D x' q' g hg hin0, hin]
    rcases hop with hop | hop
    · rw [hop]
      have hv := hjv.1 hop
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [GateOp.eval, hjx, hv]
      · simp [GateOp.eval, hjx, hv]
    · rw [hop]
      have hv := hjv.2 hop
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [GateOp.eval, hjx, hv]
      · simp [GateOp.eval, hjx, hv]
  · have h1 := hcl.1
    have h2 := hcl.2.1
    omega

theorem slock {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (t : ℕ) (S : Fin (n + 1) → Prop)
    (c : Fin (n + 1) → Bool) (hnc : NonConst f) (hnp : NonProj f) (hlb : LB (n + 1) f (t + 1))
    (hs : ∀ k, S k → NonConst (restr f k (c k)) ∧ LB n (restr f k (c k)) t)
    (hT : ∀ k, S k → ∃ x : Fin (n + 1) → Bool, (∀ j, ¬ S j → x j = !c k) ∧
      f x ≠ f (Function.update x k (!x k)))
    (hne : ∃ k, S k)
    (hfact : ∀ u v : Fin (n + 1), S u → S v → u < v → c u = c v →
      DepFix f u (!c v) v ∨ DepFix f v (!c v) u) :
    LB (n + 1) f (t + 2) := by
  classical
  intro C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ := min_clean hnc hnp ⟨C, hCm, le_rfl, hCev⟩
  have hDl := hlb D hDm hev

  have hA : ∀ k, S k → ∀ (q : ℕ) (g : Gate), D.gates[q]? = some g → (k : ℕ) ∈ g.inputs →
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

  have hB : ∀ k, S k → ∀ (q1 : ℕ) (g1 : Gate) (q2 : ℕ) (g2 : Gate), D.gates[q1]? = some g1 →
      (k : ℕ) ∈ g1.inputs → D.gates[q2]? = some g2 → (k : ℕ) ∈ g2.inputs → q1 = q2 := by
    intro k hk q1 g1 q2 g2 hg1 hk1 hg2 hk2
    by_contra hne'
    obtain ⟨hnck, hlbk⟩ := hs k hk
    obtain ⟨C', hm, he, hsz⟩ := two_readers hcl hev hDm k (c k) hnck hne' hg1 hk1 hg2 hk2
    have := hlbk C' hm he
    omega

  let P : ℕ → Prop := fun q => ∃ g, D.gates[q]? = some g ∧ ∃ i ∈ g.inputs, ∃ hi : i < n + 1, S ⟨i, hi⟩
  have hP : ∃ q, P q := by
    obtain ⟨k0, hk0⟩ := hne
    obtain ⟨x0, -, hx0⟩ := hT k0 hk0
    obtain ⟨p, g, hg, hk⟩ := s3_reader n f D hcl hev k0 (dep_restr_ne ⟨x0, hx0⟩)
    exact ⟨p, g, hg, k0, hk, k0.2, hk0⟩
  let q := Nat.find hP
  obtain ⟨g, hg, i, hig, hi, hSi⟩ := Nat.find_spec hP
  have hno : ∀ (p : ℕ) (g' : Gate), p < q → D.gates[p]? = some g' → ∀ i ∈ g'.inputs, ∀ hi : i < n + 1,
      ¬ S ⟨i, hi⟩ := fun p g' hp hg' i hi' hi'' hS => Nat.find_min hP hp ⟨g', hg', i, hi', hi'', hS⟩
  have hop := op_of_mono hDm hg
  obtain ⟨a, b, hin, hab, hb⟩ : ∃ a b, g.inputs = [a, b] ∧ a < b ∧ b < n + 1 + q := by
    rcases hcl.2.2.1 q g hg with ⟨hn, -⟩ | ⟨-, a, b, h1, h2, h3⟩
    · rcases hop with h | h <;> rw [h] at hn <;> cases hn
    · exact ⟨a, b, h1, h2, h3⟩
  set k : Fin (n + 1) := ⟨i, hi⟩ with hkdef
  have hck := hA k hSi q g hg hig
  have huniq : ∀ (q' : ℕ) (g' : Gate), D.gates[q']? = some g' → i ∈ g'.inputs → q' = q :=
    fun q' g' hg' hig' => hB k hSi q' g' q g hg' hig' hg hig

  obtain ⟨j, hij⟩ : ∃ j, (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
    have : i = a ∨ i = b := by rw [hin] at hig; simpa using hig
    rcases this with h | h
    · exact ⟨b, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨a, Or.inr ⟨h, rfl⟩⟩
  have hjq : j < n + 1 + q := by rcases hij with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hji : j ≠ i := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hctl : ∀ e : Bool, e = !c k → (g.op = GateOp.and → e = false) ∧ (g.op = GateOp.or → e = true) := by
    intro e he
    subst he
    exact ⟨fun h => by rw [hck.1 h]; rfl, fun h => by rw [hck.2 h]; rfl⟩
  by_cases hjn : j < n + 1
  · by_cases hSj : S ⟨j, hjn⟩
    ·
      set l : Fin (n + 1) := ⟨j, hjn⟩ with hldef
      have hjg : j ∈ g.inputs := by rw [hin]; rcases hij with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      have hcl' := hA l hSj q g hg hjg
      have hcc : c k = c l := by
        rcases hop with h | h
        · rw [hck.1 h, hcl'.1 h]
        · rw [hck.2 h, hcl'.2 h]
      have huniqj : ∀ (q' : ℕ) (g' : Gate), D.gates[q']? = some g' → j ∈ g'.inputs → q' = q :=
        fun q' g' hg' hjg' => hB l hSj q' g' q g hg' hjg' hg hjg

      have key : ∀ (u v : Fin (n + 1)) (d : Bool), d = !c k →
          (((v : ℕ) = a ∧ (u : ℕ) = b) ∨ ((v : ℕ) = b ∧ (u : ℕ) = a)) →
          (∀ (q' : ℕ) (g' : Gate), D.gates[q']? = some g' → (v : ℕ) ∈ g'.inputs → q' = q) →
          ¬ DepFix f u d v := by
        intro u v d hd hvu huq ⟨x, hxu, hne'⟩
        have huv : u ≠ v := by
          intro h; subst h; rcases hvu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        apply hne'
        refine gateq_indep hcl hev hg hop hin (v : ℕ) (u : ℕ) hvu v.2 huq x _ ?_ ?_ ?_
        · intro l' hl'
          rw [Function.update_of_ne (fun h => hl' (by rw [h]))]
        · rw [s3_wv_input D _ (u : ℕ) u.2, s3_wv_input D _ (u : ℕ) u.2]
          simp only [Fin.eta]
          exact Function.update_of_ne huv _ _
        · rw [s3_wv_input D _ (u : ℕ) u.2]
          simp only [Fin.eta]
          rw [hxu]; exact hctl d hd
      have hij' : ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by
        rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      have hkl : k ≠ l := fun h => hji (by have := congrArg Fin.val h; simpa [hkdef, hldef] using this.symm)
      rcases lt_or_gt_of_ne hkl with hlt' | hlt'
      · rcases hfact k l hSi hSj hlt' hcc with h | h
        · exact key k l _ (by rw [hcc]) hij' huniqj h
        · exact key l k _ (by rw [hcc]) hij huniq h
      · rcases hfact l k hSj hSi hlt' hcc.symm with h | h
        · exact key l k _ rfl hij huniq h
        · exact key k l _ rfl hij' huniqj h
    ·
      obtain ⟨x, hxT, hne'⟩ := hT k hSi
      apply hne'
      refine gateq_indep hcl hev hg hop hin i j hij hi huniq x _ ?_ ?_ ?_
      · intro l' hl'
        rw [Function.update_of_ne]
        intro h; apply hl'; rw [h]
      · rw [s3_wv_input D _ j hjn, s3_wv_input D _ j hjn, Function.update_of_ne]
        intro h; apply hji; have := congrArg Fin.val h; simpa [hkdef] using this
      · rw [s3_wv_input D _ j hjn, hxT _ hSj]; exact hctl _ rfl
  ·
    obtain ⟨p, rfl⟩ : ∃ p, j = n + 1 + p := ⟨j - (n + 1), by omega⟩
    have hpq : p < q := by omega
    have hpD : p < D.size := by
      have := Nat.find_spec hP
      obtain ⟨g', hg', -⟩ := this
      have : q < D.gates.length := by
        by_contra h; push Not at h; rw [List.getElem?_eq_none h] at hg'; cases hg'
      unfold Circuit.size; omega
    obtain ⟨x, hxT, hne'⟩ := hT k hSi
    have hvx := below_val hcl hDm S q hno p hpq hpD (!c k) x hxT
    have hvx' := below_val hcl hDm S q hno p hpq hpD (!c k) (Function.update x k (!x k))
      (fun j hj => by rw [Function.update_of_ne (fun h => hj (by rw [h]; exact hSi))]; exact hxT j hj)
    apply hne'
    refine gateq_indep hcl hev hg hop hin i (n + 1 + p) hij hi huniq x _ ?_ ?_ ?_
    · intro l' hl'
      rw [Function.update_of_ne]
      intro h; apply hl'; rw [h]
    · rw [hvx, hvx']
    · rw [hvx]; exact hctl _ rfl

def idxZ : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, z => idxZ n z + (if z n then 2 ^ n else 0)

def ttZ (n T : ℕ) (z : ℕ → Bool) : Bool := T.testBit (idxZ n z)

theorem lbW {m : ℕ} {f : (Fin m → Bool) → Bool} {a b : ℕ} (h : LB m f a) (hb : b ≤ a) : LB m f b :=
  fun C hC hev => le_trans hb (h C hC hev)

theorem lb0 {m : ℕ} (f : (Fin m → Bool) → Bool) : LB m f 0 := fun _ _ _ => Nat.zero_le _

theorem restrZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LB n (zf n (fun z => Φ (insZ k c z))) a) (M1 M2 : ℕ)
    (hnc : Φ (bz (n + 1) M1) ≠ Φ (bz (n + 1) M2)) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), Φ (bz (n + 1) (W i)) ≠ (W i).testBit i) (M3 M4 : ℕ)
    (hrnc : Φ (insZ k c (bz n M3)) ≠ Φ (insZ k c (bz n M4))) :
    LB (n + 1) (zf (n + 1) Φ) a := by
  intro C hCm hCev
  obtain ⟨D, hcl, hev, hDm, hDs⟩ :=
    min_clean (nonConst_zf Φ M1 M2 hnc) (nonProj_zf Φ W hnp) ⟨C, hCm, le_rfl, hCev⟩
  have hr : NonConst (restr (zf (n + 1) Φ) k c) := by rw [restr_zf]; exact nonConst_zf _ M3 M4 hrnc
  obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n _ D hcl hev k c hr ∅ (by simp)
  have := (show LB n (restr (zf (n + 1) Φ) k c) a by rw [restr_zf]; exact hlb) C' (hm' hDm) hev'
  simp only [Finset.card_empty, Nat.add_zero] at hsz'
  omega

theorem upd_dec (n M : ℕ) (k : Fin n) :
    Function.update (dec n M) k (!dec n M k) = dec n (M ^^^ 2 ^ (k : ℕ)) := by
  funext i
  rw [show dec n (M ^^^ 2 ^ (k : ℕ)) i = (M ^^^ 2 ^ (k : ℕ)).testBit i from rfl, Nat.testBit_xor,
    Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst hi; simp [dec]
  · have : (k : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
    rw [Function.update_of_ne hi]; simp [this, dec]

def tChk {N : ℕ} (Φ : (ℕ → Bool) → Bool) (S c : Fin N → Bool) (k : Fin N) (M : ℕ) : Bool :=
  (List.finRange N).all (fun j => S j || (M.testBit j == !c k)) &&
    (Φ (bz N M) != Φ (bz N (M ^^^ 2 ^ (k : ℕ))))

theorem slockZ {n : ℕ} (Φ : (ℕ → Bool) → Bool) (t : ℕ) (S c : Fin (n + 1) → Bool)
    (hlb : LB (n + 1) (zf (n + 1) Φ) (t + 1))
    (hs : ∀ k : Fin (n + 1), S k = true → NonConst (restr (zf (n + 1) Φ) k (c k)) ∧
      LB n (restr (zf (n + 1) Φ) k (c k)) t)
    (M1 M2 : ℕ) (hnc : Φ (bz (n + 1) M1) ≠ Φ (bz (n + 1) M2)) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), Φ (bz (n + 1) (W i)) ≠ (W i).testBit i)
    (WT : ℕ → ℕ) (hT : ∀ k : Fin (n + 1), S k = true → tChk Φ S c k (WT k) = true)
    (k0 : Fin (n + 1)) (hk0 : S k0 = true) (W1 W2 : ℕ → ℕ → ℕ)
    (hf : ∀ u v : Fin (n + 1), S u = true → S v = true → u < v → c u = c v →
      depChk Φ (n + 1) u (!c v) v (W1 u v) = true ∨ depChk Φ (n + 1) v (!c v) u (W2 u v) = true) :
    LB (n + 1) (zf (n + 1) Φ) (t + 2) := by
  refine slock (zf (n + 1) Φ) t (fun k => S k = true) c (nonConst_zf Φ M1 M2 hnc) (nonProj_zf Φ W hnp) hlb hs
    ?_ ⟨k0, hk0⟩ ?_
  · intro k hk
    have h := hT k hk
    simp only [tChk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at h
    refine ⟨dec (n + 1) (WT k), ?_, ?_⟩
    · intro j hj
      rcases h.1 j with h1 | h1
      · exact absurd h1 hj
      · exact h1
    · rw [upd_dec]
      simpa only [zf, ext_dec] using h.2
  · intro u v hu hv huv hc
    rcases hf u v hu hv huv hc with h | h
    · exact Or.inl (depFix_of_chk Φ u v _ _ h)
    · exact Or.inr (depFix_of_chk Φ v u _ _ h)

def g53 (z : ℕ → Bool) : Bool := gadZ 5 3 (fun i => if i < 7 then z i else if i = 7 then z 2 else z (i - 1))

def T0 : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365277945956976543709998340361590134383718314428070011855946226376318839397712745672334684344586617496807908705803704071284048740118609114467977783598029006686915839517558113555217107706808538644367612954628574079047559526878096229683369003713913855401550274191588106671547108426299072542979754440323318897455975817605891771193041248438012353214316506039716900048356441994353702362226949202114562452049899655833300164103111522777159809578715877408552224156210184383340216649556864409277014059498605300305973234213915413018814367224738891730780864672911075628473153723064929098645577448662634085918896769335275608652093666646918032719274122834004615369654099620126860039290709709687847335162679424922978893354095738840142631177232138591426037546542244121974977105597026070219653260398576603272588056094131458390545327578775380833376356943306029645605389208396456003375609121492458533249884998057126531631415078621077136286668029325999338240133767110689124336295804178303902439447533532443035531027814767497985484507889690538971432694366500529620827808984190043454404182844726363324544

def T1 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111178662792418738480689711549811506485985885088100420994167819612278607030770668135422375947867411363434308739218329460633775764005743334649587408209003711394114020636677857947551487498118094728150606248301898150916894900122307129522259718628517406365117488346242765047516102605645824399851386367604230957218345376901507336267923179215922686649839581038466203204604771011246283153029759719780655145560458959649064164758038524247962375548106215579232801124821128

def T2 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500859536742693679990147529639653559540866527145087716091844910931525672823006714339460869706463981414492276326638155745754660184738890711521634828642503836529194643452657359478770802730009284328314325125208779409716960915571530039424

def T3 : ℕ := 13407807929942597099574024998205846127476736615234999112048841464079298701965769962014322133547705149185538259410236209126349572728431368197095089848221824

def T4 : ℕ := 115792089237316195423546368899573458917027067644431431536989189458485857265800

def T5 : ℕ := 340282366915651228761732810294287171712

def T6 : ℕ := 18446725289678504064

def T7 : ℕ := 4008345728

def T8 : ℕ := 60032

def T9 : ℕ := 232

set_option maxRecDepth 100000 in
theorem nd0_4 (hG : LB 8 (zf 8 g53) 12) : LB 3 (zf 3 (ttZ 3 T9)) 4 :=
  lb_search (zf 3 (ttZ 3 T9)) 232 255 3 [170, 204, 240] (nonConst_zf _ 0 3 (by decide +kernel))
    (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T8)) 5 :=
  elimZ (n := 3) (ttZ 4 T8) 1 true 4 (lbZ (n := 3) (fun z => (ttZ 4 T8) (insZ 1 true z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T10 : ℕ := 61056

set_option maxRecDepth 100000 in
theorem nd2_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T10)) 5 :=
  elimZ (n := 3) (ttZ 4 T10) 2 true 4 (lbZ (n := 3) (fun z => (ttZ 4 T10) (insZ 2 true z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_7 (hG : LB 8 (zf 8 g53) 12) : LB 5 (zf 5 (ttZ 5 T7)) 7 :=
  ruleRZ (n := 4) (ttZ 5 T7) 3 5 (lbZ (n := 4) (fun z => (ttZ 5 T7) (insZ 3 false z)) (ttZ 4 T8) 5 (nd0_5 hG) (by decide +kernel))
    (lbZ (n := 4) (fun z => (ttZ 5 T7) (insZ 3 true z)) (ttZ 4 T10) 5 (nd2_5 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel) 0 7 0 7 (by decide +kernel) (by decide +kernel) 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T6)) 8 :=
  elimZ (n := 5) (ttZ 6 T6) 4 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T6) (insZ 4 false z)) (ttZ 5 T7) 7 (nd0_7 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 16 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T5)) 9 :=
  elimZ (n := 6) (ttZ 7 T5) 4 true 8 (lbZ (n := 6) (fun z => (ttZ 7 T5) (insZ 4 true z)) (ttZ 6 T6) 8 (nd0_8 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 33 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T4)) 10 :=
  elimZ (n := 7) (ttZ 8 T4) 1 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T4) (insZ 1 false z)) (ttZ 7 T5) 9 (nd0_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_11 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T3)) 11 :=
  elimZ (n := 8) (ttZ 9 T3) 1 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 1 true z)) (ttZ 8 T4) 10 (nd0_10 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T11 : ℕ := 115792089237316195423054047124568401585551440009580295445712379598918641549312

set_option maxRecDepth 100000 in
theorem nd8_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T11)) 10 :=
  elimZ (n := 7) (ttZ 8 T11) 1 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T11) (insZ 1 true z)) (ttZ 7 T5) 9 (nd0_9 hG) (by decide +kernel))
    0 15 (by decide +kernel) (fun i => [1, 2, 4, 8, 15, 15, 15, 15].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 7 (by decide +kernel)

def T12 : ℕ := 115792089237316195423152511553231343522741070477969163104023327579273663907968

set_option maxRecDepth 100000 in
theorem nd9_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T12)) 10 :=
  elimZ (n := 7) (ttZ 8 T12) 2 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T12) (insZ 2 false z)) (ttZ 7 T5) 9 (nd0_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

def T13 : ℕ := 115792089237316195423152126932722777800606380494135236427185357961076905377920

set_option maxRecDepth 100000 in
theorem nd10_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T13)) 10 :=
  elimZ (n := 7) (ttZ 8 T13) 3 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T13) (insZ 3 true z)) (ttZ 7 T5) 9 (nd0_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 90 (by decide +kernel)

def T14 : ℕ := 115792089237316195423152128429346126353628193274871125486743931610900555923584

def T15 : ℕ := 340282366920627356480384490929690028168

def T16 : ℕ := 18446742968435517576

def T17 : ℕ := 4278102152

def T18 : ℕ := 65160

set_option maxRecDepth 100000 in
theorem nd11_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T18)) 5 :=
  elimZ (n := 3) (ttZ 4 T18) 2 false 4 (lbZ (n := 3) (fun z => (ttZ 4 T18) (insZ 2 false z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 4 (by decide +kernel)

def T19 : ℕ := 65192

set_option maxRecDepth 100000 in
theorem nd12_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T19)) 5 :=
  elimZ (n := 3) (ttZ 4 T19) 1 false 4 (lbZ (n := 3) (fun z => (ttZ 4 T19) (insZ 1 false z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd11_7 (hG : LB 8 (zf 8 g53) 12) : LB 5 (zf 5 (ttZ 5 T17)) 7 :=
  ruleRZ (n := 4) (ttZ 5 T17) 3 5 (lbZ (n := 4) (fun z => (ttZ 5 T17) (insZ 3 false z)) (ttZ 4 T18) 5 (nd11_5 hG) (by decide +kernel))
    (lbZ (n := 4) (fun z => (ttZ 5 T17) (insZ 3 true z)) (ttZ 4 T19) 5 (nd12_5 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 0 3 (by decide +kernel) (by decide +kernel) 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd11_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T16)) 8 :=
  elimZ (n := 5) (ttZ 6 T16) 4 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T16) (insZ 4 false z)) (ttZ 5 T17) 7 (nd11_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 16 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd11_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T15)) 9 :=
  elimZ (n := 6) (ttZ 7 T15) 4 true 8 (lbZ (n := 6) (fun z => (ttZ 7 T15) (insZ 4 true z)) (ttZ 6 T16) 8 (nd11_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 33 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd11_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T14)) 10 :=
  elimZ (n := 7) (ttZ 8 T14) 1 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T14) (insZ 1 true z)) (ttZ 7 T15) 9 (nd11_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T20 : ℕ := 115792089237316195423152128429930816561215508812601530617667282009093966954624

def T21 : ℕ := 340282366920627764485469913237552670856

set_option maxRecDepth 100000 in
theorem nd17_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T21)) 9 :=
  elimZ (n := 6) (ttZ 7 T21) 1 false 8 (lbZ (n := 6) (fun z => (ttZ 7 T21) (insZ 1 false z)) (ttZ 6 T6) 8 (nd0_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd17_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T20)) 10 :=
  elimZ (n := 7) (ttZ 8 T20) 1 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T20) (insZ 1 true z)) (ttZ 7 T21) 9 (nd17_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T22 : ℕ := 108065549125394563562815845175781717740653997544533803378975352879882812031104

def T23 : ℕ := 338947924971937175294337788182635522184

def T24 : ℕ := 17215713814977216640

set_option maxRecDepth 100000 in
theorem nd19_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T24)) 8 :=
  elimZ (n := 5) (ttZ 6 T24) 4 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T24) (insZ 4 true z)) (ttZ 5 T7) 7 (nd0_7 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 17 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd19_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T23)) 9 :=
  elimZ (n := 6) (ttZ 7 T23) 1 false 8 (lbZ (n := 6) (fun z => (ttZ 7 T23) (insZ 1 false z)) (ttZ 6 T24) 8 (nd19_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd19_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T22)) 10 :=
  elimZ (n := 7) (ttZ 8 T22) 1 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T22) (insZ 1 true z)) (ttZ 7 T23) 9 (nd19_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T25 : ℕ := 115792089237316195423570985008687907853247278405008149831185208570508317065344

def T26 : ℕ := 340282366920938463463302267188760062088

def T27 : ℕ := 18446744073422930048

set_option maxRecDepth 100000 in
theorem nd22_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T27)) 8 :=
  elimZ (n := 5) (ttZ 6 T27) 5 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T27) (insZ 5 false z)) (ttZ 5 T7) 7 (nd0_7 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd22_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T26)) 9 :=
  elimZ (n := 6) (ttZ 7 T26) 1 false 8 (lbZ (n := 6) (fun z => (ttZ 7 T26) (insZ 1 false z)) (ttZ 6 T27) 8 (nd22_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd22_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T25)) 10 :=
  elimZ (n := 7) (ttZ 8 T25) 1 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T25) (insZ 1 true z)) (ttZ 7 T26) 9 (nd22_9 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T3)) 12 :=
  slockZ (n := 8) (ttZ 9 T3) 10 (fun i : Fin 9 => [false, true, true, true, true, true, true, true, true].getD i false) (fun i : Fin 9 => [true, true, false, true, false, true, true, false, true].getD i false) (nd0_11 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 1 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 1 true z)) (ttZ 8 T4) 10 (nd0_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨2, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 2 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 2 false z)) (ttZ 8 T11) 10 (nd8_10 hG) (by decide +kernel)) 0 15 (by decide +kernel)
      | ⟨3, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 3 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 3 true z)) (ttZ 8 T12) 10 (nd9_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨4, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 4 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 4 false z)) (ttZ 8 T13) 10 (nd10_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨5, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 5 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 5 true z)) (ttZ 8 T14) 10 (nd11_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨6, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 6 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 6 true z)) (ttZ 8 T20) 10 (nd17_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨7, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 7 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 7 false z)) (ttZ 8 T22) 10 (nd19_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨8, _⟩, _ => singleZ (n := 7) (ttZ 9 T3) 8 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T3) (insZ 8 true z)) (ttZ 8 T25) 10 (nd22_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨_ + 9, h⟩, _ => absurd h (by omega))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) (fun k => [0, 324, 3, 338, 11, 330, 262, 257, 70].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 260, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 272, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T2)) 13 :=
  elimZ (n := 9) (ttZ 10 T2) 6 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T2) (insZ 6 true z)) (ttZ 9 T3) 12 (nd0_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 321 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_14 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T1)) 14 :=
  elimZ (n := 10) (ttZ 11 T1) 1 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 1 false z)) (ttZ 10 T2) 13 (nd0_13 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T28 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963109018569756952110853313954000630551910007755704060522668005284077649607139038509689176579724077249262726880487443786166267416250914091718429453370946110164385865003762793618530193641913982788271807239586256997461613508274202792

def T29 : ℕ := 13407807929942597099574024998205846127479211302773599000939580231056647787147157497794061144102726813515007529457279766683492469083422833020362846988970120

def T30 : ℕ := 115792089237316195423546368899963192686891233124773497235456631701745634420872

def T31 : ℕ := 338947924993064685293222479787924695176

def T32 : ℕ := 18369880293835843720

def T33 : ℕ := 4276922536

def T34 : ℕ := 59528

set_option maxRecDepth 100000 in
theorem nd27_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T34)) 5 :=
  elimZ (n := 3) (ttZ 4 T34) 2 true 4 (lbZ (n := 3) (fun z => (ttZ 4 T34) (insZ 2 true z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_6 (hG : LB 8 (zf 8 g53) 12) : LB 5 (zf 5 (ttZ 5 T33)) 6 :=
  elimZ (n := 4) (ttZ 5 T33) 1 false 5 (lbZ (n := 4) (fun z => (ttZ 5 T33) (insZ 1 false z)) (ttZ 4 T34) 5 (nd27_5 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

def T35 : ℕ := 60552

set_option maxRecDepth 100000 in
theorem nd29_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T35)) 5 :=
  elimZ (n := 3) (ttZ 4 T35) 2 true 4 (lbZ (n := 3) (fun z => (ttZ 4 T35) (insZ 2 true z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T36 : ℕ := 65260

set_option maxRecDepth 100000 in
theorem nd30_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T36)) 5 :=
  elimZ (n := 3) (ttZ 4 T36) 1 false 4 (lbZ (n := 3) (fun z => (ttZ 4 T36) (insZ 1 false z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 2 (by decide +kernel) (fun i => [1, 5, 2, 2].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_7 (hG : LB 8 (zf 8 g53) 12) : LB 5 (zf 5 (ttZ 5 T33)) 7 :=
  slockZ (n := 4) (ttZ 5 T33) 5 (fun i : Fin 5 => [false, true, true, true, true].getD i false) (fun i : Fin 5 => [true, false, false, true, true].getD i false) (nd27_6 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 3) (ttZ 5 T33) 1 false 5 (lbZ (n := 4) (fun z => (ttZ 5 T33) (insZ 1 false z)) (ttZ 4 T34) 5 (nd27_5 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨2, _⟩, _ => singleZ (n := 3) (ttZ 5 T33) 2 false 5 (lbZ (n := 4) (fun z => (ttZ 5 T33) (insZ 2 false z)) (ttZ 4 T35) 5 (nd29_5 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨3, _⟩, _ => singleZ (n := 3) (ttZ 5 T33) 3 true 5 (lbZ (n := 4) (fun z => (ttZ 5 T33) (insZ 3 true z)) (ttZ 4 T19) 5 (nd12_5 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨4, _⟩, _ => singleZ (n := 3) (ttZ 5 T33) 4 true 5 (lbZ (n := 4) (fun z => (ttZ 5 T33) (insZ 4 true z)) (ttZ 4 T36) 5 (nd30_5 hG) (by decide +kernel)) 0 2 (by decide +kernel)
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3].getD i 0) (by decide +kernel) (fun k => [0, 1, 1, 20, 2].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T32)) 8 :=
  elimZ (n := 5) (ttZ 6 T32) 2 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T32) (insZ 2 true z)) (ttZ 5 T33) 7 (nd27_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T37 : ℕ := 18374383893463214216

set_option maxRecDepth 100000 in
theorem nd32_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T37)) 8 :=
  elimZ (n := 5) (ttZ 6 T37) 3 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T37) (insZ 3 true z)) (ttZ 5 T33) 7 (nd27_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_10 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T31)) 10 :=
  ruleRZ (n := 6) (ttZ 7 T31) 4 8 (lbZ (n := 6) (fun z => (ttZ 7 T31) (insZ 4 false z)) (ttZ 6 T32) 8 (nd27_8 hG) (by decide +kernel))
    (lbZ (n := 6) (fun z => (ttZ 7 T31) (insZ 4 true z)) (ttZ 6 T37) 8 (nd32_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 0 3 (by decide +kernel) (by decide +kernel) 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T30)) 11 :=
  elimZ (n := 7) (ttZ 8 T30) 6 false 10 (lbZ (n := 7) (fun z => (ttZ 8 T30) (insZ 6 false z)) (ttZ 7 T31) 10 (nd27_10 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 64 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T29)) 12 :=
  elimZ (n := 8) (ttZ 9 T29) 6 true 11 (lbZ (n := 8) (fun z => (ttZ 9 T29) (insZ 6 true z)) (ttZ 8 T30) 11 (nd27_11 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 130 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd27_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T28)) 13 :=
  elimZ (n := 9) (ttZ 10 T28) 2 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T28) (insZ 2 false z)) (ttZ 9 T29) 12 (nd27_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

def T38 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956665363711958615189133134557498635117741070859959361559121374023828388911008870346954786393013802636779077056339619867970186690540297954718878631324355235178415582819142701077589410887722905302650791895265505324429791785856305288

set_option maxRecDepth 100000 in
theorem nd37_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T38)) 13 :=
  elimZ (n := 9) (ttZ 10 T38) 2 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T38) (insZ 2 true z)) (ttZ 9 T29) 12 (nd27_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 13 (by decide +kernel)

def T39 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044402233005900555450255639033565607359505024112326732463026102536239257415780398849409488020231638659142590273332062502453521957150392928574236906788225152344805254219311822910796333442617792415590583792489715974225412928088200

set_option maxRecDepth 100000 in
theorem nd38_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T39)) 13 :=
  elimZ (n := 9) (ttZ 10 T39) 3 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T39) (insZ 3 false z)) (ttZ 9 T29) 12 (nd27_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T40 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044396449337062684770095278738582321469070650194278648216711120730057706660654397024202719237798915672285285546256349407666712299743543654116058948998527341656602400722893040568439490310236551002102834409004123946609367048562824

set_option maxRecDepth 100000 in
theorem nd39_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T40)) 13 :=
  elimZ (n := 9) (ttZ 10 T40) 4 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T40) (insZ 4 true z)) (ttZ 9 T29) 12 (nd27_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 372 (by decide +kernel)

def T41 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044396449425313121020821887249088640815513258591832800670907849456660197474205197038077020107156263732947576975318696646805086377631208384391953379613820476179329133726140551793444864415101220398347656376533220600328695495305352

def T42 : ℕ := 13407807929942597099574024998205846127479365219355706312460804361559296670008544544610911062384619031156000728244079020783196658873183365403201340000741544

def T43 : ℕ := 115792089237316195423570889226157623878910421441096204745714519704741113014440

def T44 : ℕ := 340277174539567461282345403446710544552

def T45 : ℕ := 18446441624942192808

set_option maxRecDepth 100000 in
theorem nd40_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T45)) 8 :=
  elimZ (n := 5) (ttZ 6 T45) 3 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T45) (insZ 3 false z)) (ttZ 5 T33) 7 (nd27_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 24 (by decide +kernel)

def T46 : ℕ := 18446443823999003304

set_option maxRecDepth 100000 in
theorem nd41_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T46)) 8 :=
  elimZ (n := 5) (ttZ 6 T46) 2 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T46) (insZ 2 false z)) (ttZ 5 T33) 7 (nd27_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd40_10 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T44)) 10 :=
  ruleRZ (n := 6) (ttZ 7 T44) 4 8 (lbZ (n := 6) (fun z => (ttZ 7 T44) (insZ 4 false z)) (ttZ 6 T45) 8 (nd40_8 hG) (by decide +kernel))
    (lbZ (n := 6) (fun z => (ttZ 7 T44) (insZ 4 true z)) (ttZ 6 T46) 8 (nd41_8 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 0 3 (by decide +kernel) (by decide +kernel) 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd40_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T43)) 11 :=
  elimZ (n := 7) (ttZ 8 T43) 6 false 10 (lbZ (n := 7) (fun z => (ttZ 8 T43) (insZ 6 false z)) (ttZ 7 T44) 10 (nd40_10 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 64 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd40_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T42)) 12 :=
  elimZ (n := 8) (ttZ 9 T42) 6 true 11 (lbZ (n := 8) (fun z => (ttZ 9 T42) (insZ 6 true z)) (ttZ 8 T43) 11 (nd40_11 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 130 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd40_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T41)) 13 :=
  elimZ (n := 9) (ttZ 10 T41) 2 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T41) (insZ 2 true z)) (ttZ 9 T42) 12 (nd40_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T47 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044396449425313126961681571942920622414723916780130704156743388605422520393153564415009064769384083744371524552174021468439507040267525145215202603252126957869040144498571736066070965486054183904491504875384743891744788591454344

set_option maxRecDepth 100000 in
theorem nd46_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T47)) 13 :=
  elimZ (n := 9) (ttZ 10 T47) 1 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T47) (insZ 1 false z)) (ttZ 9 T3) 12 (nd0_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T48 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044396449425313126961681571942920623631374748146049429127722483458833540361105750899973687030615681851323343507160160317858285157506948701194014748191023046905528257354180954882772155228915020544022382621602978594795600122259592

set_option maxRecDepth 100000 in
theorem nd47_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T48)) 13 :=
  elimZ (n := 9) (ttZ 10 T48) 1 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T48) (insZ 1 false z)) (ttZ 9 T3) 12 (nd0_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T49 : ℕ := 179064335116592704887263201545554105790908483841035316288008560149008478397527580744890397564498881773151056100677512906273337917293491304856118451953635180072263675202781125365738680562841678674083813199482868226113082487653758511827585865617956377108034878688109133815260555248324705272892237117889626810504

def T50 : ℕ := 13407603339907807219442491178309060053130094639319875504755287556505234342339507064042385498030756278273624934173019823656956878927602040912888857652406440

def T51 : ℕ := 115338002179580765939835287803614973981785647733530809287564976542582095521928

set_option maxRecDepth 100000 in
theorem nd48_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T51)) 11 :=
  elimZ (n := 7) (ttZ 8 T51) 6 true 10 (lbZ (n := 7) (fun z => (ttZ 8 T51) (insZ 6 true z)) (ttZ 7 T31) 10 (nd27_10 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 66 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd48_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T50)) 12 :=
  elimZ (n := 8) (ttZ 9 T50) 2 false 11 (lbZ (n := 8) (fun z => (ttZ 9 T50) (insZ 2 false z)) (ttZ 8 T51) 11 (nd48_11 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd48_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T49)) 13 :=
  elimZ (n := 9) (ttZ 10 T49) 2 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T49) (insZ 2 true z)) (ttZ 9 T50) 12 (nd48_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T52 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124325188204535937307416206828026073815108276996105186473913792339355106434612264746517303256505838699455085122968607952210568919598833220585077206069848200

def T53 : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546975035000273028862174324881622660114155141067628136472386860337940308469928

def T54 : ℕ := 115792089237316195423570985008687907853268650223712690261287431880269286123656

set_option maxRecDepth 100000 in
theorem nd51_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T54)) 11 :=
  elimZ (n := 7) (ttZ 8 T54) 7 false 10 (lbZ (n := 7) (fun z => (ttZ 8 T54) (insZ 7 false z)) (ttZ 7 T31) 10 (nd27_10 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd51_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T53)) 12 :=
  elimZ (n := 8) (ttZ 9 T53) 2 false 11 (lbZ (n := 8) (fun z => (ttZ 9 T53) (insZ 2 false z)) (ttZ 8 T54) 11 (nd51_11 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd51_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T52)) 13 :=
  elimZ (n := 9) (ttZ 10 T52) 2 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T52) (insZ 2 true z)) (ttZ 9 T53) 12 (nd51_12 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T1)) 15 :=
  slockZ (n := 10) (ttZ 11 T1) 13 (fun i : Fin 11 => [false, true, true, true, true, true, true, true, true, true, true].getD i false) (fun i : Fin 11 => [true, false, true, false, true, false, true, true, true, false, true].getD i false) (nd0_14 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 1 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 1 false z)) (ttZ 10 T2) 13 (nd0_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨2, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 2 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 2 true z)) (ttZ 10 T28) 13 (nd27_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨3, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 3 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 3 false z)) (ttZ 10 T38) 13 (nd37_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨4, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 4 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 4 true z)) (ttZ 10 T39) 13 (nd38_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨5, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 5 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 5 false z)) (ttZ 10 T40) 13 (nd39_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨6, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 6 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 6 true z)) (ttZ 10 T41) 13 (nd40_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨7, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 7 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 7 true z)) (ttZ 10 T47) 13 (nd46_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨8, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 8 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 8 true z)) (ttZ 10 T48) 13 (nd47_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨9, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 9 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 9 false z)) (ttZ 10 T49) 13 (nd48_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨10, _⟩, _ => singleZ (n := 9) (ttZ 11 T1) 10 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T1) (insZ 10 true z)) (ttZ 10 T52) 13 (nd51_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨_ + 11, h⟩, _ => absurd h (by omega))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) (fun k => [0, 1, 1416, 5, 1444, 21, 1428, 1292, 1026, 1025, 258].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1026, 0, 0, 0, 0, 0, 0, 0, 0, 1281, 1026, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1032, 0, 0, 0, 0, 0, 0, 0, 0, 1281, 1026, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1056, 0, 0, 0, 0, 0, 0, 0, 0, 1281, 1026, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 1026, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 11 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 11 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_16 (hG : LB 8 (zf 8 g53) 12) : LB 12 (zf 12 (ttZ 12 T0)) 16 :=
  elimZ (n := 11) (ttZ 12 T0) 1 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 1 true z)) (ttZ 11 T1) 15 (nd0_15 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T55 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111178669526753865251984733241338309487104515115067564428059316968625330303434886895872478409045339130980995460107397413843738553820355573132281039352734468798339369953676804496938836513104578189826410118147445377342214087342773100413976387539032921901868489301159017490024049447747774506635019024973212696113688909932648063088299769254123848236948081172495262944365181940718077102053882141591227342184526344525264341674958543963822772888802962155128826290538624

def T56 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949642602744080227777641850337354947787315224176239076371101430436656978413743600461033593525689896078980254426730715815984291837304368282273762757556714850480582756421590216023004758892085298412890368314443126112719786414735488

def T57 : ℕ := 13407807929942597099574024998205846127479208897976733667608063108773615192902155174555989367805750609492570405169370739031647649632669332485903811956736128

def T58 : ℕ := 115330935116755579748618737437492023148271424658977097075717507824050652610688

set_option maxRecDepth 100000 in
theorem nd55_12 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T58)) 12 :=
  lbZ (n := 8) (ttZ 8 T58) g53 12 hG (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd55_13 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T57)) 13 :=
  elimZ (n := 8) (ttZ 9 T57) 7 false 12 (lbZ (n := 8) (fun z => (ttZ 9 T57) (insZ 7 false z)) (ttZ 8 T58) 12 (nd55_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 128 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd55_14 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T56)) 14 :=
  elimZ (n := 9) (ttZ 10 T56) 7 true 13 (lbZ (n := 9) (fun z => (ttZ 10 T56) (insZ 7 true z)) (ttZ 9 T57) 13 (nd55_13 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 260 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd55_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T55)) 15 :=
  elimZ (n := 10) (ttZ 11 T55) 3 false 14 (lbZ (n := 10) (fun z => (ttZ 11 T55) (insZ 3 false z)) (ttZ 10 T56) 14 (nd55_14 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

def T59 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111031555731131170721804208062842685465702526745182389816852789233016799475760762092461954276294261027475577918823523519303786152868968532378514965500221583606127619298979111199628537910786406456209487916233438996319393851369089462741371392607796929167374285378310306282309602328605406971476241421248102367216577880723193292529515947967858355942000894833608024373238359695414947161308883949440598904592080717566386095950296760863416667199454747288682377049571456

set_option maxRecDepth 100000 in
theorem nd59_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T59)) 15 :=
  elimZ (n := 10) (ttZ 11 T59) 4 false 14 (lbZ (n := 10) (fun z => (ttZ 11 T59) (insZ 4 false z)) (ttZ 10 T56) 14 (nd55_14 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T60 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111031555731131036922586562669323292965443278847622294891865452582828584377676836596924175767686577924988568034849131642675582174204265112488274712509075485028189433783050800730153232838536761362453725105861545297811939738392531916786962997793944566690655347420845319522161286804206435876643143327402540591016629909804540894703795106032512090853727690239877876959269673145121369316644569364010956351038228277390203049731062501598268848783959202205518559726043264

set_option maxRecDepth 100000 in
theorem nd60_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T60)) 15 :=
  elimZ (n := 10) (ttZ 11 T60) 6 false 14 (lbZ (n := 10) (fun z => (ttZ 11 T60) (insZ 6 false z)) (ttZ 10 T56) 14 (nd55_14 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 43 (by decide +kernel)

def T61 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111031555731131036922586562669323292965610376397017867082717619825282992696902312067667849801153430525943633013150880028626950348452530212088502412036206418362318351412171443642628490748586651676553142388997672770916070465594036629034943537600037104910452700600312905954861002228759521749084679826399328883111336931067766565839484880318096546805041605241191140725079561366590459560473482498876168157706710031041493875189661741899424047786716846943014511945220224

set_option maxRecDepth 100000 in
theorem nd61_14 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T61)) 14 :=
  elimZ (n := 10) (ttZ 11 T61) 1 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 1 true z)) (ttZ 10 T47) 13 (nd46_13 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T62 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500835278254212353434223184733381965231296718462733148354361554452642379980050008035138686523675919188581658823802845698406952315060765655933159260786956973456968490330768176545321083694959350333814564478996841107172849149737535832064

set_option maxRecDepth 100000 in
theorem nd62_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T62)) 13 :=
  elimZ (n := 9) (ttZ 10 T62) 1 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T62) (insZ 1 true z)) (ttZ 9 T3) 12 (nd0_12 hG) (by decide +kernel))
    0 15 (by decide +kernel) (fun i => [1, 2, 4, 8, 15, 15, 15, 15, 15, 15].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 7 (by decide +kernel)

def T63 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044400787110754712729850218211802654022160238431195265160321802451330030330868910366390170512668202737476750381238300267758170611599584910208897379806505174751925508990291148883528116087771926860518949845082972309136377307498624

set_option maxRecDepth 100000 in
theorem nd63_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T63)) 13 :=
  elimZ (n := 9) (ttZ 10 T63) 2 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T63) (insZ 2 false z)) (ttZ 9 T3) 12 (nd0_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

def T64 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949272453586484426279325189166244579271139760476354625490468488107234674418723829037245335501815328055235295293605162095809836862717496502026037639352647139494680160393880440299427075048242927322784935076613351738362159175860352

def T65 : ℕ := 13407807929942597099574024998205846127479208897976733667607124949761759734356212924685023052421640558684009730406411906005006328589081048202791319865688192

def T66 : ℕ := 115792089237316195423545985793719784765983854353388148842146590610633246408832

def T67 : ℕ := 338927156761994903877739741845500493952

def T68 : ℕ := 18373273583750250624

def T69 : ℕ := 4277831808

def T70 : ℕ := 64128

set_option maxRecDepth 100000 in
theorem nd64_5 (hG : LB 8 (zf 8 g53) 12) : LB 4 (zf 4 (ttZ 4 T70)) 5 :=
  elimZ (n := 3) (ttZ 4 T70) 1 true 4 (lbZ (n := 3) (fun z => (ttZ 4 T70) (insZ 1 true z)) (ttZ 3 T9) 4 (nd0_4 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_7 (hG : LB 8 (zf 8 g53) 12) : LB 5 (zf 5 (ttZ 5 T69)) 7 :=
  ruleRZ (n := 4) (ttZ 5 T69) 3 5 (lbZ (n := 4) (fun z => (ttZ 5 T69) (insZ 3 false z)) (ttZ 4 T70) 5 (nd64_5 hG) (by decide +kernel))
    (lbZ (n := 4) (fun z => (ttZ 5 T69) (insZ 3 true z)) (ttZ 4 T18) 5 (nd11_5 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel) 0 7 0 3 (by decide +kernel) (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T68)) 8 :=
  elimZ (n := 5) (ttZ 6 T68) 3 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T68) (insZ 3 true z)) (ttZ 5 T69) 7 (nd64_7 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T71 : ℕ := 18373277981796761728

set_option maxRecDepth 100000 in
theorem nd67_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T71)) 8 :=
  elimZ (n := 5) (ttZ 6 T71) 1 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T71) (insZ 1 true z)) (ttZ 5 T17) 7 (nd11_7 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_10 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T67)) 10 :=
  ruleRZ (n := 6) (ttZ 7 T67) 5 8 (lbZ (n := 6) (fun z => (ttZ 7 T67) (insZ 5 false z)) (ttZ 6 T68) 8 (nd64_8 hG) (by decide +kernel))
    (lbZ (n := 6) (fun z => (ttZ 7 T67) (insZ 5 true z)) (ttZ 6 T71) 8 (nd67_8 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 0 7 (by decide +kernel) (by decide +kernel) 42 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T66)) 11 :=
  elimZ (n := 7) (ttZ 8 T66) 6 false 10 (lbZ (n := 7) (fun z => (ttZ 8 T66) (insZ 6 false z)) (ttZ 7 T67) 10 (nd64_10 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 64 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T65)) 12 :=
  elimZ (n := 8) (ttZ 9 T65) 6 true 11 (lbZ (n := 8) (fun z => (ttZ 9 T65) (insZ 6 true z)) (ttZ 8 T66) 11 (nd64_11 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 129 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd64_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T64)) 13 :=
  elimZ (n := 9) (ttZ 10 T64) 3 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T64) (insZ 3 true z)) (ttZ 9 T65) 12 (nd64_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 27 (by decide +kernel)

def T72 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949642602744166411829716337444173320023393873443244705459620138349170477847628018518478034698841599632341209903764651323699432264538693536879100819126662863706391725730104702347926084889037371047805371451146457166711155517849728

set_option maxRecDepth 100000 in
theorem nd72_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T72)) 13 :=
  elimZ (n := 9) (ttZ 10 T72) 4 false 12 (lbZ (n := 9) (fun z => (ttZ 10 T72) (insZ 4 false z)) (ttZ 9 T65) 12 (nd64_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T73 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949642602744080229763085303066590231170528851478725610098434209917655024265670122385434810025119300436931756015559838806754575846710770471871938307140932382602209710391671705666622503071030028095964982158750662771164887608492160

set_option maxRecDepth 100000 in
theorem nd73_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T73)) 13 :=
  elimZ (n := 9) (ttZ 10 T73) 5 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T73) (insZ 5 true z)) (ttZ 9 T65) 12 (nd64_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 362 (by decide +kernel)

def T74 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949642602744080229763105368892630683645152765415188328692290565532330682340144882862281375443249247819438988115714504230989036946979145741276333706079692636308533273395186768361214966438948336167027793774431359344944374777675904

def T75 : ℕ := 13407807929942597099574024998205846127479211302774251056542899608014730808265654972156888762643780651722766109342995543168976083749145264266434884590413960

set_option maxRecDepth 100000 in
theorem nd74_11 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T75)) 11 :=
  elimZ (n := 8) (ttZ 9 T75) 1 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 1 false z)) (ttZ 8 T14) 10 (nd11_10 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T76 : ℕ := 115792089237316195423570889225767890109046255960754139047247077461481335859368

set_option maxRecDepth 100000 in
theorem nd75_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T76)) 10 :=
  elimZ (n := 7) (ttZ 8 T76) 1 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T76) (insZ 1 false z)) (ttZ 7 T15) 9 (nd11_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 1 (by decide +kernel)

def T77 : ℕ := 115792089237316195423544836404032590240575558832039281067871605584993425328264

set_option maxRecDepth 100000 in
theorem nd76_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T77)) 10 :=
  elimZ (n := 7) (ttZ 8 T77) 2 true 9 (lbZ (n := 7) (fun z => (ttZ 8 T77) (insZ 2 true z)) (ttZ 7 T15) 9 (nd11_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 13 (by decide +kernel)

def T78 : ℕ := 115792089237316195423546368922958198738168033469130429803544792171764351805576

set_option maxRecDepth 100000 in
theorem nd77_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T78)) 10 :=
  elimZ (n := 7) (ttZ 8 T78) 3 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T78) (insZ 3 false z)) (ttZ 7 T15) 9 (nd11_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 5 (by decide +kernel)

def T79 : ℕ := 115792089237316195423546368900067071137616902167862591122639677450990318561416

def T80 : ℕ := 340282366915651750177977258520910790784

set_option maxRecDepth 100000 in
theorem nd78_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T80)) 9 :=
  elimZ (n := 6) (ttZ 7 T80) 1 true 8 (lbZ (n := 6) (fun z => (ttZ 7 T80) (insZ 1 true z)) (ttZ 6 T16) 8 (nd11_8 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd78_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T79)) 10 :=
  elimZ (n := 7) (ttZ 8 T79) 1 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T79) (insZ 1 false z)) (ttZ 7 T80) 9 (nd78_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T81 : ℕ := 115338002181496985135145152895758273098325067774124482483080612956825916582024

def T82 : ℕ := 317576106256828135526140766328903991424

def T83 : ℕ := 18374308834614749320

set_option maxRecDepth 100000 in
theorem nd80_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T83)) 8 :=
  elimZ (n := 5) (ttZ 6 T83) 4 true 7 (lbZ (n := 5) (fun z => (ttZ 6 T83) (insZ 4 true z)) (ttZ 5 T17) 7 (nd11_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 17 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd80_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T82)) 9 :=
  elimZ (n := 6) (ttZ 7 T82) 1 true 8 (lbZ (n := 6) (fun z => (ttZ 7 T82) (insZ 1 true z)) (ttZ 6 T83) 8 (nd80_8 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd80_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T81)) 10 :=
  elimZ (n := 7) (ttZ 8 T81) 1 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T81) (insZ 1 false z)) (ttZ 7 T82) 9 (nd80_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

def T84 : ℕ := 115792089237316195423570985008687907853268650223718321523384991820324060833928

def T85 : ℕ := 340282366920938463462143698574715682944

def T86 : ℕ := 18446744073692686472

set_option maxRecDepth 100000 in
theorem nd83_8 (hG : LB 8 (zf 8 g53) 12) : LB 6 (zf 6 (ttZ 6 T86)) 8 :=
  elimZ (n := 5) (ttZ 6 T86) 5 false 7 (lbZ (n := 5) (fun z => (ttZ 6 T86) (insZ 5 false z)) (ttZ 5 T17) 7 (nd11_7 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd83_9 (hG : LB 8 (zf 8 g53) 12) : LB 7 (zf 7 (ttZ 7 T85)) 9 :=
  elimZ (n := 6) (ttZ 7 T85) 1 true 8 (lbZ (n := 6) (fun z => (ttZ 7 T85) (insZ 1 true z)) (ttZ 6 T86) 8 (nd83_8 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd83_10 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T84)) 10 :=
  elimZ (n := 7) (ttZ 8 T84) 1 false 9 (lbZ (n := 7) (fun z => (ttZ 8 T84) (insZ 1 false z)) (ttZ 7 T85) 9 (nd83_9 hG) (by decide +kernel))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd74_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T75)) 12 :=
  slockZ (n := 8) (ttZ 9 T75) 10 (fun i : Fin 9 => [false, true, true, true, true, true, true, true, true].getD i false) (fun i : Fin 9 => [true, false, true, false, true, false, true, false, true].getD i false) (nd74_11 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 1 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 1 false z)) (ttZ 8 T14) 10 (nd11_10 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨2, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 2 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 2 true z)) (ttZ 8 T76) 10 (nd75_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨3, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 3 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 3 false z)) (ttZ 8 T77) 10 (nd76_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨4, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 4 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 4 true z)) (ttZ 8 T78) 10 (nd77_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨5, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 5 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 5 false z)) (ttZ 8 T4) 10 (nd0_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨6, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 6 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 6 true z)) (ttZ 8 T79) 10 (nd78_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨7, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 7 false 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 7 false z)) (ttZ 8 T81) 10 (nd80_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨8, _⟩, _ => singleZ (n := 7) (ttZ 9 T75) 8 true 10 (lbZ (n := 8) (fun z => (ttZ 9 T75) (insZ 8 true z)) (ttZ 8 T84) 10 (nd83_10 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨_ + 9, h⟩, _ => absurd h (by omega))
    0 3 (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3, 3, 3, 3].getD i 0) (by decide +kernel) (fun k => [0, 1, 328, 5, 324, 21, 258, 257, 66].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 258, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0, 257, 0, 65, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 33, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 9 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd74_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T74)) 13 :=
  elimZ (n := 9) (ttZ 10 T74) 1 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T74) (insZ 1 true z)) (ttZ 9 T75) 12 (nd74_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 3 (by decide +kernel) 3 (by decide +kernel)

def T87 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500956949642602744080229763105368892630685756678269840017772183489891972122650670014409351886640354562648156088921232689109035792583245035846908837548299413812910887844208261443965871279539419272762801730782735693458700996116375175296

def T88 : ℕ := 13407807929942597099574024998205846127479211302884338990136775257115415408143069965693998943037400577668866123576640608375444543074865081041216592272197760

set_option maxRecDepth 100000 in
theorem nd87_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T88)) 12 :=
  elimZ (n := 8) (ttZ 9 T88) 3 false 11 (lbZ (n := 8) (fun z => (ttZ 9 T88) (insZ 3 false z)) (ttZ 8 T66) 11 (nd64_11 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd87_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T87)) 13 :=
  elimZ (n := 9) (ttZ 10 T87) 3 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T87) (insZ 3 true z)) (ttZ 9 T88) 12 (nd87_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T89 : ℕ := 179053363370722212590604917609933100271051336227583629190790973679795776223016259909640344102905375891880114040105953728085154535527497206663025638846002965652542020356597061595668167673269830345878212702899901829331058194087724770718292006901480298262356162898833258543398483235563780020460042469713993826432

def T90 : ℕ := 13355228278514651534227901076787918216157624143709158672509265315854042775204559421725007260209111056434350558549092591887866321243560128709450964112803968

def T91 : ℕ := 115330935116755579745861735890969245714893005873470769504362347613275696431232

set_option maxRecDepth 100000 in
theorem nd89_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T91)) 11 :=
  elimZ (n := 7) (ttZ 8 T91) 6 true 10 (lbZ (n := 7) (fun z => (ttZ 8 T91) (insZ 6 true z)) (ttZ 7 T67) 10 (nd64_10 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 65 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd89_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T90)) 12 :=
  elimZ (n := 8) (ttZ 9 T90) 3 false 11 (lbZ (n := 8) (fun z => (ttZ 9 T90) (insZ 3 false z)) (ttZ 8 T91) 11 (nd89_11 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd89_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T89)) 13 :=
  elimZ (n := 9) (ttZ 10 T89) 3 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T89) (insZ 3 true z)) (ttZ 9 T90) 12 (nd89_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T92 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124324369894344754603769235211769833225194606055794533875005993341043334516069435872529878243279293767502584658315698936235606803052002282880464226116206720

def T93 : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546522715141998316698251739650861276317616880048124512321255382617274395428992

def T94 : ℕ := 115792089237316195423570985008687907853268629455481620479871949142326861922432

set_option maxRecDepth 100000 in
theorem nd92_11 (hG : LB 8 (zf 8 g53) 12) : LB 8 (zf 8 (ttZ 8 T94)) 11 :=
  elimZ (n := 7) (ttZ 8 T94) 7 false 10 (lbZ (n := 7) (fun z => (ttZ 8 T94) (insZ 7 false z)) (ttZ 7 T67) 10 (nd64_10 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd92_12 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T93)) 12 :=
  elimZ (n := 8) (ttZ 9 T93) 3 false 11 (lbZ (n := 8) (fun z => (ttZ 9 T93) (insZ 3 false z)) (ttZ 8 T94) 11 (nd92_11 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd92_13 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T92)) 13 :=
  elimZ (n := 9) (ttZ 10 T92) 3 true 12 (lbZ (n := 9) (fun z => (ttZ 10 T92) (insZ 3 true z)) (ttZ 9 T93) 12 (nd92_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd61_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T61)) 15 :=
  slockZ (n := 10) (ttZ 11 T61) 13 (fun i : Fin 11 => [false, true, true, true, true, true, true, true, true, true, true].getD i false) (fun i : Fin 11 => [true, true, false, true, false, true, false, true, true, false, true].getD i false) (nd61_14 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 1 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 1 true z)) (ttZ 10 T47) 13 (nd46_13 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨2, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 2 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 2 false z)) (ttZ 10 T62) 13 (nd62_13 hG) (by decide +kernel)) 0 15 (by decide +kernel)
      | ⟨3, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 3 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 3 true z)) (ttZ 10 T63) 13 (nd63_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨4, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 4 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 4 false z)) (ttZ 10 T64) 13 (nd64_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨5, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 5 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 5 true z)) (ttZ 10 T72) 13 (nd72_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨6, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 6 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 6 false z)) (ttZ 10 T73) 13 (nd73_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨7, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 7 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 7 true z)) (ttZ 10 T74) 13 (nd74_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨8, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 8 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 8 true z)) (ttZ 10 T87) 13 (nd87_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨9, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 9 false 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 9 false z)) (ttZ 10 T89) 13 (nd89_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨10, _⟩, _ => singleZ (n := 9) (ttZ 11 T61) 10 true 13 (lbZ (n := 10) (fun z => (ttZ 11 T61) (insZ 10 true z)) (ttZ 10 T92) 13 (nd92_13 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨_ + 11, h⟩, _ => absurd h (by omega))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) (fun k => [0, 1304, 3, 1298, 11, 1354, 43, 1322, 1028, 1025, 260].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1025, 0, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1025, 0, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1025, 0, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1025, 0, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 11 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 19, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 11 + v) 0) (by decide +kernel)

def T95 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283111031555731131036922586562669323292965610376397017867082717619825282992696911454721831005979170494266466494013780879317816706198948183079408072640292546859823462003086719969325713061746424857262447674800785946621780124085280238604497783308818245244963075554002546824069566434094440209212024680550982933738657491010699337488863002920716976391758183670220625241645860441717442002524281397022425669742253447891011217439633057072500505601267242164116565726049894528

def T96 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500957044400787110754712729850218211802656026055725386826106288993252798124651454554864576920136589990834913632687483568411313859687510582164884762235030294098733164964753693647509287506546252483893090334513191795358878867125711177856

set_option maxRecDepth 100000 in
theorem nd95_14 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T96)) 14 :=
  elimZ (n := 9) (ttZ 10 T96) 3 false 13 (lbZ (n := 9) (fun z => (ttZ 10 T96) (insZ 3 false z)) (ttZ 9 T57) 13 (nd55_13 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd95_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T95)) 15 :=
  elimZ (n := 10) (ttZ 11 T95) 3 true 14 (lbZ (n := 10) (fun z => (ttZ 11 T95) (insZ 3 true z)) (ttZ 10 T96) 14 (nd95_14 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

def T97 : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521913617439552833042502649185095600121765429673659675029995166551853089293125976292817489823093305296540635791330799118791687135801447854229076851969309231259598349106655171132135658951080458245588300218647616231462883846204950155602167078561367317614274912605013839789024780436825466883699314916214988341280896

def T98 : ℕ := 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124325188241996919919930178298183318182815017385260992189463464581603703893291529346599546536781028896552864258397035199457289530216054438442333041544169600

def T99 : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546515647753737551228475442460662301781052293747219344982829870249786529054848

set_option maxRecDepth 100000 in
theorem nd97_13 (hG : LB 8 (zf 8 g53) 12) : LB 9 (zf 9 (ttZ 9 T99)) 13 :=
  elimZ (n := 8) (ttZ 9 T99) 8 false 12 (lbZ (n := 8) (fun z => (ttZ 9 T99) (insZ 8 false z)) (ttZ 8 T58) 12 (nd55_12 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd97_14 (hG : LB 8 (zf 8 g53) 12) : LB 10 (zf 10 (ttZ 10 T98)) 14 :=
  elimZ (n := 9) (ttZ 10 T98) 3 false 13 (lbZ (n := 9) (fun z => (ttZ 10 T98) (insZ 3 false z)) (ttZ 9 T99) 13 (nd97_13 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd97_15 (hG : LB 8 (zf 8 g53) 12) : LB 11 (zf 11 (ttZ 11 T97)) 15 :=
  elimZ (n := 10) (ttZ 11 T97) 3 true 14 (lbZ (n := 10) (fun z => (ttZ 11 T97) (insZ 3 true z)) (ttZ 10 T98) 14 (nd97_14 hG) (by decide +kernel))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) 0 7 (by decide +kernel) 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nd0_17 (hG : LB 8 (zf 8 g53) 12) : LB 12 (zf 12 (ttZ 12 T0)) 17 :=
  slockZ (n := 11) (ttZ 12 T0) 15 (fun i : Fin 12 => [false, true, false, true, false, true, false, true, true, true, false, true].getD i false) (fun i : Fin 12 => [true, true, true, true, true, true, true, true, true, true, true, true].getD i false) (nd0_16 hG)
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 1 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 1 true z)) (ttZ 11 T1) 15 (nd0_15 hG) (by decide +kernel)) 0 3 (by decide +kernel)
      | ⟨2, _⟩, hk => by simp at hk
      | ⟨3, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 3 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 3 true z)) (ttZ 11 T55) 15 (nd55_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨4, _⟩, hk => by simp at hk
      | ⟨5, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 5 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 5 true z)) (ttZ 11 T59) 15 (nd59_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨6, _⟩, hk => by simp at hk
      | ⟨7, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 7 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 7 true z)) (ttZ 11 T60) 15 (nd60_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨8, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 8 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 8 true z)) (ttZ 11 T61) 15 (nd61_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨9, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 9 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 9 true z)) (ttZ 11 T95) 15 (nd95_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨10, _⟩, hk => by simp at hk
      | ⟨11, _⟩, _ => singleZ (n := 10) (ttZ 12 T0) 11 true 15 (lbZ (n := 11) (fun z => (ttZ 12 T0) (insZ 11 true z)) (ttZ 11 T97) 15 (nd97_15 hG) (by decide +kernel)) 0 7 (by decide +kernel)
      | ⟨_ + 12, h⟩, _ => absurd h (by omega))
    0 7 (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel) (fun k => [0, 2984, 0, 2978, 0, 2954, 0, 2858, 2730, 2474, 0, 938].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2561, 2052, 0, 516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2561, 2052, 0, 516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2561, 2052, 0, 516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2561, 2052, 0, 516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2052, 0, 516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 12 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 12 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rootLB (hG : LB 8 (zf 8 g53) 12) : LB 12 (zf 12 (ttZ 12 T0)) 17 :=
  (nd0_17 hG)

def f29 (z : ℕ → Bool) : Bool := gadZ 7 5 (fun i => if i < 9 then z i else if i = 9 then z 2 else z (i - 1))

theorem f29_lb (hG : LB 8 (zf 8 g53) 12) : LB 12 (zf 12 f29) 17 :=
  lbZ (n := 12) f29 (ttZ 12 T0) 17 (rootLB hG) (by decide +kernel)

def not29 : Circuit where
  gates := [g1 0, g2 .and 7 12, g2 .or 6 13, g2 .and 5 14, g2 .or 4 15, g2 .and 3 16, g2 .or 2 17,
    g2 .and 1 18, g2 .and 0 19, g2 .or 0 19, g2 .and 8 21, g2 .or 2 22, g2 .and 9 23, g2 .or 10 24,
    g2 .and 11 25, g2 .or 20 26]
  output := 27

theorem allBelow_chunks (g : ℕ → Bool) (B K : ℕ) (hB : 0 < B)
    (h : ∀ j, j < K → allBelow B (fun r => g (B * j + r)) = true) : ∀ M, M < B * K → g M = true := by
  intro M hM
  have hq : M / B < K := by
    rw [Nat.div_lt_iff_lt_mul hB]; rw [Nat.mul_comm] at hM; exact hM
  have := allBelow_sound _ _ (h (M / B) hq) (M % B) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem not29_chk0 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 0 + r))) ==
    f29 (bz 12 (256 * 0 + r))) = true := by
  decide +kernel

theorem not29_chk1 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 1 + r))) ==
    f29 (bz 12 (256 * 1 + r))) = true := by
  decide +kernel

theorem not29_chk2 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 2 + r))) ==
    f29 (bz 12 (256 * 2 + r))) = true := by
  decide +kernel

theorem not29_chk3 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 3 + r))) ==
    f29 (bz 12 (256 * 3 + r))) = true := by
  decide +kernel

theorem not29_chk4 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 4 + r))) ==
    f29 (bz 12 (256 * 4 + r))) = true := by
  decide +kernel

theorem not29_chk5 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 5 + r))) ==
    f29 (bz 12 (256 * 5 + r))) = true := by
  decide +kernel

theorem not29_chk6 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 6 + r))) ==
    f29 (bz 12 (256 * 6 + r))) = true := by
  decide +kernel

theorem not29_chk7 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 7 + r))) ==
    f29 (bz 12 (256 * 7 + r))) = true := by
  decide +kernel

theorem not29_chk8 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 8 + r))) ==
    f29 (bz 12 (256 * 8 + r))) = true := by
  decide +kernel

theorem not29_chk9 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 9 + r))) ==
    f29 (bz 12 (256 * 9 + r))) = true := by
  decide +kernel

theorem not29_chk10 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 10 + r))) ==
    f29 (bz 12 (256 * 10 + r))) = true := by
  decide +kernel

theorem not29_chk11 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 11 + r))) ==
    f29 (bz 12 (256 * 11 + r))) = true := by
  decide +kernel

theorem not29_chk12 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 12 + r))) ==
    f29 (bz 12 (256 * 12 + r))) = true := by
  decide +kernel

theorem not29_chk13 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 13 + r))) ==
    f29 (bz 12 (256 * 13 + r))) = true := by
  decide +kernel

theorem not29_chk14 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 14 + r))) ==
    f29 (bz 12 (256 * 14 + r))) = true := by
  decide +kernel

theorem not29_chk15 : allBelow 256 (fun r => not29.eval (List.ofFn (dec 12 (256 * 15 + r))) ==
    f29 (bz 12 (256 * 15 + r))) = true := by
  decide +kernel

theorem not29_chk : ∀ M, M < 2 ^ 12 →
    (not29.eval (List.ofFn (dec 12 M)) == f29 (bz 12 M)) = true := by
  refine allBelow_chunks (fun M => not29.eval (List.ofFn (dec 12 M)) == f29 (bz 12 M)) 256 16 (by norm_num) ?_
  intro j hj
  interval_cases j
  · exact not29_chk0
  · exact not29_chk1
  · exact not29_chk2
  · exact not29_chk3
  · exact not29_chk4
  · exact not29_chk5
  · exact not29_chk6
  · exact not29_chk7
  · exact not29_chk8
  · exact not29_chk9
  · exact not29_chk10
  · exact not29_chk11
  · exact not29_chk12
  · exact not29_chk13
  · exact not29_chk14
  · exact not29_chk15

theorem not29_computes : ∀ x : Fin 12 → Bool, not29.eval (List.ofFn x) = zf 12 f29 x := by
  intro x
  obtain ⟨M, hM, rfl⟩ := dec_surj x
  have := not29_chk M hM
  simp only [zf, ext_dec]
  simpa using this

theorem f29_monotone : Monotone (zf 12 f29) := by
  intro x y hxy
  have hz : ∀ i, ext x i = true → ext y i = true := by
    intro i hi
    unfold ext at hi ⊢
    by_cases h : i < 12
    · simp only [h, ↓reduceDIte] at hi ⊢
      exact (Bool.le_iff_imp.1 (hxy ⟨i, h⟩)) hi
    · simp [h] at hi
  refine Bool.le_iff_imp.2 (gadZ_mono 7 5 ?_)
  intro i hi
  split_ifs at hi ⊢ <;> exact hz _ hi

theorem not29_fanInTwo : FanInTwo not29 := by
  intro g hg
  simp only [not29, g1, g2, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem not29_one_not : (not29.gates.filter (fun g => g.op.eval [true] = false)).length = 1 := by
  decide

theorem saving29 (hG : LB 8 (zf 8 g53) 12) : ∃ (s : ℕ) (f : (Fin 12 → Bool) → Bool), Monotone f ∧
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧
      ∀ x : Fin 12 → Bool, C.eval (List.ofFn x) = f x) ∧
    ¬ (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 12 → Bool, C.eval (List.ofFn x) = f x) := by
  refine ⟨16, zf 12 f29, f29_monotone, ⟨not29, not29_fanInTwo, by decide, not29_one_not,
    not29_computes⟩, ?_⟩
  rintro ⟨C, hC, hs, hev⟩
  have := f29_lb hG C hC hev
  omega

def LBI (m : ℕ) (L U : (Fin m → Bool) → Bool) (a : ℕ) : Prop :=
  ∀ h : (Fin m → Bool) → Bool, (∀ x, L x = true → h x = true) → (∀ x, h x = true → U x = true) →
    LB m h a

def LBZ (n : ℕ) (Φ Ψ : (ℕ → Bool) → Bool) (a : ℕ) : Prop := LBI n (zf n Φ) (zf n Ψ) a

theorem lbz0 (n : ℕ) (Φ Ψ : (ℕ → Bool) → Bool) : LBZ n Φ Ψ 0 := fun h _ _ => lb0 h

theorem lbzW {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {a b : ℕ} (h : LBZ n Φ Ψ a) (hb : b ≤ a) : LBZ n Φ Ψ b :=
  fun g hL hU => lbW (h g hL hU) hb

theorem lbz_of_lb {n : ℕ} (Φ : (ℕ → Bool) → Bool) (a : ℕ) (h : LB n (zf n Φ) a) : LBZ n Φ Φ a := by
  intro g hL hU
  refine LB_congr (fun x => ?_) h
  cases hx : zf n Φ x
  · cases hg : g x
    · rfl
    · have := hU x hg; rw [hx] at this; cases this
  · exact (hL x hx).symm

theorem lbzZ {n : ℕ} (Φ Ψ Φ' Ψ' : (ℕ → Bool) → Bool) (a : ℕ) (hlb : LBZ n Φ' Ψ' a)
    (h1 : allBelow (2 ^ n) (fun M => Φ' (bz n M) == Φ (bz n M)) = true)
    (h2 : allBelow (2 ^ n) (fun M => Ψ' (bz n M) == Ψ (bz n M)) = true) : LBZ n Φ Ψ a := by
  intro g hL hU
  have e1 := zf_eq_of_check Φ' Φ h1
  have e2 := zf_eq_of_check Ψ' Ψ h2
  exact hlb g (fun x hx => hL x (by rw [← e1]; exact hx)) (fun x hx => by rw [e2]; exact hU x hx)

theorem f_nonConst {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin n → Bool) → Bool}
    (hL : ∀ x, zf n Φ x = true → g x = true) (hU : ∀ x, g x = true → zf n Ψ x = true) (M1 M2 : ℕ)
    (h1 : Φ (bz n M1) = true) (h2 : Ψ (bz n M2) = false) : NonConst g := by
  refine ⟨dec n M1, dec n M2, ?_⟩
  have a1 : g (dec n M1) = true := hL _ (by simpa only [zf, ext_dec] using h1)
  have a2 : g (dec n M2) = false := by
    cases hc : g (dec n M2)
    · rfl
    · have := hU _ hc; simp only [zf, ext_dec] at this; rw [h2] at this; cases this
  rw [a1, a2]; simp

def npChk (Φ Ψ : (ℕ → Bool) → Bool) (n : ℕ) (i M : ℕ) : Bool :=
  (Φ (bz n M) && !M.testBit i) || (!Ψ (bz n M) && M.testBit i)

theorem f_nonProj {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin n → Bool) → Bool}
    (hL : ∀ x, zf n Φ x = true → g x = true) (hU : ∀ x, g x = true → zf n Ψ x = true) (W : ℕ → ℕ)
    (h : ∀ i : Fin n, npChk Φ Ψ n i (W i) = true) : NonProj g := by
  intro i
  refine ⟨dec n (W i), ?_⟩
  have hi := h i
  simp only [npChk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : g (dec n (W i)) = true := hL _ (by simpa only [zf, ext_dec] using h1)
    rw [this]; simp [dec, h2]
  · have : g (dec n (W i)) = false := by
      cases hc : g (dec n (W i))
      · rfl
      · have := hU _ hc; simp only [zf, ext_dec] at this; rw [h1] at this; cases this
    rw [this]; simp [dec, h2]

theorem restr_in {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin (n + 1) → Bool) → Bool}
    (hL : ∀ x, zf (n + 1) Φ x = true → g x = true) (hU : ∀ x, g x = true → zf (n + 1) Ψ x = true)
    (k : Fin (n + 1)) (c : Bool) :
    (∀ x, zf n (fun z => Φ (insZ k c z)) x = true → restr g k c x = true) ∧
    (∀ x, restr g k c x = true → zf n (fun z => Ψ (insZ k c z)) x = true) := by
  refine ⟨fun x hx => hL _ ?_, fun x hx => ?_⟩
  · simpa only [zf, ext_insertNth] using hx
  · have := hU _ hx; simpa only [zf, ext_insertNth] using this

theorem f_rnc {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin (n + 1) → Bool) → Bool}
    (hL : ∀ x, zf (n + 1) Φ x = true → g x = true) (hU : ∀ x, g x = true → zf (n + 1) Ψ x = true)
    (k : Fin (n + 1)) (c : Bool) (M3 M4 : ℕ) (h3 : Φ (insZ k c (bz n M3)) = true)
    (h4 : Ψ (insZ k c (bz n M4)) = false) : NonConst (restr g k c) :=
  f_nonConst (restr_in hL hU k c).1 (restr_in hL hU k c).2 M3 M4 h3 h4

theorem f_dep {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin (n + 1) → Bool) → Bool}
    (hL : ∀ x, zf (n + 1) Φ x = true → g x = true) (hU : ∀ x, g x = true → zf (n + 1) Ψ x = true)
    (k : Fin (n + 1)) (M : ℕ) (h1 : Φ (insZ k true (bz n M)) = true)
    (h0 : Ψ (insZ k false (bz n M)) = false) : restr g k false ≠ restr g k true := by
  intro he
  have := congrFun he (dec n M)
  have a1 := (restr_in hL hU k true).1 (dec n M) (by simpa only [zf, ext_dec] using h1)
  have a0 : restr g k false (dec n M) = false := by
    cases hc : restr g k false (dec n M)
    · rfl
    · have := (restr_in hL hU k false).2 _ hc; simp only [zf, ext_dec] at this; rw [h0] at this; cases this
  rw [a0, a1] at this; cases this

def fdChk (Φ Ψ : (ℕ → Bool) → Bool) (n w : ℕ) (d : Bool) (k M : ℕ) : Bool :=
  (M.testBit w == d) && ((Φ (bz n M) && !Ψ (bz n (M ^^^ 2 ^ k))) || (Φ (bz n (M ^^^ 2 ^ k)) && !Ψ (bz n M)))

theorem f_depFix {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {g : (Fin n → Bool) → Bool}
    (hL : ∀ x, zf n Φ x = true → g x = true) (hU : ∀ x, g x = true → zf n Ψ x = true)
    (w k : Fin n) (d : Bool) (M : ℕ) (h : fdChk Φ Ψ n w d k M = true) : DepFix g w d k := by
  simp only [fdChk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨dec n M, h.1, ?_⟩
  rw [upd_dec]
  have up : ∀ M', Φ (bz n M') = true → g (dec n M') = true :=
    fun M' h' => hL _ (by simpa only [zf, ext_dec] using h')
  have dn : ∀ M', Ψ (bz n M') = false → g (dec n M') = false := by
    intro M' h'
    cases hc : g (dec n M')
    · rfl
    · have := hU _ hc; simp only [zf, ext_dec] at this; rw [h'] at this; cases this
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [up _ h1, dn _ h2]; simp
  · rw [up _ h1, dn _ h2]; simp

theorem elimIZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LBZ n (fun z => Φ (insZ k c z)) (fun z => Ψ (insZ k c z)) a) (M1 M2 : ℕ)
    (h1 : Φ (bz (n + 1) M1) = true) (h2 : Ψ (bz (n + 1) M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), npChk Φ Ψ (n + 1) i (W i) = true) (M3 M4 : ℕ)
    (h3 : Φ (insZ k c (bz n M3)) = true) (h4 : Ψ (insZ k c (bz n M4)) = false) (M5 : ℕ)
    (h5 : Φ (insZ k true (bz n M5)) = true) (h6 : Ψ (insZ k false (bz n M5)) = false) :
    LBZ (n + 1) Φ Ψ (a + 1) := by
  intro g hL hU
  exact elim g k c a (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp) (f_rnc hL hU k c M3 M4 h3 h4)
    (f_dep hL hU k M5 h5 h6) (hlb _ (restr_in hL hU k c).1 (restr_in hL hU k c).2)

theorem ruleRIZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (a : ℕ)
    (l0 : LBZ n (fun z => Φ (insZ k false z)) (fun z => Ψ (insZ k false z)) a)
    (l1 : LBZ n (fun z => Φ (insZ k true z)) (fun z => Ψ (insZ k true z)) a) (M1 M2 : ℕ)
    (h1 : Φ (bz (n + 1) M1) = true) (h2 : Ψ (bz (n + 1) M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), npChk Φ Ψ (n + 1) i (W i) = true) (M3 M4 M6 M7 : ℕ)
    (h3 : Φ (insZ k false (bz n M3)) = true) (h4 : Ψ (insZ k false (bz n M4)) = false)
    (h6 : Φ (insZ k true (bz n M6)) = true) (h7 : Ψ (insZ k true (bz n M7)) = false) (M5 : ℕ)
    (h5 : Φ (insZ k true (bz n M5)) = true) (h8 : Ψ (insZ k false (bz n M5)) = false) :
    LBZ (n + 1) Φ Ψ (a + 2) := by
  intro g hL hU
  exact ruleRm g k a (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp)
    (f_rnc hL hU k false M3 M4 h3 h4) (f_rnc hL hU k true M6 M7 h6 h7) (f_dep hL hU k M5 h5 h8)
    (l0 _ (restr_in hL hU k false).1 (restr_in hL hU k false).2)
    (l1 _ (restr_in hL hU k true).1 (restr_in hL hU k true).2)

theorem restrIZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LBZ n (fun z => Φ (insZ k c z)) (fun z => Ψ (insZ k c z)) a) (M1 M2 : ℕ)
    (h1 : Φ (bz (n + 1) M1) = true) (h2 : Ψ (bz (n + 1) M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), npChk Φ Ψ (n + 1) i (W i) = true) (M3 M4 : ℕ)
    (h3 : Φ (insZ k c (bz n M3)) = true) (h4 : Ψ (insZ k c (bz n M4)) = false) :
    LBZ (n + 1) Φ Ψ a := by
  intro g hL hU C hCm hCev
  obtain ⟨D, hcl, hev, hDm, hDs⟩ :=
    min_clean (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp) ⟨C, hCm, le_rfl, hCev⟩
  obtain ⟨C', -, hev', hsz', -, hm'⟩ :=
    restrict_remove n _ D hcl hev k c (f_rnc hL hU k c M3 M4 h3 h4) ∅ (by simp)
  have := hlb _ (restr_in hL hU k c).1 (restr_in hL hU k c).2 C' (hm' hDm) hev'
  simp only [Finset.card_empty, Nat.add_zero] at hsz'
  omega

def tChkI {N : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (S c : Fin N → Bool) (k : Fin N) (M : ℕ) : Bool :=
  (List.finRange N).all (fun j => S j || (M.testBit j == !c k)) &&
    ((Φ (bz N M) && !Ψ (bz N (M ^^^ 2 ^ (k : ℕ)))) || (Φ (bz N (M ^^^ 2 ^ (k : ℕ))) && !Ψ (bz N M)))

theorem slockIZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (t : ℕ) (S c : Fin (n + 1) → Bool)
    (hlb : LBZ (n + 1) Φ Ψ (t + 1))
    (hs : ∀ k : Fin (n + 1), S k = true →
      LBZ n (fun z => Φ (insZ k (c k) z)) (fun z => Ψ (insZ k (c k) z)) t)
    (N3 N4 : Fin (n + 1) → ℕ)
    (hnc3 : ∀ k : Fin (n + 1), S k = true → Φ (insZ k (c k) (bz n (N3 k))) = true)
    (hnc4 : ∀ k : Fin (n + 1), S k = true → Ψ (insZ k (c k) (bz n (N4 k))) = false)
    (M1 M2 : ℕ) (h1 : Φ (bz (n + 1) M1) = true) (h2 : Ψ (bz (n + 1) M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), npChk Φ Ψ (n + 1) i (W i) = true)
    (WT : ℕ → ℕ) (hT : ∀ k : Fin (n + 1), S k = true → tChkI Φ Ψ S c k (WT k) = true)
    (k0 : Fin (n + 1)) (hk0 : S k0 = true) (W1 W2 : ℕ → ℕ → ℕ)
    (hf : ∀ u v : Fin (n + 1), S u = true → S v = true → u < v → c u = c v →
      fdChk Φ Ψ (n + 1) u (!c v) v (W1 u v) = true ∨ fdChk Φ Ψ (n + 1) v (!c v) u (W2 u v) = true) :
    LBZ (n + 1) Φ Ψ (t + 2) := by
  intro g hL hU
  refine slock g t (fun k => S k = true) c (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp)
    (hlb g hL hU) (fun k hk => ⟨f_rnc hL hU k (c k) (N3 k) (N4 k) (hnc3 k hk) (hnc4 k hk),
      hs k hk _ (restr_in hL hU k (c k)).1 (restr_in hL hU k (c k)).2⟩) ?_ ⟨k0, hk0⟩ ?_
  · intro k hk
    have h := hT k hk
    simp only [tChkI, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at h
    refine ⟨dec (n + 1) (WT k), ?_, ?_⟩
    · intro j hj
      rcases h.1 j with h1 | h1
      · exact absurd h1 hj
      · exact h1
    · rw [upd_dec]
      have up : ∀ M', Φ (bz (n + 1) M') = true → g (dec (n + 1) M') = true :=
        fun M' h' => hL _ (by simpa only [zf, ext_dec] using h')
      have dn : ∀ M', Ψ (bz (n + 1) M') = false → g (dec (n + 1) M') = false := by
        intro M' h'
        cases hc : g (dec (n + 1) M')
        · rfl
        · have := hU _ hc; simp only [zf, ext_dec] at this; rw [h'] at this; cases this
      rcases h.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [up _ a1, dn _ a2]; simp
      · rw [up _ a1, dn _ a2]; simp
  · intro u v hu hv huv hc
    rcases hf u v hu hv huv hc with h | h
    · exact Or.inl (f_depFix hL hU u v _ _ h)
    · exact Or.inr (f_depFix hL hU v u _ _ h)

def stepW (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_foldl (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

def tailC (D : Circuit) : Circuit := ⟨D.gates.tail, D.output⟩

theorem tailC_size (D : Circuit) : (tailC D).size = D.size - 1 := by
  simp [tailC, Circuit.size]

theorem tailC_mono {D : Circuit} (h : Monotone2 D) : Monotone2 (tailC D) :=
  fun g hg => h g (List.mem_of_mem_tail hg)

def LeL (l l' : List Bool) : Prop := l.length = l'.length ∧ ∀ i, l.getD i false = true → l'.getD i false = true

theorem getD_stepW_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (stepW w g).getD i false = w.getD i false := by
  unfold stepW; exact List.getD_append _ _ _ _ h

theorem getD_stepW_eq (w : List Bool) (g : Gate) :
    (stepW w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold stepW
  simp [List.getD_eq_getElem?_getD]

theorem getD_stepW_gt (w : List Bool) (g : Gate) (i : ℕ) (h : w.length < i) :
    (stepW w g).getD i false = false := by
  unfold stepW
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl

theorem stepW_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (l l' : List Bool)
    (h : LeL l l') : LeL (stepW l g) (stepW l' g) := by
  refine ⟨by simp [stepW, h.1], fun i hi => ?_⟩
  rcases lt_trichotomy i l.length with hlt | heq | hgt
  · rw [getD_stepW_lt _ _ _ hlt] at hi
    rw [getD_stepW_lt _ _ _ (h.1 ▸ hlt)]
    exact h.2 i hi
  · subst heq
    rw [getD_stepW_eq] at hi
    rw [h.1, getD_stepW_eq]
    rcases hg with hop | hop <;> rw [hop] at hi ⊢ <;> simp only [GateOp.eval] at hi ⊢
    · simp only [List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hi ⊢
      exact fun a ha => h.2 a (hi a ha)
    · simp only [List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hi ⊢
      obtain ⟨a, ha, hv⟩ := hi
      exact ⟨a, ha, h.2 a hv⟩
  · rw [getD_stepW_gt _ _ _ hgt] at hi; cases hi

theorem foldl_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ l l' : List Bool, LeL l l' → LeL (gs.foldl stepW l) (gs.foldl stepW l') := by
  induction gs with
  | nil => intro l l' h; exact h
  | cons g gs ih =>
    intro l l' h
    simp only [List.foldl_cons]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _
      (stepW_mono g (hgs g List.mem_cons_self) l l' h)

theorem eval_mono {C : Circuit} (hC : Monotone2 C) {m : ℕ} (y y' : Fin m → Bool)
    (hy : ∀ i, y i = true → y' i = true) (h : C.eval (List.ofFn y) = true) : C.eval (List.ofFn y') = true := by
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hC g hg).1
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hl : LeL (List.ofFn y) (List.ofFn y') := by
    refine ⟨by simp, fun i hi => ?_⟩
    rw [s1_getD_ofFn] at hi ⊢
    split_ifs at hi ⊢ with hm
    exact hy _ hi
  unfold Circuit.eval at h ⊢
  rw [wires_foldl] at h ⊢
  exact (foldl_mono C.gates hops _ _ hl).2 _ h

def EqEx (a : ℕ) (l l' : List Bool) : Prop :=
  l.length = l'.length ∧ ∀ i, i ≠ a → l.getD i false = l'.getD i false

theorem foldl_indep (a : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, a ∉ g.inputs) :
    ∀ l l' : List Bool, EqEx a l l' → EqEx a (gs.foldl stepW l) (gs.foldl stepW l') := by
  induction gs with
  | nil => intro l l' h; exact h
  | cons g gs ih =>
    intro l l' h
    simp only [List.foldl_cons]
    refine ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _ ⟨by simp [stepW, h.1], fun i hi => ?_⟩
    rcases lt_trichotomy i l.length with hlt | heq | hgt
    · rw [getD_stepW_lt _ _ _ hlt, getD_stepW_lt _ _ _ (h.1 ▸ hlt)]
      exact h.2 i hi
    · subst heq
      rw [getD_stepW_eq, h.1, getD_stepW_eq]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact h.2 j (fun e => hgs g List.mem_cons_self (e ▸ hj))
    · rw [getD_stepW_gt _ _ _ hgt, getD_stepW_gt _ _ _ (h.1 ▸ hgt)]

theorem eval_indep {C : Circuit} {m : ℕ} (a : Fin m) (hC : ∀ g ∈ C.gates, (a : ℕ) ∉ g.inputs)
    (hout : C.output ≠ a) (y y' : Fin m → Bool) (hy : ∀ i, i ≠ a → y i = y' i) :
    C.eval (List.ofFn y) = C.eval (List.ofFn y') := by
  have hl : EqEx a (List.ofFn y) (List.ofFn y') := by
    refine ⟨by simp, fun i hi => ?_⟩
    rw [s1_getD_ofFn, s1_getD_ofFn]
    split_ifs with hm
    · exact hy _ (fun e => hi (by rw [← e]))
    · rfl
  unfold Circuit.eval
  rw [wires_foldl, wires_foldl]
  exact (foldl_indep a C.gates hC _ _ hl).2 _ hout

theorem tail_eval {D : Circuit} {g0 : Gate} {rest : List Gate} (hD : D.gates = g0 :: rest) {n : ℕ}
    (y : Fin (n + 2) → Bool)
    (hy : y (Fin.last (n + 1)) = g0.op.eval (g0.inputs.map fun i => (List.ofFn fun j : Fin (n + 1) =>
      y j.castSucc).getD i false)) :
    (tailC D).eval (List.ofFn y) = D.eval (List.ofFn fun j : Fin (n + 1) => y j.castSucc) := by
  unfold Circuit.eval
  rw [wires_foldl, wires_foldl, hD, List.foldl_cons]
  simp only [tailC, hD, List.tail_cons]
  congr 2
  rw [List.ofFn_succ', List.concat_eq_append, hy]
  rfl

theorem gate0_shape {m : ℕ} {D : Circuit} (hcl : Clean m D) (hDm : Monotone2 D) :
    ∃ g0 rest a b, D.gates = g0 :: rest ∧ g0.inputs = [a, b] ∧ a < b ∧ b < m ∧
      (g0.op = GateOp.and ∨ g0.op = GateOp.or) := by
  obtain ⟨g0, rest, hD⟩ : ∃ g0 rest, D.gates = g0 :: rest := by
    have h := hcl.1
    unfold Circuit.size at h
    cases hD : D.gates with
    | nil => rw [hD] at h; simp at h
    | cons g0 rest => exact ⟨g0, rest, rfl⟩
  have hg0 : D.gates[0]? = some g0 := by rw [hD]; rfl
  rcases hcl.2.2.1 0 g0 hg0 with ⟨hn, -⟩ | ⟨hop, a, b, hin, hab, hb⟩
  · rcases op_of_mono hDm hg0 with h | h <;> rw [h] at hn <;> cases hn
  · exact ⟨g0, rest, a, b, hD, hin, hab, by simpa using hb, hop⟩

def Other (D : Circuit) (i : ℕ) : Prop := ∃ q g, q ≠ 0 ∧ D.gates[q]? = some g ∧ i ∈ g.inputs

theorem no_absorb {n : ℕ} {D : Circuit} (hcl : Clean (n + 1) D) (hDm : Monotone2 D) {g0 : Gate}
    (hg0 : D.gates[0]? = some g0) {a b : ℕ} (hin : g0.inputs = [a, b]) (hb : b < n + 1) (i : ℕ)
    (hi : i = a ∨ i = b) {q : ℕ} {g : Gate} (hg : D.gates[q]? = some g) (hq : q ≠ 0)
    (h1 : i ∈ g.inputs) (h2 : n + 1 ∈ g.inputs) : False := by
  have hia : i < n + 1 := by
    have := (hcl.2.2.1 0 g0 hg0)
    rcases hi with rfl | rfl
    · rcases this with ⟨-, a', h, -⟩ | ⟨-, a', b', h1', h2', h3'⟩
      · rw [hin] at h; cases h
      · rw [hin] at h1'; injection h1' with e1 e2; injection e2 with e2; omega
    · exact hb
  have hwi : ∀ x : Fin (n + 1) → Bool, wv D x i = x ⟨i, hia⟩ := fun x => s3_wv_input D x i hia

  have hv0 : (g0.op = GateOp.and ∧ ∀ x : Fin (n + 1) → Bool, wv D x (n + 1) = (wv D x a && wv D x b)) ∨
      (g0.op = GateOp.or ∧ ∀ x : Fin (n + 1) → Bool, wv D x (n + 1) = (wv D x a || wv D x b)) := by
    rcases s3_clean_gate hcl hg0 with ⟨hop, -⟩ | ⟨hop, a', b', hin', hv⟩ | ⟨hop, a', b', hin', hv⟩
    · rcases op_of_mono hDm hg0 with h | h <;> rw [h] at hop <;> cases hop
    · rw [hin] at hin'; injection hin' with e1 e2; injection e2 with e2; subst e1; subst e2
      exact Or.inl ⟨hop, hv⟩
    · rw [hin] at hin'; injection hin' with e1 e2; injection e2 with e2; subst e1; subst e2
      exact Or.inr ⟨hop, hv⟩

  have hgin : g.inputs = [i, n + 1] := by
    rcases hcl.2.2.1 q g hg with ⟨hn, -⟩ | ⟨-, p, r, hpr, hp, hr⟩
    · rcases op_of_mono hDm hg with h | h <;> rw [h] at hn <;> cases hn
    · rw [hpr] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rw [hpr]
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> first | omega | (subst h2; rfl)
  have hqs : q < D.size := s3_lt_of_getElem_some hg
  have hlti : i < n + 1 + q := by omega
  have hlt0 : n + 1 < n + 1 + q := by omega
  have hab : ∀ x : Fin (n + 1) → Bool, (i = a ∨ i = b) → True := fun _ _ => trivial
  rcases s3_clean_gate hcl hg with ⟨hop, -⟩ | ⟨hop, p, r, hin', hv⟩ | ⟨hop, p, r, hin', hv⟩
  · rcases op_of_mono hDm hg with h | h <;> rw [h] at hop <;> cases hop
  · rw [hgin] at hin'; injection hin' with e1 e2; injection e2 with e2; subst e1; subst e2
    rcases hv0 with ⟨h0, hv0⟩ | ⟨h0, hv0⟩
    · apply hcl.2.2.2.2.2 q hqs (n + 1) hlt0
      intro x; rw [hv x, hv0 x]
      rcases hi with rfl | rfl <;> cases wv D x i <;> simp
    · apply hcl.2.2.2.2.2 q hqs i hlti
      intro x; rw [hv x, hv0 x]
      rcases hi with rfl | rfl <;> cases wv D x i <;> simp
  · rw [hgin] at hin'; injection hin' with e1 e2; injection e2 with e2; subst e1; subst e2
    rcases hv0 with ⟨h0, hv0⟩ | ⟨h0, hv0⟩
    · apply hcl.2.2.2.2.2 q hqs i hlti
      intro x; rw [hv x, hv0 x]
      rcases hi with rfl | rfl <;> cases wv D x i <;> simp
    · apply hcl.2.2.2.2.2 q hqs (n + 1) hlt0
      intro x; rw [hv x, hv0 x]
      rcases hi with rfl | rfl <;> cases wv D x i <;> simp

theorem killD {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) (hDm : Monotone2 D) {g0 : Gate} (hg0 : D.gates[0]? = some g0)
    {a b : ℕ} (hin : g0.inputs = [a, b]) (hb : b < n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) = a ∨ (i : ℕ) = b)
    (d : Bool) (hctl : (g0.op = GateOp.or → d = true) ∧ (g0.op = GateOp.and → d = false))
    (hnc : NonConst (restr f i d)) (fi : Bool) (hfi : fi = true → Other D i) :
    ∃ C' : Circuit, Monotone2 C' ∧ Computes n C' (restr f i d) ∧ C'.size + 2 + fi.toNat ≤ D.size := by
  have hiin : (i : ℕ) ∈ g0.inputs := by rw [hin]; rcases hi with h | h <;> simp [h]
  have hconst : ConstW n D i d (n + 1 + 0) :=
    s3_kill hcl hg0 hiin (fun x => s3_constk_val D i d x) hctl
  obtain ⟨q2, g2, hq2, hg2, hr2⟩ :=
    s3_succ n f D hcl hev i d hnc 0 (by have := hcl.1; omega) hconst
  have rc0 : RC n D i d 0 := s3_rc hg0 hiin (s2_constW_k n D i d)
  have rc2 : RC n D i d q2 := s3_rc hg2 hr2 hconst
  cases fi with
  | false =>
    obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev i d hnc {0, q2} (by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact rc0
      · exact rc2)
    refine ⟨C', hm' hDm, hev', ?_⟩
    rw [Finset.card_pair (by omega)] at hsz'
    simp; omega
  | true =>
    obtain ⟨q3, g3, hq3, hg3, hr3⟩ := hfi rfl
    have h23 : q3 ≠ q2 := by
      intro e; subst e
      rw [hg2] at hg3; cases hg3
      exact no_absorb hcl hDm hg0 hin hb i hi hg2 hq3 hr3 (by simpa using hr2)
    have rc3 : RC n D i d q3 := s3_rc hg3 hr3 (s2_constW_k n D i d)
    obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev i d hnc {0, q2, q3} (by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact rc0
      · exact rc2
      · exact rc3)
    refine ⟨C', hm' hDm, hev', ?_⟩
    have hc : ({0, q2, q3} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (Ne.symm h23)]
    rw [hc] at hsz'
    simp; omega

theorem killP {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {D : Circuit} (hcl : Clean (n + 1) D)
    (hev : Computes (n + 1) D f) (hDm : Monotone2 D) {g0 : Gate} (hg0 : D.gates[0]? = some g0)
    {a b : ℕ} (hin : g0.inputs = [a, b]) (i : Fin (n + 1)) (hi : (i : ℕ) = a ∨ (i : ℕ) = b)
    (c : Bool) (hnc : NonConst (restr f i c)) (fi : Bool) (hfi : fi = true → Other D i) :
    ∃ C' : Circuit, Monotone2 C' ∧ Computes n C' (restr f i c) ∧ C'.size + 1 + fi.toNat ≤ D.size := by
  have hiin : (i : ℕ) ∈ g0.inputs := by rw [hin]; rcases hi with h | h <;> simp [h]
  have rc0 : RC n D i c 0 := s3_rc hg0 hiin (s2_constW_k n D i c)
  cases fi with
  | false =>
    obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev i c hnc {0} (by simpa using rc0)
    refine ⟨C', hm' hDm, hev', ?_⟩
    simp at hsz' ⊢; omega
  | true =>
    obtain ⟨q3, g3, hq3, hg3, hr3⟩ := hfi rfl
    have rc3 : RC n D i c q3 := s3_rc hg3 hr3 (s2_constW_k n D i c)
    obtain ⟨C', -, hev', hsz', -, hm'⟩ := restrict_remove n f D hcl hev i c hnc {0, q3} (by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact rc0
      · exact rc3)
    refine ⟨C', hm' hDm, hev', ?_⟩
    rw [Finset.card_pair (Ne.symm hq3)] at hsz'
    simp; omega

def updZ (z : ℕ → Bool) (i : ℕ) (v : Bool) : ℕ → Bool := fun j => if j = i then v else z j

def cutZ (N : ℕ) (z : ℕ → Bool) : ℕ → Bool := fun j => if j < N then z j else false

def lmZ (Φ : (ℕ → Bool) → Bool) (n a b : ℕ) (o : Bool) (z : ℕ → Bool) : Bool :=
  if z (n + 1) then Φ (cutZ (n + 1) z)
  else if o then (Φ (cutZ (n + 1) (updZ z a false)) || Φ (cutZ (n + 1) (updZ z b false)))
  else Φ (cutZ (n + 1) (updZ (updZ z a false) b false))

def umZ (Ψ : (ℕ → Bool) → Bool) (n a b : ℕ) (o : Bool) (z : ℕ → Bool) : Bool :=
  if z (n + 1) then
    (if o then Ψ (cutZ (n + 1) (updZ (updZ z a true) b true))
     else (Ψ (cutZ (n + 1) (updZ z a true)) && Ψ (cutZ (n + 1) (updZ z b true))))
  else Ψ (cutZ (n + 1) z)

def mlZ (Φ : (ℕ → Bool) → Bool) (n a b : ℕ) (o fa fb : Bool) (z : ℕ → Bool) : Bool :=
  if fa = false then (lmZ Φ n a b o (updZ z a false) || lmZ Φ n a b o (updZ z a true))
  else if fb = false then (lmZ Φ n a b o (updZ z b false) || lmZ Φ n a b o (updZ z b true))
  else lmZ Φ n a b o z

def muZ (Ψ : (ℕ → Bool) → Bool) (n a b : ℕ) (o fa fb : Bool) (z : ℕ → Bool) : Bool :=
  if fa = false then (umZ Ψ n a b o (updZ z a false) && umZ Ψ n a b o (updZ z a true))
  else if fb = false then (umZ Ψ n a b o (updZ z b false) && umZ Ψ n a b o (updZ z b true))
  else umZ Ψ n a b o z

def snocB {n : ℕ} (x : Fin (n + 1) → Bool) (v : Bool) : Fin (n + 2) → Bool :=
  fun j => if h : (j : ℕ) < n + 1 then x ⟨j, h⟩ else v

def initB {n : ℕ} (y : Fin (n + 2) → Bool) : Fin (n + 1) → Bool := fun j => y j.castSucc

theorem initB_snocB {n : ℕ} (x : Fin (n + 1) → Bool) (v : Bool) : initB (snocB x v) = x := by
  funext j; simp [initB, snocB, j.isLt]

theorem ofFn_snocB {n : ℕ} (x : Fin (n + 1) → Bool) (v : Bool) :
    List.ofFn (snocB x v) = List.ofFn x ++ [v] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1; funext j; simp [snocB, j.isLt]
  · simp [snocB, Fin.last]

theorem ext_last {n : ℕ} (y : Fin (n + 2) → Bool) : ext y (n + 1) = y (Fin.last (n + 1)) := by
  simp [ext, Fin.last]

theorem cut_ext {n : ℕ} (y : Fin (n + 2) → Bool) : cutZ (n + 1) (ext y) = ext (initB y) := by
  funext j
  simp only [cutZ, ext, initB]
  by_cases h : j < n + 1
  · simp [h, show j < n + 2 by omega]
  · simp [h]

theorem cut_upd (N : ℕ) (z : ℕ → Bool) (a : ℕ) (ha : a < N) (v : Bool) :
    cutZ N (updZ z a v) = updZ (cutZ N z) a v := by
  funext j; simp only [cutZ, updZ]; by_cases h : j = a
  · subst h; simp [ha]
  · simp [h]

theorem upd_ext {m : ℕ} (x : Fin m → Bool) (a : Fin m) (v : Bool) :
    updZ (ext x) a v = ext (Function.update x a v) := by
  funext j
  simp only [updZ, ext]
  by_cases h : j = (a : ℕ)
  · subst h; simp [a.isLt]
  · by_cases hj : j < m
    · simp only [h, ↓reduceIte, hj, ↓reduceDIte]
      rw [Function.update_of_ne (fun e => h (by rw [← e]))]
    · simp [h, hj]

section memb

variable {n : ℕ} (F : (Fin (n + 2) → Bool) → Bool) (h : (Fin (n + 1) → Bool) → Bool)
  (Φ Ψ : (ℕ → Bool) → Bool) (a b : Fin (n + 1)) (o : Bool)

def gvB (a b : Fin (n + 1)) (o : Bool) (x : Fin (n + 1) → Bool) : Bool := if o then (x a && x b) else (x a || x b)

theorem le_snocB (F : (Fin (n + 2) → Bool) → Bool)
    (hFm : ∀ y y', (∀ i, y i = true → y' i = true) → F y = true → F y' = true)
    (x : Fin (n + 1) → Bool) (v : Bool) (y : Fin (n + 2) → Bool)
    (hx : ∀ j, x j = true → initB y j = true) (hv : v = true → y (Fin.last (n + 1)) = true)
    (h1 : F (snocB x v) = true) : F y = true := by
  refine hFm _ _ (fun i hi => ?_) h1
  simp only [snocB] at hi
  split_ifs at hi with hlt
  · have := hx _ hi; simpa [initB] using this
  · have : i = Fin.last (n + 1) := by ext; simp; omega
    subst this; exact hv hi

theorem lm_mem (hFm : ∀ y y', (∀ i, y i = true → y' i = true) → F y = true → F y' = true)
    (hdiag : ∀ x, F (snocB x (gvB a b o x)) = h x)
    (hL : ∀ x, zf (n + 1) Φ x = true → h x = true) (y : Fin (n + 2) → Bool)
    (hy : lmZ Φ n a b o (ext y) = true) : F y = true := by
  simp only [lmZ, ext_last] at hy
  split_ifs at hy with hl ho
  · rw [cut_ext] at hy
    have := hL _ hy
    rw [← hdiag] at this
    exact le_snocB F hFm _ _ y (fun j hj => hj) (fun _ => hl) this
  · rw [Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · rw [cut_upd _ _ _ a.isLt, cut_ext, upd_ext] at hy
      have := hL _ hy
      rw [← hdiag] at this
      refine le_snocB F hFm _ _ y (fun j hj => ?_) (fun hv => ?_) this
      · by_cases e : j = a
        · subst e; simp at hj
        · rwa [Function.update_of_ne e] at hj
      · simp [gvB, ho] at hv
    · rw [cut_upd _ _ _ b.isLt, cut_ext, upd_ext] at hy
      have := hL _ hy
      rw [← hdiag] at this
      refine le_snocB F hFm _ _ y (fun j hj => ?_) (fun hv => ?_) this
      · by_cases e : j = b
        · subst e; simp at hj
        · rwa [Function.update_of_ne e] at hj
      · simp [gvB, ho] at hv
  · rw [cut_upd _ _ _ b.isLt, cut_upd _ _ _ a.isLt, cut_ext, upd_ext, upd_ext] at hy
    have := hL _ hy
    rw [← hdiag] at this
    refine le_snocB F hFm _ _ y (fun j hj => ?_) (fun hv => ?_) this
    · by_cases e : j = b
      · subst e; simp at hj
      · rw [Function.update_of_ne e] at hj
        by_cases e' : j = a
        · subst e'; simp at hj
        · rwa [Function.update_of_ne e'] at hj
    · simp only [gvB, ho, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · by_cases e : a = b
        · subst e; simp at hv
        · rw [Function.update_of_ne e] at hv; simp at hv
      · simp at hv

theorem ge_snocB (F : (Fin (n + 2) → Bool) → Bool)
    (hFm : ∀ y y', (∀ i, y i = true → y' i = true) → F y = true → F y' = true)
    (x : Fin (n + 1) → Bool) (v : Bool) (y : Fin (n + 2) → Bool)
    (hx : ∀ j, initB y j = true → x j = true) (hv : y (Fin.last (n + 1)) = true → v = true)
    (h1 : F y = true) : F (snocB x v) = true := by
  refine hFm _ _ (fun i hi => ?_) h1
  simp only [snocB]
  split_ifs with hlt
  · exact hx _ (by simpa [initB] using hi)
  · have : i = Fin.last (n + 1) := by ext; simp; omega
    subst this; exact hv hi

theorem um_mem (hFm : ∀ y y', (∀ i, y i = true → y' i = true) → F y = true → F y' = true)
    (hdiag : ∀ x, F (snocB x (gvB a b o x)) = h x)
    (hU : ∀ x, h x = true → zf (n + 1) Ψ x = true) (y : Fin (n + 2) → Bool)
    (hy : F y = true) : umZ Ψ n a b o (ext y) = true := by
  simp only [umZ, ext_last]
  split_ifs with hl ho
  · rw [cut_upd _ _ _ b.isLt, cut_upd _ _ _ a.isLt, cut_ext, upd_ext, upd_ext]
    have := ge_snocB F hFm (Function.update (Function.update (initB y) a true) b true) true y
      (fun j hj => ?_) (fun _ => rfl) hy
    · have e : gvB a b o (Function.update (Function.update (initB y) a true) b true) = true := by
        simp only [gvB, ho, ↓reduceIte, Bool.and_eq_true]
        refine ⟨?_, by simp⟩
        by_cases e : a = b
        · subst e; simp
        · rw [Function.update_of_ne e]; simp
      have h2 : F (snocB (Function.update (Function.update (initB y) a true) b true) (gvB a b o (Function.update (Function.update (initB y) a true) b true))) = true := by
        rw [e]; exact this
      rw [hdiag] at h2
      exact hU _ h2
    · by_cases e : j = b
      · subst e; simp
      · rw [Function.update_of_ne e]
        by_cases e' : j = a
        · subst e'; simp
        · rwa [Function.update_of_ne e']
  · rw [Bool.and_eq_true]
    constructor
    · rw [cut_upd _ _ _ a.isLt, cut_ext, upd_ext]
      have := ge_snocB F hFm (Function.update (initB y) a true) true y
        (fun j hj => by by_cases e : j = a
                        · subst e; simp
                        · rwa [Function.update_of_ne e]) (fun _ => rfl) hy
      have e : gvB a b o (Function.update (initB y) a true) = true := by simp [gvB, ho]
      have h2 : F (snocB (Function.update (initB y) a true) (gvB a b o (Function.update (initB y) a true))) = true := by
        rw [e]; exact this
      rw [hdiag] at h2
      exact hU _ h2
    · rw [cut_upd _ _ _ b.isLt, cut_ext, upd_ext]
      have := ge_snocB F hFm (Function.update (initB y) b true) true y
        (fun j hj => by by_cases e : j = b
                        · subst e; simp
                        · rwa [Function.update_of_ne e]) (fun _ => rfl) hy
      have e : gvB a b o (Function.update (initB y) b true) = true := by simp [gvB, ho]
      have h2 : F (snocB (Function.update (initB y) b true) (gvB a b o (Function.update (initB y) b true))) = true := by
        rw [e]; exact this
      rw [hdiag] at h2
      exact hU _ h2
  · rw [cut_ext]
    have := ge_snocB F hFm (initB y) (gvB a b o (initB y)) y (fun j hj => hj)
      (fun hy' => absurd hy' hl) hy
    rw [hdiag] at this
    exact hU _ this

end memb

def ncOK (Φ Ψ : (ℕ → Bool) → Bool) (n : ℕ) (NC3 NC4 : ℕ → Bool → ℕ) (i : ℕ) (c : Bool) : Bool :=
  Φ (insZ i c (bz n (NC3 i c))) && !Ψ (insZ i c (bz n (NC4 i c)))

def exclChk (Φ Ψ : (ℕ → Bool) → Bool) (n t : ℕ) (Rv NC3 NC4 : ℕ → Bool → ℕ) (FD : ℕ → ℕ → Bool → ℕ)
    (i j : ℕ) (o fi : Bool) : Bool :=
  (ncOK Φ Ψ n NC3 NC4 i (!o) && decide (t + 1 < Rv i (!o) + 2 + fi.toNat)) ||
  (ncOK Φ Ψ n NC3 NC4 i o && decide (t + 1 < Rv i o + 1 + fi.toNat)) ||
  (!fi && fdChk Φ Ψ (n + 1) j (!o) i (FD i j o))

def covChk (Φ Ψ : (ℕ → Bool) → Bool) (n t : ℕ) (Rv NC3 NC4 : ℕ → Bool → ℕ) (FD : ℕ → ℕ → Bool → ℕ)
    (ML : List (ℕ × ℕ × Bool × Bool × Bool)) : Bool :=
  (List.range (n + 1)).all fun b => (List.range b).all fun a =>
    [true, false].all fun o => [true, false].all fun fa => [true, false].all fun fb =>
      exclChk Φ Ψ n t Rv NC3 NC4 FD a b o fa || exclChk Φ Ψ n t Rv NC3 NC4 FD b a o fb ||
        ML.contains (a, b, o, fa, fb)

section main

variable {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool} {t : ℕ} {Rv NC3 NC4 : ℕ → Bool → ℕ} {FD : ℕ → ℕ → Bool → ℕ}

theorem excl_false {g : (Fin (n + 1) → Bool) → Bool}
    (hL : ∀ x, zf (n + 1) Φ x = true → g x = true) (hU : ∀ x, g x = true → zf (n + 1) Ψ x = true)
    (hR : ∀ (i : Fin (n + 1)) (c : Bool),
      LBZ n (fun z => Φ (insZ i c z)) (fun z => Ψ (insZ i c z)) (Rv i c))
    {D : Circuit} (hcl : Clean (n + 1) D) (hev : Computes (n + 1) D g) (hDm : Monotone2 D)
    (hsz : D.size = t + 1) {g0 : Gate} (hg0 : D.gates[0]? = some g0)
    (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or) {a b : ℕ} (hin : g0.inputs = [a, b])
    (i j : Fin (n + 1)) (hij : ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) = b ∧ (j : ℕ) = a)) (hji : j ≠ i)
    (o : Bool) (ho : o = true ↔ g0.op = GateOp.and) (fi : Bool) (hfi : fi = true ↔ Other D i)
    (hx : exclChk Φ Ψ n t Rv NC3 NC4 FD i j o fi = true) : False := by
  have hb : b < n + 1 := by rcases hij with ⟨-, h⟩ | ⟨h, -⟩ <;> rw [← h] <;> exact Fin.isLt _
  have hi : (i : ℕ) = a ∨ (i : ℕ) = b := by rcases hij with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hfi' : fi = true → Other D i := hfi.1
  have hoA : g0.op = GateOp.and → o = true := ho.2
  have hoO : g0.op = GateOp.or → o = false := by
    intro h; cases ho' : o
    · rfl
    · have := ho.1 ho'; rw [h] at this; cases this
  simp only [exclChk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
  rcases hx with (⟨hnc, hlt⟩ | ⟨hnc, hlt⟩) | ⟨hf, hd⟩
  · simp only [ncOK, Bool.and_eq_true, Bool.not_eq_true'] at hnc
    have hctl : (g0.op = GateOp.or → (!o) = true) ∧ (g0.op = GateOp.and → (!o) = false) :=
      ⟨fun h => by rw [hoO h]; rfl, fun h => by rw [hoA h]; rfl⟩
    obtain ⟨C', hm, he, hs⟩ := killD hcl hev hDm hg0 hin hb i hi (!o) hctl
      (f_rnc hL hU i (!o) _ _ hnc.1 hnc.2) fi hfi'
    have := hR i (!o) _ (restr_in hL hU i (!o)).1 (restr_in hL hU i (!o)).2 C' hm he
    omega
  · simp only [ncOK, Bool.and_eq_true, Bool.not_eq_true'] at hnc
    obtain ⟨C', hm, he, hs⟩ := killP hcl hev hDm hg0 hin i hi o
      (f_rnc hL hU i o _ _ hnc.1 hnc.2) fi hfi'
    have := hR i o _ (restr_in hL hU i o).1 (restr_in hL hU i o).2 C' hm he
    omega
  · obtain ⟨x, hxj, hne⟩ := f_depFix hL hU j i (!o) _ hd
    apply hne
    have hnot : ¬ Other D i := by
      intro h; have := hfi.2 h; rw [hf] at this; cases this
    refine gate0_indep hcl hev hg0 hop hin i j hij i.isLt j.isLt (fun e => hji (Fin.ext e))
      (fun q g' hg' hig => by by_contra hq; exact hnot ⟨q, g', hq, hg', hig⟩) x _
      (fun l hl => by rw [Function.update_of_ne (fun e => hl (by rw [e]))]) ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show (⟨(j : ℕ), j.isLt⟩ : Fin (n + 1)) = j from rfl, hxj, hoA h]; rfl
    · rw [show (⟨(j : ℕ), j.isLt⟩ : Fin (n + 1)) = j from rfl, hxj, hoO h]; rfl

end main

theorem mergeIZ {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (t : ℕ) (hlb : LBZ (n + 1) Φ Ψ (t + 1)) (M1 M2 : ℕ)
    (h1 : Φ (bz (n + 1) M1) = true) (h2 : Ψ (bz (n + 1) M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin (n + 1), npChk Φ Ψ (n + 1) i (W i) = true)
    (Rv NC3 NC4 : ℕ → Bool → ℕ) (FD : ℕ → ℕ → Bool → ℕ)
    (hR : ∀ (i : Fin (n + 1)) (c : Bool),
      LBZ n (fun z => Φ (insZ i c z)) (fun z => Ψ (insZ i c z)) (Rv i c))
    (ML : List (ℕ × ℕ × Bool × Bool × Bool))
    (hML : ∀ e ∈ ML, LBZ (n + 2) (mlZ Φ n e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
      (muZ Ψ n e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) (t + 1))
    (hcov : covChk Φ Ψ n t Rv NC3 NC4 FD ML = true) : LBZ (n + 1) Φ Ψ (t + 2) := by
  classical
  intro g hL hU C hCm hCev
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hcl, hev, hDm, hDs⟩ :=
    min_clean (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp) ⟨C, hCm, le_rfl, hCev⟩
  have hDl := hlb g hL hU D hDm hev
  have hsz : D.size = t + 1 := by omega
  obtain ⟨g0, rest, a, b, hD, hin, hab, hb, hop⟩ := gate0_shape hcl hDm
  have hg0 : D.gates[0]? = some g0 := by rw [hD]; rfl
  have ha : a < n + 1 := by omega
  set o : Bool := decide (g0.op = GateOp.and) with ho
  set fa : Bool := decide (Other D a) with hfa
  set fb : Bool := decide (Other D b) with hfb
  have hc := hcov
  simp only [covChk, List.all_eq_true, List.mem_range] at hc
  have hc' := hc b hb a hab o (by cases o <;> simp) fa (by cases fa <;> simp) fb (by cases fb <;> simp)
  simp only [Bool.or_eq_true] at hc'
  rcases hc' with (hx | hx) | hx
  · exact excl_false (Φ := Φ) (Ψ := Ψ) hL hU hR hcl hev hDm hsz hg0 hop hin ⟨a, ha⟩ ⟨b, hb⟩
      (Or.inl ⟨rfl, rfl⟩) (fun e => by simp [Fin.ext_iff] at e; omega) o (by simp [ho]) fa (by simp [hfa]) hx
  · exact excl_false (Φ := Φ) (Ψ := Ψ) hL hU hR hcl hev hDm hsz hg0 hop hin ⟨b, hb⟩ ⟨a, ha⟩
      (Or.inr ⟨rfl, rfl⟩) (fun e => by simp [Fin.ext_iff] at e; omega) o (by simp [ho]) fb (by simp [hfb]) hx
  ·
    have hmem := hML _ (List.contains_iff_mem.1 hx)
    simp only at hmem
    let F : (Fin (n + 2) → Bool) → Bool := fun y => (tailC D).eval (List.ofFn y)
    have hFm : ∀ y y', (∀ i, y i = true → y' i = true) → F y = true → F y' = true :=
      fun y y' hy h => eval_mono (tailC_mono hDm) y y' hy h
    have hdiag : ∀ x, F (snocB x (gvB ⟨a, ha⟩ ⟨b, hb⟩ o x)) = g x := by
      intro x
      show (tailC D).eval _ = _
      rw [tail_eval hD (snocB x _) ?_]
      · rw [show (fun j : Fin (n + 1) => snocB x (gvB ⟨a, ha⟩ ⟨b, hb⟩ o x) j.castSucc) = x from
          initB_snocB x _]
        exact hev x
      · rw [show (fun j : Fin (n + 1) => snocB x (gvB ⟨a, ha⟩ ⟨b, hb⟩ o x) j.castSucc) = x from
          initB_snocB x _, hin]
        simp only [snocB, Fin.val_last, lt_self_iff_false, ↓reduceDIte, gvB, List.map_cons, List.map_nil,
          s1_getD_ofFn, ha, hb]
        rcases hop with h | h <;> simp [ho, h, GateOp.eval]

    have hind : ∀ e : ℕ, (he : e < n + 1) → decide (Other D e) = false → ∀ (y : Fin (n + 2) → Bool) (v : Bool),
        F (Function.update y ⟨e, by omega⟩ v) = F y := by
      intro e he hne y v
      have hno : ¬ Other D e := by simpa using hne
      apply eval_indep (⟨e, by omega⟩ : Fin (n + 2))
      · intro g' hg'
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg'
        intro hr
        apply hno
        refine ⟨q + 1, g', by omega, ?_, hr⟩
        simpa [tailC, hD] using hq
      · show D.output ≠ e
        have := hcl.2.1; omega
      · intro i hi; rw [Function.update_of_ne hi]
    have hsizeT : (tailC D).size = t := by rw [tailC_size]; omega
    have key := hmem F

    have hlow : ∀ y, zf (n + 2) (mlZ Φ n a b o fa fb) y = true → F y = true := by
      intro y hy
      simp only [zf, mlZ] at hy
      have lm := fun y' => lm_mem F g Φ ⟨a, ha⟩ ⟨b, hb⟩ o hFm hdiag hL y'
      split_ifs at hy with hfa' hfb'
      · rw [Bool.or_eq_true] at hy
        rcases hy with hy | hy <;>
        · rw [show a = ((⟨a, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, upd_ext] at hy
          rw [← hind a ha hfa' y _]; exact lm _ hy
      · rw [Bool.or_eq_true] at hy
        rcases hy with hy | hy <;>
        · rw [show b = ((⟨b, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, upd_ext] at hy
          rw [← hind b hb hfb' y _]; exact lm _ hy
      · exact lm y hy
    have hupp : ∀ y, F y = true → zf (n + 2) (muZ Ψ n a b o fa fb) y = true := by
      intro y hy
      simp only [zf, muZ]
      have um := fun y' => um_mem F g Ψ ⟨a, ha⟩ ⟨b, hb⟩ o hFm hdiag hU y'
      split_ifs with hfa' hfb'
      · rw [Bool.and_eq_true]
        constructor <;>
        · rw [show a = ((⟨a, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, upd_ext]
          exact um _ (by rw [hind a ha hfa' y _]; exact hy)
      · rw [Bool.and_eq_true]
        constructor <;>
        · rw [show b = ((⟨b, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, upd_ext]
          exact um _ (by rw [hind b hb hfb' y _]; exact hy)
      · exact um y hy
    have := key hlow hupp (tailC D) (tailC_mono hDm) (fun y => rfl)
    omega

theorem lbzE {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (a M : ℕ) (h1 : Φ (bz n M) = true)
    (h2 : Ψ (bz n M) = false) : LBZ n Φ Ψ a := by
  intro g hL hU
  have := hU _ (hL (dec n M) (by simpa only [zf, ext_dec] using h1))
  simp only [zf, ext_dec, h2] at this
  cases this

theorem lbz1 {n : ℕ} (Φ Ψ : (ℕ → Bool) → Bool) (M1 M2 : ℕ)
    (h1 : Φ (bz n M1) = true) (h2 : Ψ (bz n M2) = false) (W : ℕ → ℕ)
    (hnp : ∀ i : Fin n, npChk Φ Ψ n i (W i) = true) : LBZ n Φ Ψ 1 := by
  intro g hL hU C hCm hCev
  obtain ⟨D, hcl, -, -, hDs⟩ :=
    min_clean (f_nonConst hL hU M1 M2 h1 h2) (f_nonProj hL hU W hnp) ⟨C, hCm, le_rfl, hCev⟩
  have := hcl.1
  omega

def fChk (Φ Ψ : (ℕ → Bool) → Bool) (n M1 M2 : ℕ) (W : List ℕ) : Bool :=
  Φ (bz n M1) && !Ψ (bz n M2) && (List.range n).all fun i => npChk Φ Ψ n i (W.getD i 0)

def ncChk (Φ Ψ : (ℕ → Bool) → Bool) (n k : ℕ) (c : Bool) (M3 M4 : ℕ) : Bool :=
  Φ (insZ k c (bz n M3)) && !Ψ (insZ k c (bz n M4))

def dpChk (Φ Ψ : (ℕ → Bool) → Bool) (n k M5 : ℕ) : Bool :=
  Φ (insZ k true (bz n M5)) && !Ψ (insZ k false (bz n M5))

def eqChk (n : ℕ) (Φ Ψ Φ' Ψ' : (ℕ → Bool) → Bool) : Bool :=
  allBelow (2 ^ n) (fun M => Φ' (bz n M) == Φ (bz n M)) && allBelow (2 ^ n) (fun M => Ψ' (bz n M) == Ψ (bz n M))

section

variable {n : ℕ} {Φ Ψ : (ℕ → Bool) → Bool}

theorem fChk_spec {M1 M2 : ℕ} {W : List ℕ} (h : fChk Φ Ψ n M1 M2 W = true) :
    Φ (bz n M1) = true ∧ Ψ (bz n M2) = false ∧ ∀ i : Fin n, npChk Φ Ψ n i (W.getD i 0) = true := by
  simp only [fChk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, fun i => h.2 i i.isLt⟩

theorem ncChk_spec {k : ℕ} {c : Bool} {M3 M4 : ℕ} (h : ncChk Φ Ψ n k c M3 M4 = true) :
    Φ (insZ k c (bz n M3)) = true ∧ Ψ (insZ k c (bz n M4)) = false := by
  simpa only [ncChk, Bool.and_eq_true, Bool.not_eq_true'] using h

theorem dpChk_spec {k M5 : ℕ} (h : dpChk Φ Ψ n k M5 = true) :
    Φ (insZ k true (bz n M5)) = true ∧ Ψ (insZ k false (bz n M5)) = false := by
  simpa only [dpChk, Bool.and_eq_true, Bool.not_eq_true'] using h

theorem r0 : LBZ n Φ Ψ 0 := lbz0 n Φ Ψ

theorem rW {a : ℕ} (b : ℕ) (h : LBZ n Φ Ψ a) (hb : b ≤ a) : LBZ n Φ Ψ b := lbzW h hb

theorem rX {a : ℕ} (M : ℕ) (h : (Φ (bz n M) && !Ψ (bz n M)) = true) : LBZ n Φ Ψ a := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact lbzE Φ Ψ a M h.1 h.2

theorem r1 (M1 M2 : ℕ) (W : List ℕ) (h : fChk Φ Ψ n M1 M2 W = true) : LBZ n Φ Ψ 1 :=
  have h := fChk_spec h
  lbz1 Φ Ψ M1 M2 h.1 h.2.1 (fun i => W.getD i 0) h.2.2

theorem rT {Φ' Ψ' : (ℕ → Bool) → Bool} {a : ℕ} (hlb : LBZ n Φ' Ψ' a) (h : eqChk n Φ Ψ Φ' Ψ' = true) :
    LBZ n Φ Ψ a := by
  simp only [eqChk, Bool.and_eq_true] at h
  exact lbzZ Φ Ψ Φ' Ψ' a hlb h.1 h.2

theorem rE (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LBZ n (fun z => Φ (insZ k c z)) (fun z => Ψ (insZ k c z)) a) (M1 M2 : ℕ) (W : List ℕ) (M3 M4 M5 : ℕ)
    (h : (fChk Φ Ψ (n + 1) M1 M2 W && ncChk Φ Ψ n k c M3 M4 && dpChk Φ Ψ n k M5) = true) :
    LBZ (n + 1) Φ Ψ (a + 1) := by
  simp only [Bool.and_eq_true] at h
  have f := fChk_spec h.1.1; have g := ncChk_spec h.1.2; have d := dpChk_spec h.2
  exact elimIZ Φ Ψ k c a hlb M1 M2 f.1 f.2.1 (fun i => W.getD i 0) f.2.2 M3 M4 g.1 g.2 M5 d.1 d.2

theorem rR (k : Fin (n + 1)) (c : Bool) (a : ℕ)
    (hlb : LBZ n (fun z => Φ (insZ k c z)) (fun z => Ψ (insZ k c z)) a) (M1 M2 : ℕ) (W : List ℕ) (M3 M4 : ℕ)
    (h : (fChk Φ Ψ (n + 1) M1 M2 W && ncChk Φ Ψ n k c M3 M4) = true) : LBZ (n + 1) Φ Ψ a := by
  simp only [Bool.and_eq_true] at h
  have f := fChk_spec h.1; have g := ncChk_spec h.2
  exact restrIZ Φ Ψ k c a hlb M1 M2 f.1 f.2.1 (fun i => W.getD i 0) f.2.2 M3 M4 g.1 g.2

theorem rR2 (k : Fin (n + 1)) (a : ℕ)
    (l0 : LBZ n (fun z => Φ (insZ k false z)) (fun z => Ψ (insZ k false z)) a)
    (l1 : LBZ n (fun z => Φ (insZ k true z)) (fun z => Ψ (insZ k true z)) a) (M1 M2 : ℕ) (W : List ℕ)
    (M3 M4 M6 M7 M5 : ℕ)
    (h : (fChk Φ Ψ (n + 1) M1 M2 W && ncChk Φ Ψ n k false M3 M4 && ncChk Φ Ψ n k true M6 M7 &&
      dpChk Φ Ψ n k M5) = true) : LBZ (n + 1) Φ Ψ (a + 2) := by
  simp only [Bool.and_eq_true] at h
  have f := fChk_spec h.1.1.1; have g := ncChk_spec h.1.1.2; have g' := ncChk_spec h.1.2
  have d := dpChk_spec h.2
  exact ruleRIZ Φ Ψ k a l0 l1 M1 M2 f.1 f.2.1 (fun i => W.getD i 0) f.2.2 M3 M4 M6 M7 g.1 g.2 g'.1 g'.2 M5 d.1 d.2

end

def GT0 : ℕ := 115330935116755579748618737437492023148271424658977097075717507824050652610688

def GT1 : ℕ := 338947924993064685293222479787924695176

def GT2 : ℕ := 18369880293835843720

def GT3 : ℕ := 4276922536

def GT4 : ℕ := 59528

def GT5 : ℕ := 232

set_option maxRecDepth 100000 in
theorem gn1_4 : LBZ 3 (ttZ 3 GT5) (ttZ 3 GT5) 4 :=
  lbz_of_lb (n := 3) (ttZ 3 GT5) 4 (lb_search (zf 3 (ttZ 3 GT5)) 232 255 3 [170, 204, 240]
    (nonConst_zf _ 3 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem gn2_5 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT4) 5 :=
  rE 2 true 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn3_6 : LBZ 5 (ttZ 5 GT3) (ttZ 5 GT3) 6 :=
  rE 1 false 5 (rT gn2_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 1 (by decide +kernel)

def GT6 : ℕ := 60552

set_option maxRecDepth 100000 in
theorem gn4_5 : LBZ 4 (ttZ 4 GT6) (ttZ 4 GT6) 5 :=
  rE 2 true 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 5 (by decide +kernel)

def GT7 : ℕ := 65192

set_option maxRecDepth 100000 in
theorem gn5_5 : LBZ 4 (ttZ 4 GT7) (ttZ 4 GT7) 5 :=
  rE 1 false 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 (by decide +kernel)

def GT8 : ℕ := 65260

set_option maxRecDepth 100000 in
theorem gn6_5 : LBZ 4 (ttZ 4 GT8) (ttZ 4 GT8) 5 :=
  rE 1 false 4 (rT gn1_4 (by decide +kernel))
    2 0 [1, 5, 2, 2] 3 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn7_7 : LBZ 5 (ttZ 5 GT3) (ttZ 5 GT3) 7 :=
  slockIZ (n := 4) _ _ 5 (fun i : Fin 5 => [false, true, true, true, true].getD i false) (fun i : Fin 5 => [true, false, false, true, true].getD i false) gn3_6
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT3) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT3) (insZ 1 false z)) gn2_5 (by decide +kernel))
      | ⟨2, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT3) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT3) (insZ 2 false z)) gn4_5 (by decide +kernel))
      | ⟨3, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT3) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT3) (insZ 3 true z)) gn5_5 (by decide +kernel))
      | ⟨4, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT3) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT3) (insZ 4 true z)) gn6_5 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    (fun k => [0, 3, 3, 3, 2].getD k 0) (fun k => [0, 0, 0, 0, 0].getD k 0) (by decide +kernel) (by decide +kernel)
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3, 3].getD i 0) (by decide +kernel) (fun k => [0, 1, 1, 20, 2].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn8_8 : LBZ 6 (ttZ 6 GT2) (ttZ 6 GT2) 8 :=
  rE 2 true 7 (rT gn7_7 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 3 0 5 (by decide +kernel)

def GT9 : ℕ := 18374383893463214216

set_option maxRecDepth 100000 in
theorem gn9_8 : LBZ 6 (ttZ 6 GT9) (ttZ 6 GT9) 8 :=
  rE 3 true 7 (rT gn7_7 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn10_10 : LBZ 7 (ttZ 7 GT1) (ttZ 7 GT1) 10 :=
  rR2 4 8 (rT gn8_8 (by decide +kernel))
    (rT gn9_8 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3, 3] 3 0 3 0 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn11_11 : LBZ 8 (ttZ 8 GT0) (ttZ 8 GT0) 11 :=
  rE 1 true 10 (rT gn10_10 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT10 : ℕ := 312259108070817031569649071693760593920

def GT11 : ℕ := 17215713814977216640

def GT12 : ℕ := 4008345728

def GT13 : ℕ := 60032

set_option maxRecDepth 100000 in
theorem gn12_5 : LBZ 4 (ttZ 4 GT13) (ttZ 4 GT13) 5 :=
  rE 1 true 4 (rT gn1_4 (by decide +kernel))
    7 0 [1, 2, 4, 7] 3 0 3 (by decide +kernel)

def GT14 : ℕ := 61056

set_option maxRecDepth 100000 in
theorem gn13_5 : LBZ 4 (ttZ 4 GT14) (ttZ 4 GT14) 5 :=
  rE 2 true 4 (rT gn1_4 (by decide +kernel))
    7 0 [1, 2, 4, 7] 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn14_7 : LBZ 5 (ttZ 5 GT12) (ttZ 5 GT12) 7 :=
  rR2 3 5 (rT gn12_5 (by decide +kernel))
    (rT gn13_5 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 7 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn15_8 : LBZ 6 (ttZ 6 GT11) (ttZ 6 GT11) 8 :=
  rE 4 true 7 (rT gn14_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 17 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn16_9 : LBZ 7 (ttZ 7 GT10) (ttZ 7 GT10) 9 :=
  rE 1 true 8 (rT gn15_8 (by decide +kernel))
    15 0 [1, 2, 4, 8, 15, 15, 15] 7 0 7 (by decide +kernel)

def GT15 : ℕ := 338947925947560034241929249446428706944

def GT16 : ℕ := 18374403881703606400

def GT17 : ℕ := 4277831808

def GT18 : ℕ := 64128

set_option maxRecDepth 100000 in
theorem gn17_5 : LBZ 4 (ttZ 4 GT18) (ttZ 4 GT18) 5 :=
  rE 1 true 4 (rT gn1_4 (by decide +kernel))
    7 0 [1, 2, 4, 7] 3 0 3 (by decide +kernel)

def GT19 : ℕ := 65160

set_option maxRecDepth 100000 in
theorem gn18_5 : LBZ 4 (ttZ 4 GT19) (ttZ 4 GT19) 5 :=
  rE 2 false 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn19_7 : LBZ 5 (ttZ 5 GT17) (ttZ 5 GT17) 7 :=
  rR2 3 5 (rT gn17_5 (by decide +kernel))
    (rT gn18_5 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 3 0 3 (by decide +kernel)

def GT20 : ℕ := 4278093952

def GT21 : ℕ := 65152

def GT22 : ℕ := 224

set_option maxRecDepth 100000 in
theorem gn20_2 : LBZ 3 (ttZ 3 GT22) (ttZ 3 GT22) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT22) 2 (lb_search (zf 3 (ttZ 3 GT22)) 224 255 1 [170, 204, 240]
    (nonConst_zf _ 5 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 4].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

def GT23 : ℕ := 248

set_option maxRecDepth 100000 in
theorem gn21_2 : LBZ 3 (ttZ 3 GT23) (ttZ 3 GT23) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT23) 2 (lb_search (zf 3 (ttZ 3 GT23)) 248 255 1 [170, 204, 240]
    (nonConst_zf _ 3 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem gn22_4 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT21) 4 :=
  rR2 0 2 (rT gn20_2 (by decide +kernel))
    (rT gn21_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn23_5 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT21) 5 :=
  mergeIZ (n := 3) _ _ 3 gn22_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 5, 3, 5, 3, 7, 1].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 8, 6, 8, 8, 6, 0, 0, 0, 0, 5, 8, 8, 5, 0, 0, 0, 0, 0, 0, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 0 false z)) gn20_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 0 true z)) gn21_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 1 false z)) gn20_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 1 true z)) gn21_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 2 false z)) gn20_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT21) (insZ 2 true z)) gn21_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => r0
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT24 : ℕ := 4269866496

def GT25 : ℕ := 4293983872

def GT26 : ℕ := 63728

def GT27 : ℕ := 64760

def GT28 : ℕ := 236

def GT29 : ℕ := 254

set_option maxRecDepth 100000 in
theorem gn24_1 : LBZ 3 (ttZ 3 GT28) (ttZ 3 GT29) 1 :=
  r1 2 0 [2, 5, 2] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn25_2 : LBZ 4 (ttZ 4 GT26) (ttZ 4 GT27) 2 :=
  rE 1 true 1 (rT gn24_1 (by decide +kernel))
    4 0 [1, 2, 11, 4] 2 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn26_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT25) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn25_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn27_2 : LBZ 3 (ttZ 3 GT29) (ttZ 3 GT29) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT29) 2 (lb_search (zf 3 (ttZ 3 GT29)) 254 255 1 [170, 204, 240]
    (nonConst_zf _ 1 0 (by decide +kernel)) (nonProj_zf _ (fun i => [2, 1, 1].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

def GT30 : ℕ := 65024

set_option maxRecDepth 100000 in
theorem gn28_3 : LBZ 4 (ttZ 4 GT30) (ttZ 4 GT21) 3 :=
  rE 0 false 2 (rT gn20_2 (by decide +kernel))
    9 0 [1, 2, 4, 8] 5 0 4 (by decide +kernel)

def GT31 : ℕ := 4176527552

def GT32 : ℕ := 4243651808

def GT33 : ℕ := 200

set_option maxRecDepth 100000 in
theorem gn29_2 : LBZ 3 (ttZ 3 GT33) (ttZ 3 GT33) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT33) 2 (lb_search (zf 3 (ttZ 3 GT33)) 200 255 1 [170, 204, 240]
    (nonConst_zf _ 3 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem gn30_3 : LBZ 5 (ttZ 5 GT31) (ttZ 5 GT32) 3 :=
  rE 3 false 2 (rR 0 false 2 (rT gn29_2 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
    6 0 [1, 2, 4, 6, 6] 6 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn31_2 : LBZ 3 (ttZ 3 GT28) (ttZ 3 GT28) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT28) 2 (lb_search (zf 3 (ttZ 3 GT28)) 236 255 1 [170, 204, 240]
    (nonConst_zf _ 2 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 5, 2].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

def GT34 : ℕ := 8

set_option maxRecDepth 100000 in
theorem gn32_1 : LBZ 2 (ttZ 2 GT34) (ttZ 2 GT34) 1 :=
  r1 3 0 [1, 2] (by decide +kernel)

def GT35 : ℕ := 14

set_option maxRecDepth 100000 in
theorem gn33_1 : LBZ 2 (ttZ 2 GT35) (ttZ 2 GT35) 1 :=
  r1 1 0 [2, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn34_4 : LBZ 5 (ttZ 5 GT31) (ttZ 5 GT32) 4 :=
  mergeIZ (n := 4) _ _ 2 gn30_3
    6 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 6, 6].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 1, 1, 1, 1, 2, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 3, 10, 2, 15, 2, 6, 6, 6, 4].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 25, 25, 4, 25, 4, 0, 0, 0, 0, 0, 0, 24, 2, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 0 false z)) 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 0 true z)) 3 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 1 false z)) 0 false 1 (rR 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel)) 10 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 1 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 2 0 [1, 13, 2, 2] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 2 false z)) 0 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 2 true z)) 0 false 1 (rR 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel)) 2 0 [2, 8, 2, 2] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 3 false z)) 0 false 2 (rT gn29_2 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 3 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel)) 6 0 [1, 12, 11, 6] 3 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT36 : ℕ := 4176519328

set_option maxRecDepth 100000 in
theorem gn35_3 : LBZ 5 (ttZ 5 GT36) (ttZ 5 GT32) 3 :=
  rE 0 true 2 (rR 3 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn36_4 : LBZ 5 (ttZ 5 GT36) (ttZ 5 GT32) 4 :=
  mergeIZ (n := 4) _ _ 2 gn35_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 2, 2, 1, 1, 1, 2, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [10, 2, 3, 3, 15, 1, 5, 5, 5, 4].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 4, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 25, 0, 25, 0, 0, 16, 3, 0, 0, 0, 9, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 0 false z)) 0 false 1 (rR 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel)) 10 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 0 true z)) 3 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 1 false z)) 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 1 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 3 0 [1, 13, 3, 3] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 2 false z)) 0 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 2 true z)) 1 false 1 (rR 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel)) 1 0 [8, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 3 false z)) 1 false 2 (rT gn29_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT32) (insZ 3 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 5 0 [1, 5, 11, 5] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT37 : ℕ := 4176537824

def GT38 : ℕ := 4294966496

def GT39 : ℕ := 61664

def GT40 : ℕ := 65504

set_option maxRecDepth 100000 in
theorem gn37_2 : LBZ 3 (ttZ 3 GT33) (ttZ 3 GT23) 2 :=
  rE 1 true 1 (rT gn33_1 (by decide +kernel))
    3 0 [1, 2, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn38_3 : LBZ 4 (ttZ 4 GT39) (ttZ 4 GT40) 3 :=
  rE 0 false 2 (rT gn37_2 (by decide +kernel))
    5 0 [1, 2, 4, 5] 3 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn39_4 : LBZ 5 (ttZ 5 GT37) (ttZ 5 GT38) 4 :=
  rE 3 false 3 (rT gn38_3 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 5 0 3 (by decide +kernel)

def GT41 : ℕ := 4176535776

def GT42 : ℕ := 4244176096

def GT43 : ℕ := 60620

def GT44 : ℕ := 61164

def GT45 : ℕ := 234

set_option maxRecDepth 100000 in
theorem gn40_1 : LBZ 3 (ttZ 3 GT45) (ttZ 3 GT29) 1 :=
  r1 1 0 [6, 1, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn41_2 : LBZ 4 (ttZ 4 GT43) (ttZ 4 GT44) 2 :=
  rE 0 true 1 (rT gn40_1 (by decide +kernel))
    2 0 [1, 13, 2, 2] 1 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn42_4 : LBZ 5 (ttZ 5 GT41) (ttZ 5 GT42) 4 :=
  rR2 0 2 (rR 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    (rT gn41_2 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 3 0 2 0 2 (by decide +kernel)

def GT46 : ℕ := 4269862400

def GT47 : ℕ := 4286643840

def GT48 : ℕ := 57504

def GT49 : ℕ := 128

set_option maxRecDepth 100000 in
theorem gn43_1 : LBZ 3 (ttZ 3 GT49) (ttZ 3 GT33) 1 :=
  r1 7 0 [1, 2, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn44_2 : LBZ 4 (ttZ 4 GT48) (ttZ 4 GT39) 2 :=
  rE 0 false 1 (rT gn43_1 (by decide +kernel))
    5 0 [1, 2, 4, 5] 7 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn45_4 : LBZ 5 (ttZ 5 GT46) (ttZ 5 GT47) 4 :=
  rR2 0 2 (rT gn44_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn46_5 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT25) 5 :=
  mergeIZ (n := 4) _ _ 3 gn26_4
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 0, 0, 2, 3, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 4, 5, 4, 5, 4, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 8, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 8, 19, 0, 19, 0, 0, 0, 8, 19, 19, 8, 0, 2, 0, 1, 4, 0, 0, 0, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 0 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 0 true z)) gn25_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 1 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 1 true z)) gn25_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 2 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 3 true z)) 3 false 2 (rT gn27_2 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT25) (insZ 4 false z)) gn28_3 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, false, false, false), (0, 2, false, false, true), (1, 2, false, false, true), (0, 3, true, false, true), (1, 3, true, false, true), (0, 4, false, false, false), (1, 4, false, false, false), (2, 4, false, true, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 4 (rT gn34_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn36_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn36_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn39_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn39_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn42_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn42_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn45_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 9 0 (by decide +kernel)))
    (by decide +kernel)

def GT50 : ℕ := 4269862912

def GT51 : ℕ := 57536

set_option maxRecDepth 100000 in
theorem gn47_2 : LBZ 4 (ttZ 4 GT51) (ttZ 4 GT39) 2 :=
  rE 1 false 1 (rT gn43_1 (by decide +kernel))
    6 0 [1, 2, 4, 6] 7 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn48_4 : LBZ 5 (ttZ 5 GT50) (ttZ 5 GT47) 4 :=
  rR2 0 2 (rT gn47_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 6 0 [1, 2, 11, 6] 3 0 (by decide +kernel))
    12 0 [1, 2, 4, 8, 12] 6 0 6 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn49_2 : LBZ 3 (ttZ 3 GT49) (ttZ 3 GT49) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT49) 2 (lb_search (zf 3 (ttZ 3 GT49)) 128 255 1 [170, 204, 240]
    (nonConst_zf _ 7 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 4].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

def GT52 : ℕ := 65408

set_option maxRecDepth 100000 in
theorem gn50_3 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT52) 3 :=
  rE 0 true 2 (rT gn21_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 3 0 3 (by decide +kernel)

def GT53 : ℕ := 4173394112

def GT54 : ℕ := 4244435168

set_option maxRecDepth 100000 in
theorem gn51_3 : LBZ 5 (ttZ 5 GT53) (ttZ 5 GT54) 3 :=
  rE 3 true 2 (rR 0 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
    6 0 [1, 2, 4, 6, 6] 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn52_4 : LBZ 5 (ttZ 5 GT53) (ttZ 5 GT54) 4 :=
  mergeIZ (n := 4) _ _ 2 gn51_3
    6 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 6, 6].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 1, 1, 1, 1, 1, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 3, 6, 2, 15, 2, 6, 4, 6, 6].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 25, 25, 4, 25, 4, 0, 0, 0, 0, 0, 0, 8, 2, 24, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 0 false z)) 3 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 0 true z)) 2 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 1 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 1 true z)) 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 2 0 [1, 13, 2, 2] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 2 false z)) 0 true 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 2 true z)) 0 false 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 2 0 [2, 4, 2, 2] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 3 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 3 true z)) 0 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT55 : ℕ := 4210749664

set_option maxRecDepth 100000 in
theorem gn53_3 : LBZ 5 (ttZ 5 GT53) (ttZ 5 GT55) 3 :=
  rE 0 false 2 (rR 3 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    6 0 [1, 2, 4, 6, 6] 3 0 13 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn54_4 : LBZ 5 (ttZ 5 GT53) (ttZ 5 GT55) 4 :=
  mergeIZ (n := 4) _ _ 2 gn53_3
    6 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 6, 6].getD i 0) (by decide +kernel)
    (fun i c => [2, 1, 1, 2, 1, 1, 1, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 3, 6, 2, 15, 2, 6, 4, 6, 6].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 26, 0, 0, 0, 26, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 3, 0, 0, 8, 0, 0, 8, 2, 18, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 0 false z)) 3 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 0 true z)) 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 3 0 [1, 13, 3, 3] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 1 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 1 true z)) 2 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 2 false z)) 1 true 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 2 true z)) 0 false 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 2 0 [2, 4, 2, 2] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 3 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT53) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 3 true z)) 1 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT56 : ℕ := 4173332480

def GT57 : ℕ := 4176015584

def GT58 : ℕ := 63488

set_option maxRecDepth 100000 in
theorem gn55_2 : LBZ 3 (ttZ 3 GT22) (ttZ 3 GT28) 2 :=
  rE 1 false 1 (rT gn32_1 (by decide +kernel))
    5 0 [1, 5, 4] 3 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn56_3 : LBZ 4 (ttZ 4 GT58) (ttZ 4 GT26) 3 :=
  rE 0 true 2 (rT gn55_2 (by decide +kernel))
    11 0 [1, 2, 11, 8] 5 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn57_4 : LBZ 5 (ttZ 5 GT56) (ttZ 5 GT57) 4 :=
  rE 3 true 3 (rT gn56_3 (by decide +kernel))
    22 0 [1, 2, 4, 8, 16] 11 0 12 (by decide +kernel)

def GT59 : ℕ := 4173390016

def GT60 : ℕ := 4177064160

def GT61 : ℕ := 51336

def GT62 : ℕ := 52424

def GT63 : ℕ := 168

set_option maxRecDepth 100000 in
theorem gn58_1 : LBZ 3 (ttZ 3 GT49) (ttZ 3 GT63) 1 :=
  r1 7 0 [1, 2, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn59_2 : LBZ 4 (ttZ 4 GT61) (ttZ 4 GT62) 2 :=
  rE 0 false 1 (rT gn58_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 7 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn60_4 : LBZ 5 (ttZ 5 GT59) (ttZ 5 GT60) 4 :=
  rR2 0 2 (rT gn59_2 (by decide +kernel))
    (rR 2 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
    6 0 [1, 2, 4, 6, 6] 3 0 3 0 13 (by decide +kernel)

def GT64 : ℕ := 4287168128

def GT65 : ℕ := 64248

set_option maxRecDepth 100000 in
theorem gn61_2 : LBZ 4 (ttZ 4 GT26) (ttZ 4 GT65) 2 :=
  rE 0 true 1 (rT gn24_1 (by decide +kernel))
    4 0 [1, 2, 11, 4] 2 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn62_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT64) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn61_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn63_5 : LBZ 5 (ttZ 5 GT50) (ttZ 5 GT47) 5 :=
  mergeIZ (n := 4) _ _ 3 gn48_4
    12 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 12].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 0, 2, 2, 0, 0, 3].getD (2 * i + c.toNat) 0) (fun i c => [6, 6, 6, 6, 13, 4, 15, 4, 12, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 0, 22, 0, 0, 22, 22, 0, 0, 0, 0, 0, 21, 0, 0, 21, 21, 0, 0, 8, 0, 8, 0, 0, 8, 19, 19, 8, 5, 0, 6, 0, 0, 17, 0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 0 false z)) gn47_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 0 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 6 0 [1, 2, 11, 6] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 1 false z)) gn47_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 1 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 6 0 [1, 2, 11, 6] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => r0
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 2 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 3 false z)) 3 true 2 (rT gn49_2 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 4 true z)) gn50_3 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, true, false, false), (0, 2, true, false, true), (1, 2, true, false, true), (0, 3, false, false, true), (1, 3, false, false, true), (0, 4, true, false, false), (1, 4, true, false, false), (2, 4, true, true, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 4 (rT gn52_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn54_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn54_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn57_4 (by decide +kernel)) 44 0 [1, 2, 4, 8, 16, 32] 22 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn57_4 (by decide +kernel)) 44 0 [1, 2, 4, 8, 16, 32] 22 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn60_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn60_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn62_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 9 0 (by decide +kernel)))
    (by decide +kernel)

def GT66 : ℕ := 4291624576

set_option maxRecDepth 100000 in
theorem gn64_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT66) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn61_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

def GT67 : ℕ := 4210096864

set_option maxRecDepth 100000 in
theorem gn65_3 : LBZ 5 (ttZ 5 GT31) (ttZ 5 GT67) 3 :=
  rE 0 false 2 (rR 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    6 0 [1, 2, 4, 6, 6] 3 0 13 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn66_4 : LBZ 5 (ttZ 5 GT31) (ttZ 5 GT67) 4 :=
  mergeIZ (n := 4) _ _ 2 gn65_3
    6 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 6, 6].getD i 0) (by decide +kernel)
    (fun i c => [2, 1, 1, 2, 1, 1, 2, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 3, 10, 2, 15, 2, 6, 6, 6, 4].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 26, 0, 0, 0, 26, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 3, 0, 0, 16, 0, 0, 10, 2, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 0 false z)) 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 0 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 3 0 [1, 13, 3, 3] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 1 false z)) 0 false 1 (rR 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel)) 10 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 1 true z)) 3 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 2 false z)) 1 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 2 true z)) 0 false 1 (rR 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel)) 2 0 [2, 8, 2, 2] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 3 false z)) 0 false 2 (rT gn29_2 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT31) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 3 true z)) 1 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 6 0 [6, 2, 11, 6] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn67_3 : LBZ 5 (ttZ 5 GT36) (ttZ 5 GT67) 3 :=
  rE 3 false 2 (rR 1 false 2 (rT gn29_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 5 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn68_4 : LBZ 5 (ttZ 5 GT36) (ttZ 5 GT67) 4 :=
  mergeIZ (n := 4) _ _ 2 gn67_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 2, 2, 1, 1, 2, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [10, 2, 3, 3, 15, 1, 5, 5, 5, 4].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 26, 4, 4, 26, 26, 4, 26, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 0 false z)) 0 false 1 (rR 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel)) 10 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 0 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 2 0 [1, 13, 2, 2] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 1 false z)) 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 1 true z)) 3 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 2 false z)) 1 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 2 true z)) 1 false 1 (rR 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel)) 1 0 [8, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 3 false z)) 1 false 2 (rT gn29_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT36) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT67) (insZ 3 true z)) 1 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel)) 5 0 [12, 2, 11, 5] 3 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT68 : ℕ := 4294965984

set_option maxRecDepth 100000 in
theorem gn69_4 : LBZ 5 (ttZ 5 GT37) (ttZ 5 GT68) 4 :=
  rE 3 false 3 (rT gn38_3 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 5 0 3 (by decide +kernel)

def GT69 : ℕ := 4210621152

set_option maxRecDepth 100000 in
theorem gn70_4 : LBZ 5 (ttZ 5 GT41) (ttZ 5 GT69) 4 :=
  rR2 1 2 (rR 2 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    (rT gn41_2 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 3 0 2 0 2 (by decide +kernel)

def GT70 : ℕ := 4269865472

set_option maxRecDepth 100000 in
theorem gn71_4 : LBZ 5 (ttZ 5 GT70) (ttZ 5 GT47) 4 :=
  rR2 0 2 (rT gn47_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 6 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn72_5 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT66) 5 :=
  mergeIZ (n := 4) _ _ 3 gn64_4
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 0, 2, 2, 0, 2, 3, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 4, 5, 4, 5, 4, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 8, 0, 8, 8, 0, 0, 8, 21, 0, 0, 0, 21, 8, 8, 21, 21, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 2, 2, 0, 0, 1, 0, 0, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 0 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 0 true z)) gn61_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 1 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 2 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 2 true z)) gn25_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 3 true z)) 3 false 2 (rT gn27_2 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT66) (insZ 4 false z)) gn28_3 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, false, false, true), (0, 2, false, false, false), (1, 2, false, true, false), (0, 3, true, false, true), (2, 3, true, false, true), (0, 4, false, false, false), (1, 4, false, true, false), (2, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 4 (rT gn66_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn68_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn36_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn69_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn39_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn70_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn71_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 9 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn42_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel)))
    (by decide +kernel)

def GT71 : ℕ := 4269853696

set_option maxRecDepth 100000 in
theorem gn73_4 : LBZ 5 (ttZ 5 GT71) (ttZ 5 GT47) 4 :=
  rR2 0 2 (rT gn44_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
    10 0 [1, 2, 4, 8, 10] 5 0 5 0 11 (by decide +kernel)

def GT72 : ℕ := 4171296928

set_option maxRecDepth 100000 in
theorem gn74_3 : LBZ 5 (ttZ 5 GT72) (ttZ 5 GT54) 3 :=
  rE 0 true 2 (rR 2 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn75_4 : LBZ 5 (ttZ 5 GT72) (ttZ 5 GT54) 4 :=
  mergeIZ (n := 4) _ _ 2 gn74_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 2, 2, 1, 1, 1, 1, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 2, 3, 3, 15, 1, 5, 4, 5, 5].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 4, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 25, 0, 25, 0, 0, 8, 3, 0, 0, 0, 8, 1, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 0 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 0 true z)) 2 true 2 (rT gn31_2 (by decide +kernel)) 2 0 [1, 13, 2, 2] 2 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 1 false z)) 3 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 1 true z)) 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 3 0 [1, 13, 3, 3] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 2 false z)) 0 true 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 2 true z)) 1 false 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 1 0 [4, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 3 false z)) 1 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT54) (insZ 3 true z)) 0 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn76_3 : LBZ 5 (ttZ 5 GT72) (ttZ 5 GT55) 3 :=
  rE 3 true 2 (rR 1 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn77_4 : LBZ 5 (ttZ 5 GT72) (ttZ 5 GT55) 4 :=
  mergeIZ (n := 4) _ _ 2 gn76_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 2, 2, 1, 1, 1, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 2, 3, 3, 15, 1, 5, 4, 5, 5].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 26, 4, 4, 26, 26, 4, 26, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 1, 24, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 0 false z)) 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 6 0 [1, 2, 4, 6] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 0 true z)) 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel)) 2 0 [1, 13, 2, 2] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 1 false z)) 3 false 2 (rT gn29_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 1 true z)) 2 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 2 false z)) 1 true 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 2 true z)) 1 false 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 1 0 [4, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 3 false z)) 1 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT72) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT55) (insZ 3 true z)) 1 true 2 (rT gn31_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 2 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT73 : ℕ := 4171235328

set_option maxRecDepth 100000 in
theorem gn78_4 : LBZ 5 (ttZ 5 GT73) (ttZ 5 GT57) 4 :=
  rE 3 true 3 (rT gn56_3 (by decide +kernel))
    21 0 [1, 2, 4, 8, 16] 11 0 12 (by decide +kernel)

def GT74 : ℕ := 4171292832

set_option maxRecDepth 100000 in
theorem gn79_4 : LBZ 5 (ttZ 5 GT74) (ttZ 5 GT60) 4 :=
  rR2 1 2 (rT gn59_2 (by decide +kernel))
    (rR 2 true 2 (rT gn31_2 (by decide +kernel)) 3 0 [1, 13, 3, 3] 2 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 3 0 3 0 13 (by decide +kernel)

def GT75 : ℕ := 4288740992

set_option maxRecDepth 100000 in
theorem gn80_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT75) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn25_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn81_5 : LBZ 5 (ttZ 5 GT71) (ttZ 5 GT47) 5 :=
  mergeIZ (n := 4) _ _ 3 gn73_4
    10 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 10].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 0, 2, 2, 2, 2, 0, 0, 3].getD (2 * i + c.toNat) 0) (fun i c => [5, 5, 13, 4, 6, 6, 15, 2, 10, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 0, 22, 0, 0, 22, 22, 0, 0, 8, 0, 0, 21, 8, 8, 21, 21, 8, 0, 0, 0, 0, 0, 0, 0, 19, 19, 0, 3, 0, 0, 17, 6, 0, 0, 0, 17, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT71) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 0 false z)) gn44_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT71) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 0 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT71) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 1 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT71) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 2 false z)) gn47_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT71) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 2 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 6 0 [1, 2, 11, 6] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT71) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 3 false z)) 3 true 2 (rT gn49_2 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT71) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 4 true z)) gn50_3 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, true, false, true), (0, 2, true, false, false), (1, 2, true, true, false), (0, 3, false, false, true), (2, 3, false, false, true), (0, 4, true, false, false), (1, 4, true, true, false), (2, 4, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 4 (rT gn75_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn77_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn54_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn78_4 (by decide +kernel)) 42 0 [1, 2, 4, 8, 16, 32] 21 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn57_4 (by decide +kernel)) 42 0 [1, 2, 4, 8, 16, 32] 22 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn79_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn80_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 9 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn60_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 6 0 (by decide +kernel)))
    (by decide +kernel)

def GT76 : ℕ := 4289396352

set_option maxRecDepth 100000 in
theorem gn82_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT76) 4 :=
  rR2 1 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn61_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

def GT77 : ℕ := 4269865984

set_option maxRecDepth 100000 in
theorem gn83_4 : LBZ 5 (ttZ 5 GT77) (ttZ 5 GT47) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
    10 0 [1, 2, 4, 8, 10] 5 0 5 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn84_5 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT76) 5 :=
  mergeIZ (n := 4) _ _ 3 gn82_4
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [2, 0, 2, 2, 2, 2, 0, 2, 3, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 4, 5, 4, 5, 4, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 8, 22, 8, 8, 22, 22, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 8, 1, 0, 0, 1, 0, 1, 0, 0, 18, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 0 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 1 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 1 true z)) gn61_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 2 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 2 true z)) gn61_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT24) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 3 true z)) 3 false 2 (rT gn27_2 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT24) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT76) (insZ 4 false z)) gn28_3 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, false, true, false), (0, 2, false, true, false), (1, 2, false, false, false), (1, 3, true, false, true), (2, 3, true, false, true), (0, 4, false, true, false), (1, 4, false, false, false), (2, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 1 false 4 (rT gn66_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12, 12] 6 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn66_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 6 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn68_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn69_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn69_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn83_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 10 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn70_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn70_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel)))
    (by decide +kernel)

def GT78 : ℕ := 4269844992

set_option maxRecDepth 100000 in
theorem gn85_4 : LBZ 5 (ttZ 5 GT78) (ttZ 5 GT47) 4 :=
  rR2 1 2 (rT gn44_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 5 0 11 (by decide +kernel)

def GT79 : ℕ := 4290838144

set_option maxRecDepth 100000 in
theorem gn86_4 : LBZ 5 (ttZ 5 GT24) (ttZ 5 GT79) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn87_5 : LBZ 5 (ttZ 5 GT78) (ttZ 5 GT47) 5 :=
  mergeIZ (n := 4) _ _ 3 gn85_4
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [0, 2, 2, 2, 2, 2, 2, 0, 0, 3].getD (2 * i + c.toNat) 0) (fun i c => [13, 4, 5, 5, 5, 5, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 8, 22, 8, 8, 22, 22, 8, 0, 0, 0, 0, 21, 0, 0, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 0, 0, 18, 3, 0, 5, 0, 0, 0, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 0 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 1 false z)) gn44_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 1 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 2 false z)) gn44_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 2 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 5 0 [1, 2, 11, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 3 false z)) 3 true 2 (rT gn49_2 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT47) (insZ 4 true z)) gn50_3 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, true, true, false), (0, 2, true, true, false), (1, 2, true, false, false), (1, 3, false, false, true), (2, 3, false, false, true), (0, 4, true, true, false), (1, 4, true, false, false), (2, 4, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 1 false 4 (rT gn75_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn75_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn77_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn78_4 (by decide +kernel)) 41 0 [1, 2, 4, 8, 16, 32] 21 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn78_4 (by decide +kernel)) 41 0 [1, 2, 4, 8, 16, 32] 21 0 (by decide +kernel))
      · exact (rR 4 false 4 (rT gn86_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 9 0 (by decide +kernel))
      · exact (rR 1 false 4 (rT gn79_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn79_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9] 5 0 (by decide +kernel)))
    (by decide +kernel)

def GT80 : ℕ := 4269866112

def GT81 : ℕ := 4294966912

def GT82 : ℕ := 63720

def GT83 : ℕ := 65528

set_option maxRecDepth 100000 in
theorem gn88_2 : LBZ 4 (ttZ 4 GT82) (ttZ 4 GT83) 2 :=
  rE 0 true 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn89_4 : LBZ 5 (ttZ 5 GT80) (ttZ 5 GT81) 4 :=
  rR2 0 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
    (rT gn88_2 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 5 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn90_2 : LBZ 4 (ttZ 4 GT51) (ttZ 4 GT40) 2 :=
  rE 2 true 1 (rT gn24_1 (by decide +kernel))
    6 0 [1, 2, 4, 6] 2 0 2 (by decide +kernel)

def GT84 : ℕ := 65276

def GT85 : ℕ := 65534

set_option maxRecDepth 100000 in
theorem gn91_2 : LBZ 4 (ttZ 4 GT84) (ttZ 4 GT85) 2 :=
  rE 1 false 1 (rT gn24_1 (by decide +kernel))
    2 0 [2, 4, 2, 2] 2 0 0 (by decide +kernel)

def GT86 : ℕ := 64640

set_option maxRecDepth 100000 in
theorem gn92_2 : LBZ 3 (ttZ 3 GT5) (ttZ 3 GT23) 2 :=
  rE 0 true 1 (rT gn33_1 (by decide +kernel))
    3 0 [1, 2, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn93_4 : LBZ 4 (ttZ 4 GT86) (ttZ 4 GT21) 4 :=
  rR2 0 2 (rT gn20_2 (by decide +kernel))
    (rT gn92_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn94_5 : LBZ 5 (ttZ 5 GT80) (ttZ 5 GT81) 5 :=
  mergeIZ (n := 4) _ _ 3 gn89_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 4, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 6, 3, 6, 3, 7, 2, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 0, 6, 0, 0, 6, 0, 6, 0, 8, 0, 0, 5, 8, 8, 5, 0, 5, 0, 8, 0, 0, 0, 0, 8, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT80) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT80) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 true z)) gn88_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT80) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 false z)) gn90_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT80) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT80) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 false z)) gn90_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT80) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT80) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 false z)) 3 false 2 (rT gn49_2 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT80) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 true z)) gn91_2 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT80) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 4 false z)) gn93_4 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT87 : ℕ := 4269801472

def GT88 : ℕ := 4274060928

def GT89 : ℕ := 57344

def GT90 : ℕ := 59616

set_option maxRecDepth 100000 in
theorem gn95_2 : LBZ 4 (ttZ 4 GT89) (ttZ 4 GT90) 2 :=
  rE 0 false 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel))
    13 0 [1, 2, 4, 8] 7 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn96_4 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT88) 4 :=
  rR2 0 2 (rT gn95_2 (by decide +kernel))
    (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 11 0 [1, 2, 11, 8] 3 0 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 13 0 11 0 12 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn97_2 : LBZ 4 (ttZ 4 GT58) (ttZ 4 GT27) 2 :=
  rE 2 false 1 (rT gn43_1 (by decide +kernel))
    11 0 [1, 2, 11, 8] 7 0 4 (by decide +kernel)

def GT91 : ℕ := 32768

def GT92 : ℕ := 49280

set_option maxRecDepth 100000 in
theorem gn98_2 : LBZ 4 (ttZ 4 GT91) (ttZ 4 GT92) 2 :=
  rE 1 true 1 (rT gn43_1 (by decide +kernel))
    15 0 [1, 2, 4, 8] 7 0 7 (by decide +kernel)

def GT93 : ℕ := 65216

set_option maxRecDepth 100000 in
theorem gn99_2 : LBZ 3 (ttZ 3 GT22) (ttZ 3 GT5) 2 :=
  rE 0 false 1 (rT gn32_1 (by decide +kernel))
    5 0 [1, 2, 4] 3 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn100_4 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT93) 4 :=
  rR2 0 2 (rT gn99_2 (by decide +kernel))
    (rT gn21_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn101_5 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT88) 5 :=
  mergeIZ (n := 4) _ _ 3 gn96_4
    23 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 0, 4].getD (2 * i + c.toNat) 0) (fun i c => [13, 11, 13, 11, 13, 11, 15, 9, 0, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 24, 0, 24, 24, 0, 24, 0, 21, 0, 0, 0, 21, 24, 24, 21, 21, 0, 19, 0, 0, 0, 0, 0, 24, 19, 19, 0, 0, 18, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 0 false z)) gn95_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 0 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 11 0 [1, 2, 11, 8] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 1 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 1 true z)) gn97_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 2 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 2 true z)) gn97_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 3 false z)) gn98_2 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 3 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 9 0 [10, 9, 9, 8] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT88) (insZ 4 true z)) gn100_4 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT94 : ℕ := 4269865600

set_option maxRecDepth 100000 in
theorem gn102_4 : LBZ 5 (ttZ 5 GT94) (ttZ 5 GT81) 4 :=
  rR2 0 2 (rT gn90_2 (by decide +kernel))
    (rR 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 6 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn103_2 : LBZ 4 (ttZ 4 GT48) (ttZ 4 GT40) 2 :=
  rE 2 true 1 (rT gn40_1 (by decide +kernel))
    5 0 [1, 2, 4, 5] 1 0 1 (by decide +kernel)

def GT95 : ℕ := 65274

set_option maxRecDepth 100000 in
theorem gn104_2 : LBZ 4 (ttZ 4 GT95) (ttZ 4 GT85) 2 :=
  rE 0 false 1 (rT gn24_1 (by decide +kernel))
    1 0 [4, 1, 1, 1] 2 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn105_4 : LBZ 4 (ttZ 4 GT18) (ttZ 4 GT21) 4 :=
  rR2 1 2 (rT gn20_2 (by decide +kernel))
    (rT gn92_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn106_5 : LBZ 5 (ttZ 5 GT94) (ttZ 5 GT81) 5 :=
  mergeIZ (n := 4) _ _ 3 gn102_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 4, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 3, 5, 3, 5, 3, 7, 1, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 8, 6, 8, 8, 6, 0, 6, 0, 0, 0, 0, 5, 0, 0, 5, 0, 5, 0, 0, 0, 8, 0, 0, 8, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT94) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 false z)) gn90_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT94) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT94) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT94) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 true z)) gn88_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT94) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 false z)) gn103_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT94) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT94) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 false z)) 3 false 2 (rT gn49_2 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT94) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 true z)) gn104_2 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT94) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 4 false z)) gn105_4 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT96 : ℕ := 4271963776

set_option maxRecDepth 100000 in
theorem gn107_4 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT96) 4 :=
  rR2 0 2 (rR 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
    (rT gn97_2 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 13 0 11 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn108_2 : LBZ 4 (ttZ 4 GT58) (ttZ 4 GT65) 2 :=
  rE 2 false 1 (rT gn58_1 (by decide +kernel))
    11 0 [1, 2, 11, 8] 7 0 4 (by decide +kernel)

def GT97 : ℕ := 41088

set_option maxRecDepth 100000 in
theorem gn109_2 : LBZ 4 (ttZ 4 GT91) (ttZ 4 GT97) 2 :=
  rE 0 true 1 (rT gn43_1 (by decide +kernel))
    15 0 [1, 2, 4, 8] 7 0 7 (by decide +kernel)

def GT98 : ℕ := 65184

set_option maxRecDepth 100000 in
theorem gn110_4 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT98) 4 :=
  rR2 1 2 (rT gn99_2 (by decide +kernel))
    (rT gn21_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn111_5 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT96) 5 :=
  mergeIZ (n := 4) _ _ 3 gn107_4
    23 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 0, 4].getD (2 * i + c.toNat) 0) (fun i c => [13, 11, 13, 11, 13, 11, 15, 9, 0, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 24, 22, 24, 24, 22, 22, 0, 0, 0, 0, 0, 0, 24, 24, 0, 24, 0, 0, 0, 19, 0, 0, 0, 24, 19, 19, 0, 0, 0, 0, 17, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 0 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 0 true z)) gn97_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 1 false z)) gn95_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 1 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 11 0 [1, 2, 11, 8] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 2 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 2 true z)) gn108_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 3 false z)) gn109_2 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 3 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 9 0 [10, 9, 9, 8] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT96) (insZ 4 true z)) gn110_4 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT99 : ℕ := 4269862528

set_option maxRecDepth 100000 in
theorem gn112_4 : LBZ 5 (ttZ 5 GT99) (ttZ 5 GT81) 4 :=
  rR2 0 2 (rT gn103_2 (by decide +kernel))
    (rR 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 5 0 3 0 3 (by decide +kernel)

def GT100 : ℕ := 65262

set_option maxRecDepth 100000 in
theorem gn113_2 : LBZ 4 (ttZ 4 GT100) (ttZ 4 GT85) 2 :=
  rE 0 false 1 (rT gn40_1 (by decide +kernel))
    1 0 [2, 1, 1, 1] 1 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn114_4 : LBZ 4 (ttZ 4 GT14) (ttZ 4 GT21) 4 :=
  rR2 2 2 (rT gn20_2 (by decide +kernel))
    (rT gn92_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn115_5 : LBZ 5 (ttZ 5 GT99) (ttZ 5 GT81) 5 :=
  mergeIZ (n := 4) _ _ 3 gn112_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 4, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 5, 3, 5, 3, 7, 1, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 8, 6, 8, 8, 6, 0, 6, 0, 0, 0, 0, 5, 8, 8, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT99) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 false z)) gn103_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT99) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 0 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT99) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 false z)) gn103_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT99) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 1 true z)) 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT99) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT99) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 2 true z)) gn88_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT99) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 false z)) 3 false 2 (rT gn49_2 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT99) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 3 true z)) gn113_2 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT99) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT81) (insZ 4 false z)) gn114_4 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT101 : ℕ := 4270390912

set_option maxRecDepth 100000 in
theorem gn116_4 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT101) 4 :=
  rR2 0 2 (rR 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
    (rT gn108_2 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 13 0 11 0 11 (by decide +kernel)

def GT102 : ℕ := 34944

set_option maxRecDepth 100000 in
theorem gn117_2 : LBZ 4 (ttZ 4 GT91) (ttZ 4 GT102) 2 :=
  rE 0 true 1 (rT gn58_1 (by decide +kernel))
    15 0 [1, 2, 4, 8] 7 0 7 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn118_4 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT19) 4 :=
  rR2 2 2 (rT gn99_2 (by decide +kernel))
    (rT gn21_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 5 0 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn119_5 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT101) 5 :=
  mergeIZ (n := 4) _ _ 3 gn116_4
    23 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 2, 2, 2, 2, 0, 4].getD (2 * i + c.toNat) 0) (fun i c => [13, 11, 13, 11, 13, 11, 15, 9, 0, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 24, 22, 24, 24, 22, 22, 0, 0, 0, 0, 0, 21, 24, 24, 21, 21, 0, 0, 0, 0, 0, 0, 0, 24, 0, 24, 0, 0, 0, 0, 0, 0, 17, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 0 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 0 true z)) gn108_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 1 false z)) 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 1 true z)) gn108_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 2 false z)) gn95_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 2 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 11 0 [1, 2, 11, 8] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 3 false z)) gn117_2 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT87) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 3 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 9 0 [10, 9, 9, 8] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT87) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT101) (insZ 4 true z)) gn118_4 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn120_6 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT21) 6 :=
  mergeIZ (n := 3) _ _ 4 gn23_5
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 5, 3, 5, 3, 7, 1].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 8, 6, 8, 8, 6, 5, 8, 0, 0, 5, 8, 8, 5, 3, 8, 3, 8, 0, 0, 8, 3, 1, 2, 2, 1, 4, 1, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => r0
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => r0
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    [(0, 1, true, true, true), (0, 1, false, true, true), (0, 2, true, true, true), (0, 2, false, true, true), (1, 2, true, true, true), (1, 2, false, true, true), (0, 3, true, true, true), (0, 3, false, true, true), (1, 3, true, true, true), (1, 3, false, true, true), (2, 3, true, true, true), (2, 3, false, true, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rT gn46_5 (by decide +kernel))
      · exact (rT gn63_5 (by decide +kernel))
      · exact (rT gn72_5 (by decide +kernel))
      · exact (rT gn81_5 (by decide +kernel))
      · exact (rT gn84_5 (by decide +kernel))
      · exact (rT gn87_5 (by decide +kernel))
      · exact (rT gn94_5 (by decide +kernel))
      · exact (rT gn101_5 (by decide +kernel))
      · exact (rT gn106_5 (by decide +kernel))
      · exact (rT gn111_5 (by decide +kernel))
      · exact (rT gn115_5 (by decide +kernel))
      · exact (rT gn119_5 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn121_7 : LBZ 5 (ttZ 5 GT20) (ttZ 5 GT20) 7 :=
  rE 3 false 6 (rT gn120_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn122_9 : LBZ 6 (ttZ 6 GT16) (ttZ 6 GT16) 9 :=
  rR2 4 7 (rT gn19_7 (by decide +kernel))
    (rT gn121_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 7 0 18 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn123_10 : LBZ 7 (ttZ 7 GT15) (ttZ 7 GT15) 10 :=
  rE 5 true 9 (rT gn122_9 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 33 (by decide +kernel)

def GT103 : ℕ := 338927075628011562466654338616616059008

def GT104 : ℕ := 18373262545550082176

def GT105 : ℕ := 4277174400

set_option maxRecDepth 100000 in
theorem gn124_7 : LBZ 5 (ttZ 5 GT105) (ttZ 5 GT105) 7 :=
  rE 3 true 6 (rT gn120_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn125_8 : LBZ 6 (ttZ 6 GT104) (ttZ 6 GT104) 8 :=
  rE 3 true 7 (rT gn124_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 26 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn126_9 : LBZ 7 (ttZ 7 GT103) (ttZ 7 GT103) 9 :=
  rE 3 true 8 (rT gn125_8 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 58 (by decide +kernel)

def GT106 : ℕ := 338927075630487442545801559918851948672

set_option maxRecDepth 100000 in
theorem gn127_9 : LBZ 7 (ttZ 7 GT106) (ttZ 7 GT106) 9 :=
  rE 1 true 8 (rT gn8_8 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT107 : ℕ := 338927156760125857152483255707857092736

def GT108 : ℕ := 18373277981796761728

def GT109 : ℕ := 4277829760

set_option maxRecDepth 100000 in
theorem gn128_7 : LBZ 5 (ttZ 5 GT109) (ttZ 5 GT109) 7 :=
  rE 3 true 6 (rT gn120_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn129_9 : LBZ 6 (ttZ 6 GT108) (ttZ 6 GT108) 9 :=
  rR2 4 7 (rT gn128_7 (by decide +kernel))
    (rT gn19_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 7 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn130_10 : LBZ 7 (ttZ 7 GT107) (ttZ 7 GT107) 10 :=
  rE 5 true 9 (rT gn129_9 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 33 (by decide +kernel)

def GT110 : ℕ := 338927156761994903877739741845500493952

set_option maxRecDepth 100000 in
theorem gn131_10 : LBZ 7 (ttZ 7 GT110) (ttZ 7 GT110) 10 :=
  rE 3 true 9 (rT gn122_9 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 11 (by decide +kernel)

def GT111 : ℕ := 338927156761994903885841841203365081328

def GT112 : ℕ := 18374403831846726860

set_option maxRecDepth 100000 in
theorem gn132_8 : LBZ 6 (ttZ 6 GT112) (ttZ 6 GT112) 8 :=
  rE 1 false 7 (rT gn14_7 (by decide +kernel))
    2 0 [1, 13, 2, 2, 2, 2] 7 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn133_9 : LBZ 7 (ttZ 7 GT111) (ttZ 7 GT111) 9 :=
  rE 1 true 8 (rT gn132_8 (by decide +kernel))
    4 0 [1, 2, 27, 4, 4, 4, 4] 2 0 13 (by decide +kernel)

def GT113 : ℕ := 13354409930862486218049811192768199010838685139658741511051120205972958745475424146248060888528961297116761098055295505936661312136311773360346478694891520

def GT114 : ℕ := 13407807929942597099565340344338923202050960525606466080193447048218790435971987766186964131552976982428678331763763470865795979709421909346021837694337152

def GT115 : ℕ := 115338002504378702495128320066987317028294068509263388629920535238613261090816

def GT116 : ℕ := 115792089236994082988574619715521959077635110832617844402053943079235139700864

def GT117 : ℕ := 338927034238588396120744041533621141504

def GT118 : ℕ := 340282304848304400742145719022592755840

def GT119 : ℕ := 18082093791136710656

def GT120 : ℕ := 18442381765536415872

def GT121 : ℕ := 64648

set_option maxRecDepth 100000 in
theorem gn134_2 : LBZ 3 (ttZ 3 GT45) (ttZ 3 GT45) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT45) 2 (lb_search (zf 3 (ttZ 3 GT45)) 234 255 1 [170, 204, 240]
    (nonConst_zf _ 1 0 (by decide +kernel)) (nonProj_zf _ (fun i => [6, 1, 1].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem gn135_4 : LBZ 4 (ttZ 4 GT121) (ttZ 4 GT121) 4 :=
  rR2 0 2 (rT gn20_2 (by decide +kernel))
    (rT gn134_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 5 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn136_5 : LBZ 6 (ttZ 6 GT119) (ttZ 6 GT120) 5 :=
  rE 0 true 4 (rR 4 true 4 (rT gn135_4 (by decide +kernel)) 19 0 [1, 2, 4, 8, 16] 3 0 (by decide +kernel))
    39 0 [1, 2, 4, 8, 16, 32] 19 0 19 (by decide +kernel)

def GT122 : ℕ := 3959422976

def GT123 : ℕ := 4227918848

set_option maxRecDepth 100000 in
theorem gn137_3 : LBZ 5 (ttZ 5 GT122) (ttZ 5 GT123) 3 :=
  rE 1 false 2 (rT gn98_2 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16] 15 0 12 (by decide +kernel)

def GT124 : ℕ := 3968335872

def GT125 : ℕ := 4236831880

def GT126 : ℕ := 59392

set_option maxRecDepth 100000 in
theorem gn138_3 : LBZ 4 (ttZ 4 GT126) (ttZ 4 GT82) 3 :=
  rR2 0 1 (rT gn43_1 (by decide +kernel))
    (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 5 0 [6, 5, 4] 1 0 (by decide +kernel))
    11 0 [1, 2, 4, 8] 7 0 5 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn139_4 : LBZ 5 (ttZ 5 GT124) (ttZ 5 GT125) 4 :=
  rE 2 true 3 (rT gn138_3 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 11 0 13 (by decide +kernel)

def GT127 : ℕ := 61568

set_option maxRecDepth 100000 in
theorem gn140_3 : LBZ 4 (ttZ 4 GT127) (ttZ 4 GT127) 3 :=
  rE 0 true 2 (rT gn29_2 (by decide +kernel))
    7 0 [1, 2, 4, 7] 3 0 3 (by decide +kernel)

def GT128 : ℕ := 4202692608

def GT129 : ℕ := 4286642816

set_option maxRecDepth 100000 in
theorem gn141_4 : LBZ 5 (ttZ 5 GT128) (ttZ 5 GT129) 4 :=
  rE 1 true 3 (rT gn138_3 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 11 0 11 (by decide +kernel)

def GT130 : ℕ := 4210065536

def GT131 : ℕ := 4293951616

set_option maxRecDepth 100000 in
theorem gn142_5 : LBZ 5 (ttZ 5 GT130) (ttZ 5 GT131) 5 :=
  rE 0 true 4 (rT gn135_4 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 3 0 3 (by decide +kernel)

def GT132 : ℕ := 3925925888

def GT133 : ℕ := 3941261472

def GT134 : ℕ := 60128

set_option maxRecDepth 100000 in
theorem gn143_2 : LBZ 3 (ttZ 3 GT63) (ttZ 3 GT63) 2 :=
  lbz_of_lb (n := 3) (ttZ 3 GT63) 2 (lb_search (zf 3 (ttZ 3 GT63)) 168 255 1 [170, 204, 240]
    (nonConst_zf _ 3 0 (by decide +kernel)) (nonProj_zf _ (fun i => [1, 2, 3].getD i 0) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem gn144_4 : LBZ 4 (ttZ 4 GT134) (ttZ 4 GT134) 4 :=
  rR2 1 2 (rT gn143_2 (by decide +kernel))
    (rT gn31_2 (by decide +kernel))
    5 0 [1, 2, 4, 5] 3 0 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn145_5 : LBZ 5 (ttZ 5 GT132) (ttZ 5 GT133) 5 :=
  rE 3 true 4 (rT gn144_4 (by decide +kernel))
    13 0 [1, 2, 4, 8, 13] 5 0 6 (by decide +kernel)

def GT135 : ℕ := 18196794298618347520

def GT136 : ℕ := 18422818335549869056

def GT137 : ℕ := 4294959264

set_option maxRecDepth 100000 in
theorem gn146_2 : LBZ 3 (ttZ 3 GT63) (ttZ 3 GT23) 2 :=
  rE 0 true 1 (rT gn33_1 (by decide +kernel))
    3 0 [1, 2, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn147_3 : LBZ 4 (ttZ 4 GT134) (ttZ 4 GT40) 3 :=
  rE 1 false 2 (rT gn146_2 (by decide +kernel))
    5 0 [1, 2, 4, 5] 3 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn148_4 : LBZ 5 (ttZ 5 GT132) (ttZ 5 GT137) 4 :=
  rE 3 true 3 (rT gn147_3 (by decide +kernel))
    13 0 [1, 2, 4, 8, 13] 5 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn149_5 : LBZ 6 (ttZ 6 GT135) (ttZ 6 GT136) 5 :=
  rE 0 true 4 (rT gn148_4 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16, 26] 13 0 25 (by decide +kernel)

def GT138 : ℕ := 17043872793743065088

def GT139 : ℕ := 18422818335549877248

def GT140 : ℕ := 51392

def GT141 : ℕ := 64192

set_option maxRecDepth 100000 in
theorem gn150_3 : LBZ 4 (ttZ 4 GT140) (ttZ 4 GT141) 3 :=
  rE 0 true 2 (rT gn146_2 (by decide +kernel))
    6 0 [1, 2, 4, 6] 3 0 5 (by decide +kernel)

def GT142 : ℕ := 3892371456

set_option maxRecDepth 100000 in
theorem gn151_3 : LBZ 5 (ttZ 5 GT142) (ttZ 5 GT55) 3 :=
  rR2 0 1 (rR 3 false 1 (rT gn43_1 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
    (rR 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 2, 3] 1 0 (by decide +kernel)) 6 0 [1, 13, 4, 6] 3 0 (by decide +kernel))
    13 0 [1, 2, 4, 8, 13] 7 0 6 0 13 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn152_5 : LBZ 6 (ttZ 6 GT138) (ttZ 6 GT139) 5 :=
  rR2 2 3 (rR 3 true 3 (rT gn150_3 (by decide +kernel)) 14 0 [1, 2, 4, 8, 14] 6 0 (by decide +kernel))
    (rT gn151_3 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16, 26] 14 0 13 0 13 (by decide +kernel)

def GT143 : ℕ := 333555756481911396108734522481600102400

def GT144 : ℕ := 340282366920938463463370245123595075712

def GT145 : ℕ := 4236834952

def GT146 : ℕ := 4294966408

set_option maxRecDepth 100000 in
theorem gn153_4 : LBZ 5 (ttZ 5 GT145) (ttZ 5 GT146) 4 :=
  rR2 0 2 (rT gn90_2 (by decide +kernel))
    (rR 3 false 2 (rT gn134_2 (by decide +kernel)) 1 0 [6, 1, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 6 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn154_5 : LBZ 7 (ttZ 7 GT143) (ttZ 7 GT144) 5 :=
  rE 0 true 4 (rR 4 true 4 (rT gn153_4 (by decide +kernel)) 19 0 [1, 2, 4, 8, 16, 19] 3 0 (by decide +kernel))
    39 0 [1, 2, 4, 8, 16, 32, 39] 19 0 19 (by decide +kernel)

def GT147 : ℕ := 333555756481911396096448561410889220096

def GT148 : ℕ := 340202058797774843947842059945534062720

def GT149 : ℕ := 4236771328

def GT150 : ℕ := 4238933128

def GT151 : ℕ := 59904

def GT152 : ℕ := 61162

set_option maxRecDepth 100000 in
theorem gn155_2 : LBZ 4 (ttZ 4 GT151) (ttZ 4 GT152) 2 :=
  rE 0 false 1 (rT gn58_1 (by decide +kernel))
    9 0 [14, 2, 4, 8] 7 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn156_4 : LBZ 5 (ttZ 5 GT149) (ttZ 5 GT150) 4 :=
  rR2 0 2 (rR 3 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
    (rT gn155_2 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 13 0 9 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn157_5 : LBZ 7 (ttZ 7 GT147) (ttZ 7 GT148) 5 :=
  rE 0 true 4 (rR 4 true 4 (rT gn156_4 (by decide +kernel)) 51 0 [1, 2, 4, 8, 16, 32] 19 0 (by decide +kernel))
    103 0 [1, 2, 4, 8, 16, 32, 64] 51 0 51 (by decide +kernel)

def GT153 : ℕ := 18050427310535868416

def GT154 : ℕ := 18446738554416590976

def GT155 : ℕ := 3892365312

def GT156 : ℕ := 4293839048

def GT157 : ℕ := 65228

set_option maxRecDepth 100000 in
theorem gn158_1 : LBZ 3 (ttZ 3 GT49) (ttZ 3 GT22) 1 :=
  r1 7 0 [1, 2, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn159_2 : LBZ 4 (ttZ 4 GT51) (ttZ 4 GT157) 2 :=
  rE 1 false 1 (rT gn158_1 (by decide +kernel))
    6 0 [1, 13, 4, 6] 7 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn160_3 : LBZ 5 (ttZ 5 GT155) (ttZ 5 GT156) 3 :=
  rE 2 true 2 (rT gn159_2 (by decide +kernel))
    11 0 [1, 2, 4, 8, 11] 6 0 6 (by decide +kernel)

def GT158 : ℕ := 59592

def GT159 : ℕ := 65480

set_option maxRecDepth 100000 in
theorem gn161_3 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT159) 3 :=
  rE 3 false 2 (rT gn29_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn162_3 : LBZ 4 (ttZ 4 GT89) (ttZ 4 GT151) 3 :=
  rE 0 false 2 (rT gn49_2 (by decide +kernel))
    13 0 [1, 2, 4, 8] 7 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn163_4 : LBZ 5 (ttZ 5 GT155) (ttZ 5 GT156) 4 :=
  mergeIZ (n := 4) _ _ 2 gn160_3
    11 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 11].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 2, 0, 3, 2, 0].getD (2 * i + c.toNat) 0) (fun i c => [7, 5, 15, 5, 7, 6, 0, 3, 11, 11].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 10, 0, 0, 10, 10, 0, 0, 10, 0, 12, 0, 0, 12, 9, 9, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 0 false z)) 3 false 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 0 true z)) 1 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 2, 3] 1 0 (by decide +kernel)) 5 0 [14, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 1 false z)) 1 true 1 (rT gn158_1 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 1 true z)) 2 true 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 5 0 [6, 5, 4, 5] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 2 false z)) 3 false 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT155) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 2 true z)) gn159_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT155) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 3 true z)) gn161_3 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT155) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT156) (insZ 4 false z)) 3 true 2 (rT gn29_2 (by decide +kernel)) 11 0 [1, 2, 4, 8] 3 0 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(1, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 1 false 3 (rR 3 false 3 (rT gn162_3 (by decide +kernel)) 21 0 [1, 2, 4, 8, 16] 13 0 (by decide +kernel)) 41 0 [1, 2, 4, 8, 16, 32] 21 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn164_5 : LBZ 6 (ttZ 6 GT153) (ttZ 6 GT154) 5 :=
  rE 1 true 4 (rT gn163_4 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16, 23] 11 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn165_6 : LBZ 6 (ttZ 6 GT119) (ttZ 6 GT120) 6 :=
  mergeIZ (n := 5) _ _ 4 gn136_5
    39 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16, 32].getD i 0) (by decide +kernel)
    (fun i c => [0, 4, 3, 4, 0, 0, 3, 4, 0, 0, 0, 5].getD (2 * i + c.toNat) 0) (fun i c => [26, 19, 26, 19, 29, 19, 23, 23, 23, 20, 0, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 0, 0, 0, 0, 38, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 37, 0, 0, 0, 48, 0, 48, 0, 0, 43, 35, 48, 35, 35, 0, 0, 0, 0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 41, 0, 36, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT119) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 0 true z)) 4 true 4 (rT gn135_4 (by decide +kernel)) 19 0 [1, 2, 4, 8, 16] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT119) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 1 false z)) gn137_3 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT119) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 1 true z)) gn139_4 (by decide +kernel))
      | ⟨2, _⟩, false => r0
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT119) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 3 false z)) 4 true 3 (rT gn140_3 (by decide +kernel)) 23 0 [1, 2, 4, 8, 16] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT119) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 3 true z)) gn141_4 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT119) (insZ 5 true z)) (Ψ := fun z => (ttZ 6 GT120) (insZ 5 true z)) gn142_5 (by decide +kernel))
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(0, 1, true, false, false), (0, 2, true, false, true), (1, 2, true, false, true), (2, 4, true, true, true), (2, 4, false, true, true), (3, 4, true, false, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 5 (rR 0 true 5 (rT gn145_5 (by decide +kernel)) 26 0 [1, 2, 4, 8, 16, 26] 13 0 (by decide +kernel)) 52 0 [1, 2, 4, 8, 16, 32, 52] 26 0 (by decide +kernel))
      · exact (rR 0 false 5 (rT gn149_5 (by decide +kernel)) 52 0 [1, 2, 4, 8, 16, 32, 52] 26 0 (by decide +kernel))
      · exact (rR 1 false 5 (rT gn152_5 (by decide +kernel)) 52 0 [1, 2, 4, 8, 16, 32, 52] 26 0 (by decide +kernel))
      · exact (rT gn154_5 (by decide +kernel))
      · exact (rT gn157_5 (by decide +kernel))
      · exact (rR 3 false 5 (rT gn164_5 (by decide +kernel)) 39 0 [1, 2, 4, 8, 16, 32, 39] 23 0 (by decide +kernel)))
    (by decide +kernel)

def GT160 : ℕ := 18372584800977420288

def GT161 : ℕ := 18445768295777339528

def GT162 : ℕ := 3901276160

def GT163 : ℕ := 4236830856

def GT164 : ℕ := 59584

set_option maxRecDepth 100000 in
theorem gn166_3 : LBZ 4 (ttZ 4 GT164) (ttZ 4 GT82) 3 :=
  rR2 0 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel))
    6 0 [1, 2, 4, 6] 3 0 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn167_4 : LBZ 5 (ttZ 5 GT162) (ttZ 5 GT163) 4 :=
  rE 2 true 3 (rT gn166_3 (by decide +kernel))
    14 0 [1, 2, 4, 8, 14] 6 0 6 (by decide +kernel)

def GT165 : ℕ := 60096

def GT166 : ℕ := 64234

set_option maxRecDepth 100000 in
theorem gn168_2 : LBZ 4 (ttZ 4 GT165) (ttZ 4 GT166) 2 :=
  rE 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    6 0 [6, 2, 4, 6] 3 0 4 (by decide +kernel)

def GT167 : ℕ := 64744

set_option maxRecDepth 100000 in
theorem gn169_3 : LBZ 4 (ttZ 4 GT164) (ttZ 4 GT167) 3 :=
  rR2 1 1 (rT gn43_1 (by decide +kernel))
    (rT gn24_1 (by decide +kernel))
    6 0 [1, 2, 4, 6] 7 0 2 0 2 (by decide +kernel)

def GT168 : ℕ := 3904931840

def GT169 : ℕ := 4293838984

set_option maxRecDepth 100000 in
theorem gn170_3 : LBZ 5 (ttZ 5 GT168) (ttZ 5 GT169) 3 :=
  rR2 0 1 (rR 2 false 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 11 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
    (rR 1 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 2, 3] 1 0 (by decide +kernel)) 5 0 [14, 2, 4, 5] 3 0 (by decide +kernel))
    11 0 [1, 2, 4, 8, 11] 11 0 5 0 5 (by decide +kernel)

def GT170 : ℕ := 60576

def GT171 : ℕ := 65514

set_option maxRecDepth 100000 in
theorem gn171_1 : LBZ 4 (ttZ 4 GT170) (ttZ 4 GT171) 1 :=
  r1 5 0 [10, 2, 4, 5] (by decide +kernel)

def GT172 : ℕ := 60544

def GT173 : ℕ := 65224

set_option maxRecDepth 100000 in
theorem gn172_1 : LBZ 3 (ttZ 3 GT23) (ttZ 3 GT29) 1 :=
  r1 3 0 [4, 4, 3] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn173_3 : LBZ 4 (ttZ 4 GT172) (ttZ 4 GT173) 3 :=
  rR2 1 1 (rT gn158_1 (by decide +kernel))
    (rT gn172_1 (by decide +kernel))
    7 0 [1, 2, 4, 7] 7 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn174_2 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT159) 2 :=
  rE 0 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3] 1 0 1 (by decide +kernel)

def GT174 : ℕ := 3902834688

def GT175 : ℕ := 4289395328

set_option maxRecDepth 100000 in
theorem gn175_1 : LBZ 4 (ttZ 4 GT170) (ttZ 4 GT83) 1 :=
  r1 5 0 [1, 2, 10, 5] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn176_3 : LBZ 5 (ttZ 5 GT174) (ttZ 5 GT175) 3 :=
  rR2 0 1 (rR 0 true 1 (rT gn43_1 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
    (rT gn175_1 (by decide +kernel))
    11 0 [1, 2, 4, 8, 11] 15 0 5 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn177_4 : LBZ 5 (ttZ 5 GT168) (ttZ 5 GT169) 4 :=
  mergeIZ (n := 4) _ _ 2 gn170_3
    11 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 11].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 3, 1, 2, 1, 1].getD (2 * i + c.toNat) 0) (fun i c => [11, 5, 15, 5, 7, 7, 14, 3, 11, 6].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 10, 0, 0, 10, 10, 0, 0, 10, 0, 20, 0, 0, 13, 9, 9, 20, 20, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 6, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 0 false z)) 2 false 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 11 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 0 true z)) 1 true 1 (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 2, 3] 1 0 (by decide +kernel)) 5 0 [14, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 1 false z)) 1 true 1 (rT gn158_1 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT168) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 1 true z)) gn171_1 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 2 false z)) 3 false 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT168) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 2 true z)) gn173_3 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 3 false z)) 0 false 1 (rR 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 14 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT168) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 3 true z)) gn174_2 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 4 false z)) 2 false 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 11 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT168) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT169) (insZ 4 true z)) 2 true 1 (rT gn24_1 (by decide +kernel)) 6 0 [6, 13, 4, 6] 2 0 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 3, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 0 false 3 (rT gn176_3 (by decide +kernel)) 22 0 [1, 2, 4, 8, 16, 22] 11 0 (by decide +kernel)))
    (by decide +kernel)

def GT176 : ℕ := 3934290048

def GT177 : ℕ := 3941261440

def GT178 : ℕ := 61128

set_option maxRecDepth 100000 in
theorem gn178_3 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT178) 3 :=
  rR2 0 1 (rT gn58_1 (by decide +kernel))
    (rR 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3] 7 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn179_4 : LBZ 5 (ttZ 5 GT176) (ttZ 5 GT177) 4 :=
  rE 1 true 3 (rT gn178_3 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn180_5 : LBZ 5 (ttZ 5 GT162) (ttZ 5 GT163) 5 :=
  mergeIZ (n := 4) _ _ 3 gn167_4
    14 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 14].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 2, 0, 3, 0, 3, 2, 0].getD (2 * i + c.toNat) 0) (fun i c => [7, 7, 15, 6, 11, 6, 11, 6, 14, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 18, 0, 22, 18, 0, 18, 18, 0, 0, 12, 0, 0, 12, 17, 12, 17, 17, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT162) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 0 false z)) 3 false 2 (rT gn49_2 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT162) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 0 true z)) 3 true 2 (rT gn134_2 (by decide +kernel)) 7 0 [14, 2, 4, 7] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT162) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 1 false z)) gn98_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT162) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 1 true z)) gn168_2 (by decide +kernel))
      | ⟨2, _⟩, false => r0
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT162) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 2 true z)) gn166_3 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT162) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 3 true z)) gn169_3 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT162) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT163) (insZ 4 false z)) 0 false 2 (rT gn49_2 (by decide +kernel)) 14 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(2, 3, true, false, false), (0, 4, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (rR 2 false 4 (rT gn177_4 (by decide +kernel)) 19 0 [1, 2, 4, 8, 16, 19] 11 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn179_4 (by decide +kernel)) 14 0 [1, 2, 4, 8, 14, 14] 7 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn181_6 : LBZ 6 (ttZ 6 GT160) (ttZ 6 GT161) 6 :=
  rE 2 false 5 (rT gn180_5 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16, 26] 14 0 24 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn182_8 : LBZ 7 (ttZ 7 GT117) (ttZ 7 GT118) 8 :=
  rR2 3 6 (rT gn165_6 (by decide +kernel))
    (rT gn181_6 (by decide +kernel))
    58 0 [1, 2, 4, 8, 16, 32, 58] 39 0 26 0 26 (by decide +kernel)

def GT179 : ℕ := 338947803426022535431315584414186995712

def GT180 : ℕ := 340282304848304400742146844922499598464

def GT181 : ℕ := 18370324170710974464

def GT182 : ℕ := 18442381765603524736

set_option maxRecDepth 100000 in
theorem gn183_6 : LBZ 6 (ttZ 6 GT181) (ttZ 6 GT182) 6 :=
  rE 3 true 5 (rT gn81_5 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16, 26] 10 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn184_8 : LBZ 7 (ttZ 7 GT179) (ttZ 7 GT180) 8 :=
  rR2 3 6 (rT gn183_6 (by decide +kernel))
    (rT gn181_6 (by decide +kernel))
    50 0 [1, 2, 4, 8, 16, 32, 50] 26 0 26 0 35 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn185_10 : LBZ 8 (ttZ 8 GT115) (ttZ 8 GT116) 10 :=
  rR2 4 8 (rT gn182_8 (by decide +kernel))
    (rT gn184_8 (by decide +kernel))
    106 0 [1, 2, 4, 8, 16, 32, 64, 106] 58 0 50 0 50 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn186_11 : LBZ 9 (ttZ 9 GT113) (ttZ 9 GT114) 11 :=
  rE 3 true 10 (rT gn185_10 (by decide +kernel))
    218 0 [1, 2, 4, 8, 16, 32, 64, 128, 218] 106 0 106 (by decide +kernel)

def GT183 : ℕ := 13354409930862486218049811192768199010838685139658741511051120205972958745475446281645846534333856582245629728732254308117401958222354244112463995896594432

def GT184 : ℕ := 13354409930862486962332664871469654933346264416975384689179873549786652473721411164928719947432179845442379151613603675994892696803264182773495470179254400

def GT185 : ℕ := 115338002179580765939835287803614973981897905927177816881880646147559217168384

def GT186 : ℕ := 115338002610939912614245524518287215374214666562781555923441533831601199818888

def GT187 : ℕ := 338864480445070226839839444565781118976

def GT188 : ℕ := 338947557194806784085508417545352816776

set_option maxRecDepth 100000 in
theorem gn187_8 : LBZ 7 (ttZ 7 GT187) (ttZ 7 GT188) 8 :=
  rE 3 true 7 (rR 5 true 7 (rT gn7_7 (by decide +kernel)) 18 0 [1, 2, 4, 8, 16, 18] 3 0 (by decide +kernel))
    34 0 [1, 2, 4, 8, 16, 32, 34] 18 0 37 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn188_10 : LBZ 8 (ttZ 8 GT185) (ttZ 8 GT186) 10 :=
  rR2 4 8 (rT gn187_8 (by decide +kernel))
    (rR 6 true 8 (rT gn9_8 (by decide +kernel)) 34 0 [1, 2, 4, 8, 16, 32, 34] 3 0 (by decide +kernel))
    66 0 [1, 2, 4, 8, 16, 32, 64, 66] 34 0 34 0 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn189_11 : LBZ 9 (ttZ 9 GT183) (ttZ 9 GT184) 11 :=
  rE 1 true 10 (rT gn188_10 (by decide +kernel))
    132 0 [1, 2, 4, 8, 16, 32, 64, 128, 132] 66 0 116 (by decide +kernel)

def GT189 : ℕ := 13354409930862486218049811192768199010838685139658741511051120205972958745475439825488152788226070326862610927541651815419258771037113764817085400365400064

def GT190 : ℕ := 13354409930862486962332665218053366779143430573281391800377977878135794579965875002284851834623008498309099896862370238838832894919816400775966493845258368

def GT191 : ℕ := 115338002179580765939835287803614973981895236394233463400841145505243092484096

def GT192 : ℕ := 115338002610953076851574414736848737377461385707449518364742982985976075823240

def GT193 : ℕ := 338864480445070226837379691042738012160

def GT194 : ℕ := 338947559730146670758490699031055476872

def GT195 : ℕ := 16897647091990396928

def GT196 : ℕ := 17188138099490717824

def GT197 : ℕ := 3901267968

def GT198 : ℕ := 4205504648

def GT199 : ℕ := 59552

def GT200 : ℕ := 64232

set_option maxRecDepth 100000 in
theorem gn190_3 : LBZ 4 (ttZ 4 GT199) (ttZ 4 GT200) 3 :=
  rR2 0 1 (rT gn43_1 (by decide +kernel))
    (rT gn24_1 (by decide +kernel))
    5 0 [1, 2, 4, 5] 7 0 2 0 2 (by decide +kernel)

def GT201 : ℕ := 61160

set_option maxRecDepth 100000 in
theorem gn191_3 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT201) 3 :=
  rR2 0 1 (rT gn58_1 (by decide +kernel))
    (rT gn40_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 7 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn192_4 : LBZ 4 (ttZ 4 GT199) (ttZ 4 GT200) 4 :=
  mergeIZ (n := 3) _ _ 2 gn190_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 1, 1, 1].getD (2 * i + c.toNat) 0) (fun i c => [7, 2, 3, 3, 7, 1, 5, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 10, 4, 4, 10, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT199) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 0 false z)) gn43_1 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT199) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 0 true z)) gn24_1 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT199) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 1 false z)) 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT199) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 1 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT199) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 2 false z)) gn58_1 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT199) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 2 true z)) gn40_1 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT199) (insZ 3 false z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 3 false z)) 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT199) (insZ 3 true z)) (Ψ := fun z => (ttZ 4 GT200) (insZ 3 true z)) 1 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 2, 3] 1 0 (by decide +kernel))
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    [(1, 3, true, false, false), (1, 3, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (rR 1 false 3 (rT gn191_3 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 3 0 (by decide +kernel))
      · exact (rR 1 false 3 (rT gn191_3 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 3 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn193_5 : LBZ 5 (ttZ 5 GT197) (ttZ 5 GT198) 5 :=
  rE 2 true 4 (rT gn192_4 (by decide +kernel))
    13 0 [1, 2, 4, 8, 13] 5 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn194_6 : LBZ 6 (ttZ 6 GT195) (ttZ 6 GT196) 6 :=
  rE 1 true 5 (rT gn193_5 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 13 0 19 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn195_7 : LBZ 7 (ttZ 7 GT193) (ttZ 7 GT194) 7 :=
  rE 1 false 6 (rT gn194_6 (by decide +kernel))
    49 0 [1, 2, 4, 8, 16, 32, 49] 25 0 33 (by decide +kernel)

def GT202 : ℕ := 18369242422497509376

def GT203 : ℕ := 18441865175526844584

set_option maxRecDepth 100000 in
theorem gn196_6 : LBZ 6 (ttZ 6 GT202) (ttZ 6 GT203) 6 :=
  rE 1 false 5 (rT gn193_5 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 13 0 24 (by decide +kernel)

def GT204 : ℕ := 17063198390268985344

def GT205 : ℕ := 17072205730935515272

def GT206 : ℕ := 2827485184

def GT207 : ℕ := 2829625480

set_option maxRecDepth 100000 in
theorem gn197_3 : LBZ 5 (ttZ 5 GT206) (ttZ 5 GT207) 3 :=
  rE 0 true 2 (rT gn155_2 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 9 0 9 (by decide +kernel)

def GT208 : ℕ := 3972792320

def GT209 : ℕ := 3974950092

set_option maxRecDepth 100000 in
theorem gn198_3 : LBZ 5 (ttZ 5 GT208) (ttZ 5 GT209) 3 :=
  rE 0 true 2 (rT gn155_2 (by decide +kernel))
    18 0 [1, 29, 4, 8, 16] 9 0 14 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn199_5 : LBZ 6 (ttZ 6 GT204) (ttZ 6 GT205) 5 :=
  rR2 4 3 (rT gn197_3 (by decide +kernel))
    (rT gn198_3 (by decide +kernel))
    35 0 [1, 2, 4, 8, 16, 32] 19 0 18 0 18 (by decide +kernel)

def GT210 : ℕ := 18369805235023118336

def GT211 : ℕ := 18374308973503228040

def GT212 : ℕ := 3934300672

def GT213 : ℕ := 4001950336

set_option maxRecDepth 100000 in
theorem gn200_5 : LBZ 5 (ttZ 5 GT212) (ttZ 5 GT213) 5 :=
  rE 1 true 4 (rT gn192_4 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 5 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn201_6 : LBZ 6 (ttZ 6 GT210) (ttZ 6 GT211) 6 :=
  rE 1 false 5 (rT gn200_5 (by decide +kernel))
    17 0 [1, 2, 4, 8, 16, 17] 9 0 17 (by decide +kernel)

def GT214 : ℕ := 18369880293871583232

def GT215 : ℕ := 18374384032351710412

set_option maxRecDepth 100000 in
theorem gn202_6 : LBZ 6 (ttZ 6 GT214) (ttZ 6 GT215) 6 :=
  rE 1 false 5 (rT gn200_5 (by decide +kernel))
    17 0 [1, 17, 4, 8, 16, 17] 9 0 16 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn203_8 : LBZ 7 (ttZ 7 GT193) (ttZ 7 GT194) 8 :=
  mergeIZ (n := 6) _ _ 6 gn195_7
    49 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16, 32, 49].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 6, 0, 5, 6, 5, 7, 5, 6, 0, 6, 0, 7].getD (2 * i + c.toNat) 0) (fun i c => [49, 24, 25, 25, 25, 25, 25, 25, 35, 17, 35, 17, 49, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 66, 48, 52, 48, 56, 48, 48, 66, 48, 66, 66, 48, 65, 0, 0, 0, 100, 0, 73, 0, 81, 0, 96, 0, 65, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 73, 0, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 66, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 7 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT193) (insZ 1 false z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 1 false z)) gn194_6 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 7 GT193) (insZ 2 false z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 2 false z)) 2 false 5 (rR 4 true 5 (rT gn4_5 (by decide +kernel)) 13 0 [1, 2, 4, 8, 13] 3 0 (by decide +kernel)) 25 0 [1, 2, 4, 8, 16, 25] 13 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT193) (insZ 2 true z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 2 true z)) gn196_6 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 7 GT193) (insZ 3 false z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 3 false z)) 2 false 5 (rR 4 true 5 (rT gn4_5 (by decide +kernel)) 13 0 [1, 2, 4, 8, 13] 3 0 (by decide +kernel)) 25 0 [1, 2, 4, 8, 16, 25] 13 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 7 GT193) (insZ 3 true z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 3 true z)) 5 true 7 (rT gn7_7 (by decide +kernel)) 25 0 [1, 2, 4, 8, 16, 25] 3 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT193) (insZ 4 false z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 4 false z)) gn199_5 (by decide +kernel))
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT193) (insZ 4 true z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 4 true z)) gn201_6 (by decide +kernel))
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT193) (insZ 5 true z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 5 true z)) gn202_6 (by decide +kernel))
      | ⟨6, _⟩, false => r0
      | ⟨6, _⟩, true => (rR (Φ := fun z => (ttZ 7 GT193) (insZ 6 true z)) (Ψ := fun z => (ttZ 7 GT194) (insZ 6 true z)) 3 true 7 (rT gn7_7 (by decide +kernel)) 3 0 [1, 2, 3, 3, 3, 3] 3 0 (by decide +kernel))
      | ⟨_ + 7, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT216 : ℕ := 338947557194806784085223304505176621056

def GT217 : ℕ := 338947559730146670758495202630682847368

def GT218 : ℕ := 17185877469282959360

def GT219 : ℕ := 17188138099557826688

def GT220 : ℕ := 4001426944

def GT221 : ℕ := 4001951360

set_option maxRecDepth 100000 in
theorem gn204_3 : LBZ 5 (ttZ 5 GT220) (ttZ 5 GT221) 3 :=
  rE 0 true 2 (rT gn61_2 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn205_4 : LBZ 5 (ttZ 5 GT220) (ttZ 5 GT221) 4 :=
  slockIZ (n := 4) _ _ 2 (fun i : Fin 5 => [true, true, false, true, false].getD i false) (fun i : Fin 5 => [true, true, true, false, true].getD i false) gn204_3
    (fun k hk => match k, hk with
      | ⟨0, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 0 true z)) gn61_2 (by decide +kernel))
      | ⟨1, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 1 true z)) gn61_2 (by decide +kernel))
      | ⟨2, _⟩, hk => by simp at hk
      | ⟨3, _⟩, _ => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 3 false z)) gn117_2 (by decide +kernel))
      | ⟨4, _⟩, hk => by simp at hk
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    (fun k => [4, 4, 0, 15, 0].getD k 0) (fun k => [0, 0, 0, 0, 0].getD k 0) (by decide +kernel) (by decide +kernel)
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel) (fun k => [8, 8, 0, 21, 0].getD k 0) (by decide +kernel) 0 (by decide +kernel)
    (fun u v => [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 5 + v) 0) (by decide +kernel)

def GT222 : ℕ := 17185997865806261760

def GT223 : ℕ := 18446744008992026240

def GT224 : ℕ := 4176539888

def GT225 : ℕ := 4294769400

set_option maxRecDepth 100000 in
theorem gn206_1 : LBZ 5 (ttZ 5 GT224) (ttZ 5 GT225) 1 :=
  r1 4 0 [1, 2, 27, 4, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn207_3 : LBZ 6 (ttZ 6 GT222) (ttZ 6 GT223) 3 :=
  rR2 0 1 (rR 1 false 1 (rR 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 3 0 (by decide +kernel))
    (rT gn206_1 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9, 9] 5 0 4 0 4 (by decide +kernel)

def GT226 : ℕ := 65512

set_option maxRecDepth 100000 in
theorem gn208_2 : LBZ 4 (ttZ 4 GT90) (ttZ 4 GT226) 2 :=
  rE 0 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    5 0 [1, 2, 4, 5] 3 0 2 (by decide +kernel)

def GT227 : ℕ := 17938102229399502848

def GT228 : ℕ := 18445883091680272544

set_option maxRecDepth 100000 in
theorem gn209_2 : LBZ 4 (ttZ 4 GT43) (ttZ 4 GT157) 2 :=
  rE 1 false 1 (rT gn158_1 (by decide +kernel))
    2 0 [1, 13, 2, 2] 7 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn210_3 : LBZ 6 (ttZ 6 GT227) (ttZ 6 GT228) 3 :=
  rE 5 true 2 (rR 0 true 2 (rT gn209_2 (by decide +kernel)) 4 0 [1, 2, 27, 4, 4] 2 0 (by decide +kernel))
    36 0 [1, 2, 4, 8, 16, 32] 4 0 4 (by decide +kernel)

def GT229 : ℕ := 17938102232228602016

def GT230 : ℕ := 18446744073709330592

set_option maxRecDepth 100000 in
theorem gn211_3 : LBZ 6 (ttZ 6 GT229) (ttZ 6 GT230) 3 :=
  rE 0 true 2 (rR 4 false 2 (rT gn209_2 (by decide +kernel)) 2 0 [1, 13, 2, 2, 2] 2 0 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5, 5] 2 0 2 (by decide +kernel)

def GT231 : ℕ := 17938102232094384288

def GT232 : ℕ := 18445894121156288672

def GT233 : ℕ := 3972844748

def GT234 : ℕ := 4278124236

set_option maxRecDepth 100000 in
theorem gn212_1 : LBZ 5 (ttZ 5 GT233) (ttZ 5 GT234) 1 :=
  r1 2 0 [1, 29, 2, 2, 2] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn213_3 : LBZ 6 (ttZ 6 GT231) (ttZ 6 GT232) 3 :=
  rR2 0 1 (rR 0 false 1 (rR 1 false 1 (rR 1 false 1 (rT gn32_1 (by decide +kernel)) 5 0 [1, 2, 4] 3 0 (by decide +kernel)) 9 0 [1, 2, 4, 8] 5 0 (by decide +kernel)) 18 0 [1, 2, 4, 8, 16] 9 0 (by decide +kernel))
    (rT gn212_1 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5, 5] 18 0 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn214_4 : LBZ 6 (ttZ 6 GT222) (ttZ 6 GT223) 4 :=
  mergeIZ (n := 5) _ _ 2 gn207_3
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9, 9].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 2, 2, 0, 1, 2, 2, 2, 1].getD (2 * i + c.toNat) 0) (fun i c => [5, 4, 5, 4, 5, 5, 31, 1, 9, 9, 9, 9].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 8, 12, 8, 8, 0, 24, 8, 0, 8, 0, 0, 0, 0, 12, 8, 8, 0, 24, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 17, 1, 33, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 0 false z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 0 false z)) 1 false 1 (rR 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT222) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 0 true z)) gn206_1 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 1 false z)) 1 false 1 (rR 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT222) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 1 true z)) gn206_1 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 2 false z)) 3 false 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 2 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 2 true z)) 3 true 2 (rT gn208_2 (by decide +kernel)) 5 0 [1, 2, 4, 5, 5] 5 0 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 3 true z)) 2 false 1 (rR 2 false 1 (rR 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel)) 1 0 [2, 1, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 4 false z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 4 false z)) 2 false 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9] 5 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 4 true z)) 2 true 2 (rT gn208_2 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9] 5 0 (by decide +kernel))
      | ⟨5, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 5 false z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 5 false z)) 2 false 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9] 5 0 (by decide +kernel))
      | ⟨5, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT222) (insZ 5 true z)) (Ψ := fun z => (ttZ 6 GT223) (insZ 5 true z)) 0 true 1 (rR 0 true 1 (rT gn24_1 (by decide +kernel)) 4 0 [1, 4, 11, 4] 2 0 (by decide +kernel)) 9 0 [1, 2, 9, 23, 9] 4 0 (by decide +kernel))
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(0, 1, false, false, false), (0, 3, true, false, true), (1, 3, true, false, true), (0, 5, false, false, false), (1, 5, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact (rR 0 false 3 (rT gn210_3 (by decide +kernel)) 72 0 [1, 2, 4, 8, 16, 32, 64] 36 0 (by decide +kernel))
      · exact (rR 0 false 3 (rT gn211_3 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 1 false 3 (rT gn211_3 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9, 9] 5 0 (by decide +kernel))
      · exact (rR 0 false 3 (rT gn213_3 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10, 10] 5 0 (by decide +kernel))
      · exact (rR 1 false 3 (rT gn213_3 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9, 9, 9] 5 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn215_5 : LBZ 5 (ttZ 5 GT220) (ttZ 5 GT221) 5 :=
  mergeIZ (n := 4) _ _ 3 gn205_4
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [0, 2, 0, 2, 2, 4, 2, 0, 2, 4].getD (2 * i + c.toNat) 0) (fun i c => [5, 4, 5, 4, 5, 5, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 8, 12, 8, 8, 22, 22, 8, 0, 8, 0, 0, 12, 8, 8, 21, 21, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 0 true z)) gn61_2 (by decide +kernel))
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 1 true z)) gn61_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT220) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 2 false z)) 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT220) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 2 true z)) 3 true 4 (rT gn1_4 (by decide +kernel)) 5 0 [1, 2, 4, 5] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT220) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 3 false z)) gn117_2 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT220) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 4 false z)) 2 false 2 (rT gn20_2 (by decide +kernel)) 9 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT220) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT221) (insZ 4 true z)) 2 true 4 (rT gn1_4 (by decide +kernel)) 7 0 [1, 2, 4, 7] 3 0 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 1, true, true, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rT gn214_4 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn216_6 : LBZ 6 (ttZ 6 GT218) (ttZ 6 GT219) 6 :=
  rE 3 true 5 (rT gn215_5 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 9 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn217_7 : LBZ 7 (ttZ 7 GT216) (ttZ 7 GT217) 7 :=
  rE 1 false 6 (rT gn216_6 (by decide +kernel))
    49 0 [1, 2, 4, 8, 16, 32, 49] 25 0 33 (by decide +kernel)

def GT235 : ℕ := 18360199902773903360

def GT236 : ℕ := 18369242423920199816

set_option maxRecDepth 100000 in
theorem gn218_6 : LBZ 6 (ttZ 6 GT235) (ttZ 6 GT236) 6 :=
  rE 2 false 5 (rR 4 true 5 (rT gn4_5 (by decide +kernel)) 13 0 [1, 2, 4, 8, 13] 3 0 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 13 0 12 (by decide +kernel)

def GT237 : ℕ := 18374308835997908992

def GT238 : ℕ := 18374308973504276616

set_option maxRecDepth 100000 in
theorem gn219_6 : LBZ 6 (ttZ 6 GT237) (ttZ 6 GT238) 6 :=
  rE 1 false 5 (rT gn215_5 (by decide +kernel))
    17 0 [1, 2, 4, 8, 16, 17] 9 0 17 (by decide +kernel)

def GT239 : ℕ := 18374383894846373888

def GT240 : ℕ := 18374384032352758988

set_option maxRecDepth 100000 in
theorem gn220_6 : LBZ 6 (ttZ 6 GT239) (ttZ 6 GT240) 6 :=
  rE 1 false 5 (rT gn215_5 (by decide +kernel))
    17 0 [1, 17, 4, 8, 16, 17] 9 0 16 (by decide +kernel)

def GT241 : ℕ := 115337877024319017919020574267878767487677850296619022680741389974605169426432

def GT242 : ℕ := 115791957582698520277992947480942409257405787122226697066851847485571757287560

def GT243 : ℕ := 338946172628953477280791969792880803840

def GT244 : ℕ := 340280595458452393985931363851807139976

def GT245 : ℕ := 17185997861813223424

def GT246 : ℕ := 18413248005727121024

set_option maxRecDepth 100000 in
theorem gn221_3 : LBZ 6 (ttZ 6 GT245) (ttZ 6 GT246) 3 :=
  rE 0 true 2 (rR 4 true 2 (rT gn61_2 (by decide +kernel)) 20 0 [1, 2, 27, 8, 16] 4 0 (by decide +kernel))
    41 0 [1, 2, 4, 8, 16, 32] 20 0 27 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn222_1 : LBZ 4 (ttZ 4 GT89) (ttZ 4 GT39) 1 :=
  r1 13 0 [1, 2, 4, 8] (by decide +kernel)

def GT247 : ℕ := 4287168384

set_option maxRecDepth 100000 in
theorem gn223_3 : LBZ 5 (ttZ 5 GT220) (ttZ 5 GT247) 3 :=
  rE 0 true 2 (rT gn61_2 (by decide +kernel))
    9 0 [1, 2, 4, 23, 9] 4 0 11 (by decide +kernel)

def GT248 : ℕ := 17937837319858946048

def GT249 : ℕ := 18445899635641852064

set_option maxRecDepth 100000 in
theorem gn224_3 : LBZ 6 (ttZ 6 GT248) (ttZ 6 GT249) 3 :=
  rE 4 true 2 (rR 0 true 2 (rT gn209_2 (by decide +kernel)) 4 0 [1, 2, 27, 4, 4] 2 0 (by decide +kernel))
    20 0 [1, 2, 4, 8, 16, 20] 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn225_4 : LBZ 6 (ttZ 6 GT245) (ttZ 6 GT246) 4 :=
  mergeIZ (n := 5) _ _ 2 gn221_3
    41 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16, 32].getD i 0) (by decide +kernel)
    (fun i c => [1, 2, 1, 2, 1, 3, 2, 0, 1, 3, 0, 3].getD (2 * i + c.toNat) 0) (fun i c => [21, 20, 21, 20, 21, 21, 31, 17, 25, 23, 0, 9].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 0 false z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 0 false z)) 1 false 1 (rR 2 false 1 (rT gn43_1 (by decide +kernel)) 11 0 [1, 2, 4, 8] 7 0 (by decide +kernel)) 21 0 [1, 2, 4, 8, 16] 11 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 0 true z)) 4 true 2 (rT gn61_2 (by decide +kernel)) 20 0 [1, 2, 27, 8, 16] 4 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 1 false z)) 1 false 1 (rR 2 false 1 (rT gn43_1 (by decide +kernel)) 11 0 [1, 2, 4, 8] 7 0 (by decide +kernel)) 21 0 [1, 2, 4, 8, 16] 11 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 1 true z)) 4 true 2 (rT gn61_2 (by decide +kernel)) 20 0 [1, 2, 27, 8, 16] 4 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 2 false z)) 3 false 1 (rT gn222_1 (by decide +kernel)) 21 0 [1, 2, 4, 8, 16] 13 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 2 true z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 2 true z)) 3 true 3 (rT gn138_3 (by decide +kernel)) 21 0 [1, 2, 4, 8, 16] 11 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 3 false z)) 4 true 2 (rT gn117_2 (by decide +kernel)) 31 0 [1, 2, 4, 8, 16] 15 0 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 4 false z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 4 false z)) 2 false 1 (rT gn222_1 (by decide +kernel)) 25 0 [1, 2, 4, 8, 16] 13 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT245) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 4 true z)) 2 true 3 (rT gn138_3 (by decide +kernel)) 23 0 [1, 2, 4, 8, 16] 11 0 (by decide +kernel))
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT245) (insZ 5 true z)) (Ψ := fun z => (ttZ 6 GT246) (insZ 5 true z)) gn223_3 (by decide +kernel))
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(0, 1, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 0 false 3 (rT gn224_3 (by decide +kernel)) 40 0 [1, 2, 4, 8, 16, 32, 40] 20 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn226_5 : LBZ 7 (ttZ 7 GT243) (ttZ 7 GT244) 5 :=
  rE 1 false 4 (rT gn225_4 (by decide +kernel))
    50 0 [1, 2, 4, 8, 16, 32, 50] 41 0 24 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn227_7 : LBZ 8 (ttZ 8 GT241) (ttZ 8 GT242) 7 :=
  rR2 4 5 (rR 6 true 5 (rT gn199_5 (by decide +kernel)) 50 0 [1, 2, 4, 8, 16, 32, 50] 35 0 (by decide +kernel))
    (rT gn226_5 (by decide +kernel))
    98 0 [1, 2, 4, 8, 16, 32, 64, 98] 50 0 50 0 81 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn228_8 : LBZ 7 (ttZ 7 GT216) (ttZ 7 GT217) 8 :=
  mergeIZ (n := 6) _ _ 6 gn217_7
    49 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16, 32, 49].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 6, 0, 5, 0, 6, 6, 5, 6, 0, 6, 0, 7].getD (2 * i + c.toNat) 0) (fun i c => [26, 24, 25, 25, 25, 24, 25, 25, 35, 17, 35, 17, 49, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 66, 48, 70, 48, 56, 48, 48, 66, 48, 66, 66, 48, 65, 0, 0, 0, 100, 0, 73, 0, 81, 0, 96, 0, 65, 0, 73, 48, 0, 0, 0, 0, 56, 48, 48, 73, 48, 73, 73, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 20, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 7 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT216) (insZ 1 false z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 1 false z)) gn216_6 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 7 GT216) (insZ 2 false z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 2 false z)) 2 false 5 (rR 4 true 5 (rT gn4_5 (by decide +kernel)) 13 0 [1, 2, 4, 8, 13] 3 0 (by decide +kernel)) 25 0 [1, 2, 4, 8, 16, 25] 13 0 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT216) (insZ 3 false z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 3 false z)) gn218_6 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 7 GT216) (insZ 3 true z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 3 true z)) 5 true 6 (rT (rW 6 gn7_7 (by decide)) (by decide +kernel)) 25 0 [1, 2, 4, 8, 16, 25] 3 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT216) (insZ 4 false z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 4 false z)) gn199_5 (by decide +kernel))
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT216) (insZ 4 true z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 4 true z)) gn219_6 (by decide +kernel))
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT216) (insZ 5 true z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 5 true z)) gn220_6 (by decide +kernel))
      | ⟨6, _⟩, false => r0
      | ⟨6, _⟩, true => (rR (Φ := fun z => (ttZ 7 GT216) (insZ 6 true z)) (Ψ := fun z => (ttZ 7 GT217) (insZ 6 true z)) 3 true 7 (rT gn7_7 (by decide +kernel)) 3 0 [1, 2, 3, 3, 3, 3] 3 0 (by decide +kernel))
      | ⟨_ + 7, h⟩, _ => absurd h (by omega))
    [(0, 2, false, true, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rT gn227_7 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn229_10 : LBZ 8 (ttZ 8 GT191) (ttZ 8 GT192) 10 :=
  rR2 4 8 (rT gn203_8 (by decide +kernel))
    (rT gn228_8 (by decide +kernel))
    97 0 [1, 2, 4, 8, 16, 32, 64, 97] 49 0 49 0 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn230_11 : LBZ 9 (ttZ 9 GT189) (ttZ 9 GT190) 11 :=
  rE 1 true 10 (rT gn229_10 (by decide +kernel))
    193 0 [1, 2, 4, 8, 16, 32, 64, 128, 193] 97 0 116 (by decide +kernel)

def GT250 : ℕ := 115330935116119588957809986876984345354275775111306244212895551193678356676608

def GT251 : ℕ := 115330935116119588957809986876984345354297459771993074628705339805637093130368

def GT252 : ℕ := 338947559730146670758183067992742428672

def GT253 : ℕ := 338947559730146670758490663846146508936

def GT254 : ℕ := 18369242423651764360

set_option maxRecDepth 100000 in
theorem gn231_8 : LBZ 6 (ttZ 6 GT202) (ttZ 6 GT254) 8 :=
  rE 5 true 7 (rT gn7_7 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 3 0 5 (by decide +kernel)

def GT255 : ℕ := 18369242423839686656

set_option maxRecDepth 100000 in
theorem gn232_8 : LBZ 6 (ttZ 6 GT255) (ttZ 6 GT236) 8 :=
  rE 5 true 7 (rT gn7_7 (by decide +kernel))
    25 0 [1, 2, 4, 8, 16, 25] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn233_10 : LBZ 7 (ttZ 7 GT252) (ttZ 7 GT253) 10 :=
  rR2 3 8 (rT gn231_8 (by decide +kernel))
    (rT gn232_8 (by decide +kernel))
    49 0 [1, 2, 4, 8, 16, 32, 49] 25 0 25 0 28 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn234_11 : LBZ 8 (ttZ 8 GT250) (ttZ 8 GT251) 11 :=
  rE 1 true 10 (rT gn233_10 (by decide +kernel))
    97 0 [1, 2, 4, 8, 16, 32, 64, 97] 49 0 60 (by decide +kernel)

def GT256 : ℕ := 13354409930862486218049811192768199010838685139658741511051120205972958745475446281645847798081356801091299380254286730063953210588622141846045507488612480

def GT257 : ℕ := 13407807929942597099565340344338923202069352957175060100135911270690543533469355854667259951766347888155794822475470875758864773408297400867169112330109056

def GT258 : ℕ := 115338002179580765939835287803614973981897906900743381528602981132755219818632

def GT259 : ℕ := 115792089236979273224513146789846867742619640012137160975200744892512829221000

def GT260 : ℕ := 338864480445070226843298244266801277064

def GT261 : ℕ := 340282302033073349172921858171276404872

def GT262 : ℕ := 18369242423888750760

def GT263 : ℕ := 18445899635876473000

def GT264 : ℕ := 3901278344

def GT265 : ℕ := 4244433032

set_option maxRecDepth 100000 in
theorem gn235_3 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT167) 3 :=
  rR2 0 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 0 1 (by decide +kernel)

def GT266 : ℕ := 60040

set_option maxRecDepth 100000 in
theorem gn236_3 : LBZ 4 (ttZ 4 GT266) (ttZ 4 GT201) 3 :=
  rR2 0 1 (rT gn58_1 (by decide +kernel))
    (rR 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel))
    3 0 [1, 2, 3, 3] 7 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn237_4 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT167) 4 :=
  mergeIZ (n := 3) _ _ 2 gn235_3
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 1, 0, 1].getD (2 * i + c.toNat) 0) (fun i c => [3, 1, 7, 1, 3, 2, 3, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 2, 0, 0, 2, 0, 2, 0, 4, 0, 0, 4, 1, 9, 1, 9, 0, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 0 false z)) 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 0 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT158) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 1 false z)) gn43_1 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 1 true z)) 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 2 false z)) 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT158) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 2 true z)) gn24_1 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 3 true z)) (Ψ := fun z => (ttZ 4 GT167) (insZ 3 true z)) 0 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [1, 5, 3] 1 0 (by decide +kernel))
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    [(0, 3, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 0 false 3 (rT gn236_3 (by decide +kernel)) 6 0 [1, 2, 4, 6, 6] 3 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn238_5 : LBZ 5 (ttZ 5 GT264) (ttZ 5 GT265) 5 :=
  rE 3 true 4 (rT gn237_4 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn239_6 : LBZ 6 (ttZ 6 GT262) (ttZ 6 GT263) 6 :=
  rE 1 false 5 (rT gn238_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 3 0 1 (by decide +kernel)

def GT267 : ℕ := 3968388232

def GT268 : ℕ := 4244434056

set_option maxRecDepth 100000 in
theorem gn240_3 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT226) 3 :=
  rR2 0 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    (rT gn40_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn241_4 : LBZ 5 (ttZ 5 GT267) (ttZ 5 GT268) 4 :=
  rE 2 true 3 (rT gn240_3 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 13 (by decide +kernel)

def GT269 : ℕ := 60584

set_option maxRecDepth 100000 in
theorem gn242_4 : LBZ 4 (ttZ 4 GT269) (ttZ 4 GT269) 4 :=
  rR2 2 2 (rT gn29_2 (by decide +kernel))
    (rT gn134_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 0 1 (by decide +kernel)

def GT270 : ℕ := 4272487592

def GT271 : ℕ := 4294966952

set_option maxRecDepth 100000 in
theorem gn243_4 : LBZ 5 (ttZ 5 GT270) (ttZ 5 GT271) 4 :=
  rE 1 false 3 (rT gn240_3 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 1 (by decide +kernel)

def GT272 : ℕ := 4276944108

def GT273 : ℕ := 4294770412

set_option maxRecDepth 100000 in
theorem gn244_5 : LBZ 5 (ttZ 5 GT272) (ttZ 5 GT273) 5 :=
  rE 1 false 4 (rT gn237_4 (by decide +kernel))
    2 0 [1, 5, 2, 2, 2] 3 0 0 (by decide +kernel)

def GT274 : ℕ := 4243368104

set_option maxRecDepth 100000 in
theorem gn245_5 : LBZ 5 (ttZ 5 GT274) (ttZ 5 GT3) 5 :=
  rE 3 false 4 (rT gn242_4 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 12 (by decide +kernel)

def GT275 : ℕ := 338852713821403892354727435668401422336

def GT276 : ℕ := 340266789792654989396371736698131622056

def GT277 : ℕ := 18350194483628395520

def GT278 : ℕ := 18446743700047396520

def GT279 : ℕ := 3905421312

def GT280 : ℕ := 4294508520

set_option maxRecDepth 100000 in
theorem gn246_3 : LBZ 5 (ttZ 5 GT279) (ttZ 5 GT280) 3 :=
  rR2 0 1 (rR 2 false 1 (rT gn43_1 (by decide +kernel)) 11 0 [1, 2, 11, 8] 7 0 (by decide +kernel))
    (rR 3 true 1 (rT gn40_1 (by decide +kernel)) 9 0 [14, 9, 9, 8] 1 0 (by decide +kernel))
    19 0 [1, 2, 4, 19, 16] 11 0 9 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn247_4 : LBZ 6 (ttZ 6 GT277) (ttZ 6 GT278) 4 :=
  rE 1 false 3 (rT gn246_3 (by decide +kernel))
    10 0 [1, 2, 4, 8, 10, 10] 19 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn248_6 : LBZ 7 (ttZ 7 GT275) (ttZ 7 GT276) 6 :=
  rR2 3 4 (rR 4 false 4 (rR 4 true 4 (rT gn242_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10] 3 0 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10, 10] 10 0 (by decide +kernel))
    (rT gn247_4 (by decide +kernel))
    18 0 [1, 2, 4, 8, 16, 18, 18] 10 0 10 0 44 (by decide +kernel)

def GT281 : ℕ := 18369242423886610432

def GT282 : ℕ := 18445896337341589672

def GT283 : ℕ := 4276944076

set_option maxRecDepth 100000 in
theorem gn249_4 : LBZ 5 (ttZ 5 GT283) (ttZ 5 GT273) 4 :=
  rE 1 false 3 (rT gn169_3 (by decide +kernel))
    2 0 [1, 12, 2, 2, 2] 6 0 0 (by decide +kernel)

def GT284 : ℕ := 64748

set_option maxRecDepth 100000 in
theorem gn250_2 : LBZ 4 (ttZ 4 GT43) (ttZ 4 GT284) 2 :=
  rE 1 false 1 (rT gn43_1 (by decide +kernel))
    2 0 [1, 13, 2, 2] 7 0 0 (by decide +kernel)

def GT285 : ℕ := 4276808426

def GT286 : ℕ := 4278124266

set_option maxRecDepth 100000 in
theorem gn251_4 : LBZ 5 (ttZ 5 GT285) (ttZ 5 GT286) 4 :=
  rE 0 false 3 (rT gn191_3 (by decide +kernel))
    1 0 [6, 1, 1, 1, 1] 3 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn252_5 : LBZ 5 (ttZ 5 GT283) (ttZ 5 GT273) 5 :=
  mergeIZ (n := 4) _ _ 3 gn249_4
    2 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 12, 2, 2, 2].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 3, 0, 2, 2, 2, 2, 2, 2].getD (2 * i + c.toNat) 0) (fun i c => [1, 1, 6, 0, 2, 2, 2, 2, 2, 2].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 8, 0, 16, 0, 17, 8, 0, 0, 0, 0, 8, 17, 17, 8, 17, 4, 0, 0, 0, 0, 0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT283) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 0 false z)) 3 false 2 (rT gn134_2 (by decide +kernel)) 1 0 [6, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT283) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 0 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 1 0 [6, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT283) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 1 false z)) gn169_3 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT283) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 2 false z)) gn250_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT283) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 2 true z)) gn91_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT283) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 3 false z)) gn250_2 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT283) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 3 true z)) gn91_2 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT283) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 4 false z)) 0 false 2 (rT gn134_2 (by decide +kernel)) 2 0 [1, 12, 2, 2] 1 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT283) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT273) (insZ 4 true z)) 0 true 2 (rT gn27_2 (by decide +kernel)) 2 0 [1, 5, 2, 2] 1 0 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(0, 4, true, false, false), (0, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (rR 0 false 4 (rT gn251_4 (by decide +kernel)) 2 0 [1, 12, 2, 2, 2, 2] 1 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn251_4 (by decide +kernel)) 2 0 [1, 12, 2, 2, 2, 2] 1 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn253_6 : LBZ 6 (ttZ 6 GT281) (ttZ 6 GT282) 6 :=
  rE 4 true 5 (rT gn252_5 (by decide +kernel))
    18 0 [1, 2, 4, 8, 16, 18] 2 0 2 (by decide +kernel)

def GT287 : ℕ := 18369882639986387456

def GT288 : ℕ := 18374403832151992832

def GT289 : ℕ := 4277070570

set_option maxRecDepth 100000 in
theorem gn254_4 : LBZ 5 (ttZ 5 GT289) (ttZ 5 GT286) 4 :=
  rE 0 false 3 (rT gn236_3 (by decide +kernel))
    1 0 [6, 1, 1, 1, 1] 3 0 0 (by decide +kernel)

def GT290 : ℕ := 60074

set_option maxRecDepth 100000 in
theorem gn255_2 : LBZ 4 (ttZ 4 GT290) (ttZ 4 GT152) 2 :=
  rE 0 false 1 (rT gn58_1 (by decide +kernel))
    1 0 [14, 1, 1, 1] 7 0 0 (by decide +kernel)

def GT291 : ℕ := 65258

set_option maxRecDepth 100000 in
theorem gn256_2 : LBZ 3 (ttZ 3 GT63) (ttZ 3 GT5) 2 :=
  rE 0 true 1 (rT gn33_1 (by decide +kernel))
    3 0 [1, 2, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn257_3 : LBZ 4 (ttZ 4 GT152) (ttZ 4 GT291) 3 :=
  rE 0 false 2 (rT gn256_2 (by decide +kernel))
    1 0 [6, 1, 1, 1] 3 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn258_5 : LBZ 5 (ttZ 5 GT289) (ttZ 5 GT286) 5 :=
  mergeIZ (n := 4) _ _ 3 gn254_4
    1 0 (by decide +kernel) (by decide +kernel) (fun i => [6, 1, 1, 1, 1].getD i 0) (by decide +kernel)
    (fun i c => [3, 0, 2, 2, 2, 2, 3, 2, 0, 2].getD (2 * i + c.toNat) 0) (fun i c => [3, 0, 1, 1, 1, 1, 1, 1, 1, 1].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 2, 0, 4, 0, 8, 0, 16, 0, 0, 0, 0, 0, 4, 16, 24, 4, 16, 4, 0, 0, 0, 0, 0, 0, 24, 2, 24, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT289) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 0 false z)) gn236_3 (by decide +kernel))
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT289) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 1 false z)) gn255_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT289) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 1 true z)) 2 false 2 (rT gn27_2 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT289) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 2 false z)) 2 false 2 (rT gn134_2 (by decide +kernel)) 1 0 [10, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT289) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 2 true z)) gn113_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT289) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 3 false z)) gn257_3 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT289) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 3 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 1 0 [6, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT289) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT286) (insZ 4 true z)) 3 true 2 (rT gn27_2 (by decide +kernel)) 1 0 [2, 1, 1, 1] 1 0 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(3, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 3 false 4 (rT gn251_4 (by decide +kernel)) 1 0 [6, 1, 1, 1, 1, 1] 1 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn259_6 : LBZ 6 (ttZ 6 GT287) (ttZ 6 GT288) 6 :=
  rE 3 true 5 (rT gn258_5 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9, 9] 1 0 1 (by decide +kernel)

def GT292 : ℕ := 18369242423081339016

def GT293 : ℕ := 18441302216983488680

def GT294 : ℕ := 3901227008

def GT295 : ℕ := 4171819144

set_option maxRecDepth 100000 in
theorem gn260_4 : LBZ 5 (ttZ 5 GT294) (ttZ 5 GT295) 4 :=
  rE 3 true 3 (rT gn138_3 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 11 0 14 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn261_5 : LBZ 6 (ttZ 6 GT292) (ttZ 6 GT293) 5 :=
  rE 1 false 4 (rT gn260_4 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 19 0 1 (by decide +kernel)

def GT296 : ℕ := 4238929032

set_option maxRecDepth 100000 in
theorem gn262_3 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT200) 3 :=
  rR2 0 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
    (rT gn40_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn263_4 : LBZ 5 (ttZ 5 GT267) (ttZ 5 GT296) 4 :=
  rE 2 true 3 (rT gn262_3 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 13 (by decide +kernel)

def GT297 : ℕ := 4276931788

def GT298 : ℕ := 4293721836

set_option maxRecDepth 100000 in
theorem gn264_4 : LBZ 5 (ttZ 5 GT297) (ttZ 5 GT298) 4 :=
  rE 1 false 3 (rT gn138_3 (by decide +kernel))
    2 0 [1, 21, 2, 2, 2] 11 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn265_6 : LBZ 6 (ttZ 6 GT292) (ttZ 6 GT293) 6 :=
  slockIZ (n := 5) _ _ 4 (fun i : Fin 6 => [false, true, true, true, true, false].getD i false) (fun i : Fin 6 => [true, false, false, false, true, true].getD i false) gn261_5
    (fun k hk => match k, hk with
      | ⟨0, _⟩, hk => by simp at hk
      | ⟨1, _⟩, _ => (rT (Φ := fun z => (ttZ 6 GT292) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT293) (insZ 1 false z)) gn260_4 (by decide +kernel))
      | ⟨2, _⟩, _ => (rT (Φ := fun z => (ttZ 6 GT292) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT293) (insZ 2 false z)) gn263_4 (by decide +kernel))
      | ⟨3, _⟩, _ => (rR (Φ := fun z => (ttZ 6 GT292) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT293) (insZ 3 false z)) 4 true 4 (rT gn242_4 (by decide +kernel)) 3 0 [1, 2, 3, 3, 3] 3 0 (by decide +kernel))
      | ⟨4, _⟩, _ => (rT (Φ := fun z => (ttZ 6 GT292) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT293) (insZ 4 true z)) gn264_4 (by decide +kernel))
      | ⟨5, _⟩, hk => by simp at hk
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    (fun k => [0, 19, 3, 3, 2, 0].getD k 0) (fun k => [0, 0, 0, 0, 0, 0].getD k 0) (by decide +kernel) (by decide +kernel)
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel) (fun k => [0, 33, 33, 49, 2, 0].getD k 0) (by decide +kernel) 1 (by decide +kernel)
    (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 6 + v) 0) (fun u v => [0, 0, 0, 0, 0, 0, 0, 0, 20, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (u * 6 + v) 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn266_7 : LBZ 6 (ttZ 6 GT262) (ttZ 6 GT263) 7 :=
  mergeIZ (n := 5) _ _ 5 gn239_6
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3, 3, 3].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 5, 0, 4, 0, 4, 4, 0, 5, 5, 0].getD (2 * i + c.toNat) 0) (fun i c => [9, 1, 3, 1, 3, 1, 3, 3, 3, 2, 3, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 2, 4, 4, 2, 10, 2, 20, 2, 0, 2, 1, 0, 0, 0, 20, 0, 9, 0, 16, 0, 33, 0, 1, 24, 0, 0, 0, 0, 9, 1, 17, 1, 33, 1, 49, 20, 0, 0, 20, 0, 0, 0, 20, 0, 49, 20, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT262) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 1 false z)) gn238_5 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT262) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 2 false z)) gn241_4 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT262) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 3 false z)) 4 false 4 (rT gn242_4 (by decide +kernel)) 3 0 [1, 2, 3, 3, 3] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT262) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 3 true z)) gn243_4 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT262) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 4 true z)) gn244_5 (by decide +kernel))
      | ⟨5, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT262) (insZ 5 false z)) (Ψ := fun z => (ttZ 6 GT263) (insZ 5 false z)) gn245_5 (by decide +kernel))
      | ⟨5, _⟩, true => r0
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(0, 2, false, true, true), (0, 5, false, true, false), (0, 5, false, false, false), (2, 5, false, true, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (rT gn248_6 (by decide +kernel))
      · exact (rR 5 false 6 (rT gn253_6 (by decide +kernel)) 18 0 [1, 2, 4, 8, 16, 18, 18] 18 0 (by decide +kernel))
      · exact (rR 0 false 6 (rT gn259_6 (by decide +kernel)) 18 0 [1, 2, 4, 8, 16, 18, 18] 9 0 (by decide +kernel))
      · exact (rR 5 false 6 (rT gn265_6 (by decide +kernel)) 3 0 [1, 2, 3, 3, 3, 3, 3] 3 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn267_8 : LBZ 7 (ttZ 7 GT260) (ttZ 7 GT261) 8 :=
  rE 2 true 7 (rT gn266_7 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3, 3] 3 0 5 (by decide +kernel)

def GT299 : ℕ := 338947557194806784085368243006950910088

def GT300 : ℕ := 340282302033073349172926361770903775368

set_option maxRecDepth 100000 in
theorem gn268_8 : LBZ 7 (ttZ 7 GT299) (ttZ 7 GT300) 8 :=
  rE 3 true 7 (rT gn266_7 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn269_10 : LBZ 8 (ttZ 8 GT258) (ttZ 8 GT259) 10 :=
  rR2 4 8 (rT gn267_8 (by decide +kernel))
    (rT gn268_8 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3, 3, 3] 3 0 3 0 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn270_11 : LBZ 9 (ttZ 9 GT256) (ttZ 9 GT257) 11 :=
  rE 1 true 10 (rT gn269_10 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT301 : ℕ := 115330935116119576102305629811906787068013257107466219755221716488985501532288

def GT302 : ℕ := 115330935116119576105210713992702615579595639198514234733765210010863007727744

def GT303 : ℕ := 338947803426022535434931685676978047104

def GT304 : ℕ := 338947803462694622218203264718248904832

def GT305 : ℕ := 18441300017960233128

def GT306 : ℕ := 18441395967529625768

set_option maxRecDepth 100000 in
theorem gn271_8 : LBZ 6 (ttZ 6 GT305) (ttZ 6 GT306) 8 :=
  rE 5 false 7 (rT gn7_7 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 3 0 24 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn272_9 : LBZ 7 (ttZ 7 GT303) (ttZ 7 GT304) 9 :=
  rE 1 true 8 (rT gn271_8 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT307 : ℕ := 17185877469224272000

def GT308 : ℕ := 17185998415503327360

def GT309 : ℕ := 4001426048

set_option maxRecDepth 100000 in
theorem gn273_7 : LBZ 5 (ttZ 5 GT309) (ttZ 5 GT309) 7 :=
  rR2 4 5 (rT gn12_5 (by decide +kernel))
    (rT gn13_5 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 7 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn274_8 : LBZ 6 (ttZ 6 GT307) (ttZ 6 GT308) 8 :=
  rE 4 true 7 (rT gn273_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 9 (by decide +kernel)

def GT310 : ℕ := 18370324171498487936

def GT311 : ℕ := 18370463190999924864

set_option maxRecDepth 100000 in
theorem gn275_5 : LBZ 4 (ttZ 4 GT82) (ttZ 4 GT226) 5 :=
  rE 3 false 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn276_6 : LBZ 5 (ttZ 5 GT125) (ttZ 5 GT268) 6 :=
  rE 2 true 5 (rT gn275_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn277_7 : LBZ 6 (ttZ 6 GT310) (ttZ 6 GT311) 7 :=
  rE 1 true 6 (rT gn276_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT312 : ℕ := 18374273617333225600

def GT313 : ℕ := 18374403900871182464

set_option maxRecDepth 100000 in
theorem gn278_8 : LBZ 6 (ttZ 6 GT312) (ttZ 6 GT313) 8 :=
  rE 5 false 7 (rT gn19_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 18 (by decide +kernel)

def GT314 : ℕ := 18374397243671902448

set_option maxRecDepth 100000 in
theorem gn279_8 : LBZ 6 (ttZ 6 GT314) (ttZ 6 GT314) 8 :=
  rE 2 false 7 (rT gn273_7 (by decide +kernel))
    4 0 [1, 2, 11, 4, 4, 4] 7 0 0 (by decide +kernel)

def GT315 : ℕ := 18373271341777324160

set_option maxRecDepth 100000 in
theorem gn280_8 : LBZ 6 (ttZ 6 GT315) (ttZ 6 GT315) 8 :=
  rE 1 true 7 (rT gn7_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT316 : ℕ := 115337960812459923608564526389732757508798787304346643123111325556603363524608

def GT317 : ℕ := 115337960824938788099106626904519289026302471058033610393480946377042190960768

def GT318 : ℕ := 317023483356911346569105677647760850944

def GT319 : ℕ := 317025714423205688294623941352067465344

def GT320 : ℕ := 17185994016945078272

def GT321 : ℕ := 17185998415570463360

def GT322 : ℕ := 3934257152

set_option maxRecDepth 100000 in
theorem gn281_5 : LBZ 5 (ttZ 5 GT322) (ttZ 5 GT309) 5 :=
  rE 2 true 4 (rR 3 true 4 (rT gn1_4 (by decide +kernel)) 11 0 [1, 2, 4, 8] 3 0 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 11 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn282_7 : LBZ 6 (ttZ 6 GT320) (ttZ 6 GT321) 7 :=
  rR2 4 5 (rT gn281_5 (by decide +kernel))
    (rR 4 true 5 (rT gn13_5 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10] 7 0 (by decide +kernel))
    26 0 [1, 2, 4, 8, 16, 26] 23 0 10 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn283_8 : LBZ 7 (ttZ 7 GT318) (ttZ 7 GT319) 8 :=
  rE 4 true 7 (rT gn282_7 (by decide +kernel))
    58 0 [1, 2, 4, 8, 16, 32, 58] 26 0 41 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn284_9 : LBZ 8 (ttZ 8 GT316) (ttZ 8 GT317) 9 :=
  rE 2 false 8 (rT gn283_8 (by decide +kernel))
    36 0 [1, 2, 4, 8, 16, 32, 36, 36] 58 0 16 (by decide +kernel)

def GT323 : ℕ := 338947803426022535434784746940751937536

def GT324 : ℕ := 338947803447145190767285010992149334144

def GT325 : ℕ := 18374397241684166784

def GT326 : ℕ := 18374397242829228224

def GT327 : ℕ := 4277190848

def GT328 : ℕ := 63680

set_option maxRecDepth 100000 in
theorem gn285_3 : LBZ 4 (ttZ 4 GT328) (ttZ 4 GT82) 3 :=
  rE 0 false 2 (rT gn29_2 (by decide +kernel))
    6 0 [1, 2, 4, 6] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn286_4 : LBZ 4 (ttZ 4 GT328) (ttZ 4 GT82) 4 :=
  mergeIZ (n := 3) _ _ 2 gn285_3
    6 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 6].getD i 0) (by decide +kernel)
    (fun i c => [2, 1, 1, 1, 1, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 3, 6, 2, 7, 2, 6, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 10, 0, 0, 0, 10, 0, 0, 0, 0, 0, 4, 9, 9, 4, 9, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT328) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 0 false z)) gn29_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT328) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 0 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT328) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 1 false z)) 0 false 1 (rT gn32_1 (by decide +kernel)) 6 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT328) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 1 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT328) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 2 false z)) 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT328) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 2 true z)) 0 false 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 4, 2] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => r0
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT329 : ℕ := 63648

set_option maxRecDepth 100000 in
theorem gn287_3 : LBZ 4 (ttZ 4 GT329) (ttZ 4 GT82) 3 :=
  rE 1 false 2 (rT gn29_2 (by decide +kernel))
    5 0 [1, 2, 4, 5] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn288_4 : LBZ 4 (ttZ 4 GT329) (ttZ 4 GT82) 4 :=
  mergeIZ (n := 3) _ _ 2 gn287_3
    5 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 5].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 2, 1, 1, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 2, 3, 3, 7, 1, 5, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 10, 4, 4, 10, 10, 4, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 10, 0, 0, 0, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT329) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 0 false z)) 0 false 1 (rT gn32_1 (by decide +kernel)) 6 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT329) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 0 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT329) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 1 false z)) gn29_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT329) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 1 true z)) 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT329) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 2 false z)) 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT329) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT82) (insZ 2 true z)) 1 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [4, 1, 1] 1 0 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => r0
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

def GT330 : ℕ := 4290838208

set_option maxRecDepth 100000 in
theorem gn289_3 : LBZ 5 (ttZ 5 GT78) (ttZ 5 GT330) 3 :=
  rE 0 true 2 (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
    9 0 [1, 2, 4, 8, 9] 4 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn290_1 : LBZ 4 (ttZ 4 GT89) (ttZ 4 GT82) 1 :=
  r1 13 0 [1, 2, 4, 8] (by decide +kernel)

def GT331 : ℕ := 65194

set_option maxRecDepth 100000 in
theorem gn291_1 : LBZ 4 (ttZ 4 GT331) (ttZ 4 GT85) 1 :=
  r1 1 0 [10, 1, 1, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn292_4 : LBZ 5 (ttZ 5 GT78) (ttZ 5 GT330) 4 :=
  mergeIZ (n := 4) _ _ 2 gn289_3
    9 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 9].getD i 0) (by decide +kernel)
    (fun i c => [1, 2, 2, 1, 2, 1, 1, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [13, 4, 5, 5, 5, 5, 15, 1, 9, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 8, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 18, 3, 0, 5, 0, 0, 0, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 0 false z)) gn290_1 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 0 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 1 false z)) gn44_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 1 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 5 0 [1, 5, 11, 5] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 2 false z)) gn44_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 2 true z)) 0 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 5 0 [1, 5, 11, 5] 2 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT78) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 3 false z)) 0 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT78) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT330) (insZ 3 true z)) gn291_1 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn293_5 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT93) 5 :=
  mergeIZ (n := 3) _ _ 3 gn100_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 2, 2, 0, 2, 0, 0, 2].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 5, 3, 5, 3, 7, 1].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 8, 0, 8, 8, 0, 5, 0, 0, 0, 5, 8, 8, 5, 3, 0, 3, 0, 0, 0, 8, 3, 0, 2, 2, 0, 4, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT93) (insZ 0 false z)) gn99_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT93) (insZ 0 true z)) gn21_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT93) (insZ 1 false z)) gn20_2 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT93) (insZ 2 false z)) gn20_2 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 3 true z)) (Ψ := fun z => (ttZ 4 GT93) (insZ 3 true z)) gn27_2 (by decide +kernel))
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    [(0, 1, false, false, true), (0, 2, false, false, true), (1, 2, false, true, true), (0, 3, true, false, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (rR 0 false 4 (rT gn286_4 (by decide +kernel)) 12 0 [1, 2, 4, 8, 12] 6 0 (by decide +kernel))
      · exact (rR 0 false 4 (rT gn288_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10] 5 0 (by decide +kernel))
      · exact (rT gn292_4 (by decide +kernel))
      · exact (rR 0 false 4 (rT (rW 4 gn275_5 (by decide)) (by decide +kernel)) 6 0 [1, 2, 4, 6, 6] 3 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn294_6 : LBZ 5 (ttZ 5 GT105) (ttZ 5 GT327) 6 :=
  rE 3 true 5 (rT gn293_5 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 9 (by decide +kernel)

def GT332 : ℕ := 4277700744

def GT333 : ℕ := 4277718216

set_option maxRecDepth 100000 in
theorem gn295_5 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT158) 5 :=
  rE 3 true 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn296_6 : LBZ 5 (ttZ 5 GT332) (ttZ 5 GT333) 6 :=
  rE 2 false 5 (rT gn295_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 8 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn297_8 : LBZ 6 (ttZ 6 GT325) (ttZ 6 GT326) 8 :=
  rR2 3 6 (rT gn294_6 (by decide +kernel))
    (rT gn296_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn298_9 : LBZ 7 (ttZ 7 GT323) (ttZ 7 GT324) 9 :=
  rE 6 true 8 (rT gn297_8 (by decide +kernel))
    36 0 [1, 2, 4, 8, 16, 32, 36] 7 0 50 (by decide +kernel)

def GT334 : ℕ := 338947803426022535434643446504599093376

def GT335 : ℕ := 338947803426032206841488602710375696512

def GT336 : ℕ := 18370332967591510144

def GT337 : ℕ := 4270389888

def GT338 : ℕ := 4287168136

set_option maxRecDepth 100000 in
theorem gn299_3 : LBZ 5 (ttZ 5 GT50) (ttZ 5 GT338) 3 :=
  rE 0 false 2 (rT gn47_2 (by decide +kernel))
    12 0 [1, 2, 4, 8, 12] 6 0 11 (by decide +kernel)

def GT339 : ℕ := 65264

set_option maxRecDepth 100000 in
theorem gn300_1 : LBZ 4 (ttZ 4 GT339) (ttZ 4 GT85) 1 :=
  r1 4 0 [4, 4, 9, 4] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn301_4 : LBZ 5 (ttZ 5 GT50) (ttZ 5 GT338) 4 :=
  mergeIZ (n := 4) _ _ 2 gn299_3
    12 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 12].getD i 0) (by decide +kernel)
    (fun i c => [2, 1, 2, 1, 1, 2, 1, 1, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 6, 6, 6, 13, 4, 15, 4, 12, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 22, 0, 22, 0, 0, 0, 22, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 6, 0, 0, 17, 0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 0 false z)) gn47_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 0 true z)) 1 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 6 0 [6, 2, 11, 6] 2 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 1 false z)) gn47_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 1 true z)) 1 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 2 0 [2, 5, 2] 1 0 (by decide +kernel)) 6 0 [6, 2, 11, 6] 2 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 2 false z)) gn290_1 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 2 true z)) 3 true 2 (rT gn21_2 (by decide +kernel)) 4 0 [1, 2, 11, 4] 3 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT50) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 3 false z)) 2 true 1 (rR 2 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel)) 15 0 [1, 2, 4, 8] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT50) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT338) (insZ 3 true z)) gn300_1 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn302_5 : LBZ 4 (ttZ 4 GT21) (ttZ 4 GT19) 5 :=
  mergeIZ (n := 3) _ _ 3 gn118_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 0, 2, 0, 2, 2, 0, 2].getD (2 * i + c.toNat) 0) (fun i c => [5, 3, 5, 3, 5, 3, 7, 1].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 8, 6, 8, 8, 6, 5, 0, 0, 0, 5, 8, 8, 5, 0, 0, 0, 0, 0, 0, 8, 0, 1, 0, 2, 0, 0, 1, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT19) (insZ 0 false z)) gn20_2 (by decide +kernel))
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT19) (insZ 1 false z)) gn20_2 (by decide +kernel))
      | ⟨1, _⟩, true => r0
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT19) (insZ 2 false z)) gn99_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT19) (insZ 2 true z)) gn21_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT21) (insZ 3 true z)) (Ψ := fun z => (ttZ 4 GT19) (insZ 3 true z)) gn27_2 (by decide +kernel))
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    [(0, 1, false, true, true), (0, 2, false, true, false), (1, 2, false, true, false), (2, 3, true, false, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (rT gn301_4 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn286_4 (by decide +kernel)) 10 0 [1, 2, 4, 8, 10] 6 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT gn288_4 (by decide +kernel)) 9 0 [1, 2, 4, 8, 9] 5 0 (by decide +kernel))
      · exact (rR 2 false 4 (rT (rW 4 gn275_5 (by decide)) (by decide +kernel)) 3 0 [1, 2, 3, 3, 3] 3 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn303_7 : LBZ 5 (ttZ 5 GT94) (ttZ 5 GT337) 7 :=
  rR2 4 5 (rT gn17_5 (by decide +kernel))
    (rT gn302_5 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 7 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn304_8 : LBZ 6 (ttZ 6 GT310) (ttZ 6 GT336) 8 :=
  rE 3 true 7 (rT gn303_7 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn305_9 : LBZ 7 (ttZ 7 GT334) (ttZ 7 GT335) 9 :=
  rE 3 false 8 (rT gn304_8 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 35 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn306_10 : LBZ 7 (ttZ 7 GT303) (ttZ 7 GT304) 10 :=
  mergeIZ (n := 6) _ _ 8 gn272_9
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 0, 8, 8, 0, 7, 0, 0, 8, 0, 8, 8, 0].getD (2 * i + c.toNat) 0) (fun i c => [18, 3, 18, 3, 7, 3, 7, 3, 7, 7, 7, 4, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 48, 6, 10, 10, 6, 22, 6, 42, 6, 74, 6, 0, 56, 0, 0, 0, 9, 0, 5, 0, 5, 0, 5, 0, 5, 3, 0, 0, 0, 0, 0, 40, 0, 19, 0, 32, 0, 67, 0, 3, 50, 0, 0, 0, 0, 0, 0, 19, 3, 35, 3, 67, 3, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 7 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 1 true z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 1 true z)) gn271_8 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 2 false z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 2 false z)) gn274_8 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 3 false z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 3 false z)) gn277_7 (by decide +kernel))
      | ⟨3, _⟩, true => r0
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 4 true z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 4 true z)) gn278_8 (by decide +kernel))
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 5 true z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 5 true z)) gn279_8 (by decide +kernel))
      | ⟨6, _⟩, false => (rT (Φ := fun z => (ttZ 7 GT303) (insZ 6 false z)) (Ψ := fun z => (ttZ 7 GT304) (insZ 6 false z)) gn280_8 (by decide +kernel))
      | ⟨6, _⟩, true => r0
      | ⟨_ + 7, h⟩, _ => absurd h (by omega))
    [(0, 3, false, true, true), (0, 6, false, true, false), (3, 6, false, true, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (rT gn284_9 (by decide +kernel))
      · exact (rR 6 false 9 (rT gn298_9 (by decide +kernel)) 36 0 [1, 2, 4, 8, 16, 32, 36, 36] 36 0 (by decide +kernel))
      · exact (rR 6 false 9 (rT gn305_9 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7, 7, 7] 7 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn307_11 : LBZ 8 (ttZ 8 GT301) (ttZ 8 GT302) 11 :=
  rE 3 true 10 (rT gn306_10 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7, 7] 7 0 11 (by decide +kernel)

def GT340 : ℕ := 115330935116755579745861735890969245715042463226785064045169531616005510430848

def GT341 : ℕ := 115330935116755579748766820071799552053227456648021744345035280604415565791360

def GT342 : ℕ := 338947925912761782487162444981930592384

def GT343 : ℕ := 338947925949433897789100361978168248448

def GT344 : ℕ := 18373147717325064320

def GT345 : ℕ := 18373277983683152000

def GT346 : ℕ := 4272483496

def GT347 : ℕ := 4278119592

set_option maxRecDepth 100000 in
theorem gn308_6 : LBZ 5 (ttZ 5 GT346) (ttZ 5 GT347) 6 :=
  rE 3 true 5 (rT gn6_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn309_7 : LBZ 6 (ttZ 6 GT344) (ttZ 6 GT345) 7 :=
  rE 1 true 6 (rT gn308_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT348 : ℕ := 4289260712

def GT349 : ℕ := 4294962344

set_option maxRecDepth 100000 in
theorem gn310_5 : LBZ 5 (ttZ 5 GT348) (ttZ 5 GT349) 5 :=
  rE 4 false 4 (rT gn242_4 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 8 (by decide +kernel)

def GT350 : ℕ := 4202754176

def GT351 : ℕ := 4210749568

set_option maxRecDepth 100000 in
theorem gn311_3 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT178) 3 :=
  rE 2 true 2 (rT gn31_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn312_4 : LBZ 4 (ttZ 4 GT158) (ttZ 4 GT178) 4 :=
  mergeIZ (n := 3) _ _ 2 gn311_3
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 2, 0, 0].getD (2 * i + c.toNat) 0) (fun i c => [3, 1, 7, 1, 3, 2, 3, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 2, 12, 12, 2, 12, 2, 0, 0, 0, 0, 4, 1, 12, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 4 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 0 false z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 0 false z)) 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
      | ⟨0, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 0 true z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 0 true z)) 1 true 1 (rT gn33_1 (by decide +kernel)) 1 0 [6, 1, 1] 1 0 (by decide +kernel))
      | ⟨1, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 1 false z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 1 false z)) 1 true 1 (rT gn32_1 (by decide +kernel)) 7 0 [1, 2, 4] 3 0 (by decide +kernel))
      | ⟨1, _⟩, true => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 1 true z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 1 true z)) 2 false 1 (rT gn33_1 (by decide +kernel)) 1 0 [2, 1, 1] 1 0 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 4 GT158) (insZ 2 false z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 2 false z)) 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 4 GT158) (insZ 2 true z)) (Ψ := fun z => (ttZ 4 GT178) (insZ 2 true z)) gn31_2 (by decide +kernel))
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => r0
      | ⟨_ + 4, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn313_5 : LBZ 5 (ttZ 5 GT350) (ttZ 5 GT351) 5 :=
  rE 1 true 4 (rT gn312_4 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 3 0 3 (by decide +kernel)

def GT352 : ℕ := 4270389384

def GT353 : ℕ := 4278122632

def GT354 : ℕ := 65272

set_option maxRecDepth 100000 in
theorem gn314_5 : LBZ 4 (ttZ 4 GT354) (ttZ 4 GT354) 5 :=
  rE 2 false 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn315_6 : LBZ 5 (ttZ 5 GT352) (ttZ 5 GT353) 6 :=
  rE 3 true 5 (rT gn314_5 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 4 (by decide +kernel)

def GT355 : ℕ := 4277860592

set_option maxRecDepth 100000 in
theorem gn316_6 : LBZ 5 (ttZ 5 GT355) (ttZ 5 GT355) 6 :=
  rE 1 true 5 (rT gn6_5 (by decide +kernel))
    4 0 [1, 2, 11, 4, 4] 2 0 5 (by decide +kernel)

def GT356 : ℕ := 4176513152

set_option maxRecDepth 100000 in
theorem gn317_5 : LBZ 5 (ttZ 5 GT356) (ttZ 5 GT356) 5 :=
  rE 0 true 4 (rT gn242_4 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 3 0 3 (by decide +kernel)

def GT357 : ℕ := 338924753769956306322938468270581254144

def GT358 : ℕ := 338927156761994363433569145411028945024

def GT359 : ℕ := 18050691739047428096

def GT360 : ℕ := 18085042719892893824

def GT361 : ℕ := 3770679296

def GT362 : ℕ := 4007718592

def GT363 : ℕ := 60416

set_option maxRecDepth 100000 in
theorem gn318_2 : LBZ 4 (ttZ 4 GT363) (ttZ 4 GT44) 2 :=
  rE 1 false 1 (rT gn58_1 (by decide +kernel))
    10 0 [1, 13, 4, 8] 7 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn319_3 : LBZ 5 (ttZ 5 GT361) (ttZ 5 GT362) 3 :=
  rE 2 true 2 (rT gn318_2 (by decide +kernel))
    22 0 [1, 2, 4, 8, 16] 10 0 10 (by decide +kernel)

def GT364 : ℕ := 4008373960

set_option maxRecDepth 100000 in
theorem gn320_3 : LBZ 5 (ttZ 5 GT279) (ttZ 5 GT364) 3 :=
  rE 2 true 2 (rT gn318_2 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 10 0 10 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn321_5 : LBZ 6 (ttZ 6 GT359) (ttZ 6 GT360) 5 :=
  rR2 1 3 (rT gn319_3 (by decide +kernel))
    (rT gn320_3 (by decide +kernel))
    39 0 [1, 2, 4, 8, 16, 32] 22 0 19 0 19 (by decide +kernel)

def GT365 : ℕ := 18341182747756234888

def GT366 : ℕ := 18374403394065332360

def GT367 : ℕ := 3901261960

def GT368 : ℕ := 4008242824

def GT369 : ℕ := 43168

set_option maxRecDepth 100000 in
theorem gn322_1 : LBZ 4 (ttZ 4 GT91) (ttZ 4 GT369) 1 :=
  r1 15 0 [1, 2, 4, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn323_1 : LBZ 4 (ttZ 4 GT290) (ttZ 4 GT95) 1 :=
  r1 1 0 [14, 1, 1, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn324_3 : LBZ 5 (ttZ 5 GT367) (ttZ 5 GT368) 3 :=
  rR2 0 1 (rT gn322_1 (by decide +kernel))
    (rT gn323_1 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 15 0 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn325_4 : LBZ 5 (ttZ 5 GT367) (ttZ 5 GT368) 4 :=
  mergeIZ (n := 4) _ _ 2 gn324_3
    3 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 3, 3, 3].getD i 0) (by decide +kernel)
    (fun i c => [1, 1, 1, 1, 1, 3, 1, 1, 1, 3].getD (2 * i + c.toNat) 0) (fun i c => [15, 1, 15, 1, 3, 3, 3, 3, 3, 3].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 2, 28, 6, 2, 28, 2, 18, 2, 0, 0, 0, 0, 5, 1, 28, 1, 17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 0 false z)) gn322_1 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 0 true z)) gn323_1 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 1 false z)) gn322_1 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 1 true z)) gn323_1 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT367) (insZ 2 false z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 2 false z)) 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 2 true z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 2 true z)) gn191_3 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT367) (insZ 3 false z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 3 false z)) 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rR (Φ := fun z => (ttZ 5 GT367) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 3 true z)) 2 true 1 (rR 2 true 1 (rT gn33_1 (by decide +kernel)) 3 0 [6, 5, 3] 1 0 (by decide +kernel)) 3 0 [14, 13, 3, 3] 3 0 (by decide +kernel))
      | ⟨4, _⟩, false => (rR (Φ := fun z => (ttZ 5 GT367) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 4 false z)) 2 false 1 (rR 2 false 1 (rT gn32_1 (by decide +kernel)) 3 0 [1, 2, 3] 3 0 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT367) (insZ 4 true z)) (Ψ := fun z => (ttZ 5 GT368) (insZ 4 true z)) gn191_3 (by decide +kernel))
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    []
    (fun e he => by simp at he)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn326_5 : LBZ 6 (ttZ 6 GT365) (ttZ 6 GT366) 5 :=
  rE 2 false 4 (rT gn325_4 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3, 3] 3 0 20 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn327_7 : LBZ 7 (ttZ 7 GT357) (ttZ 7 GT358) 7 :=
  rR2 3 5 (rT gn321_5 (by decide +kernel))
    (rT gn326_5 (by decide +kernel))
    11 0 [1, 2, 4, 8, 11, 11, 11] 39 0 3 0 3 (by decide +kernel)

def GT370 : ℕ := 18373147715430287360

def GT371 : ℕ := 18373147751684802688

def GT372 : ℕ := 4272464032

def GT373 : ℕ := 4272614568

set_option maxRecDepth 100000 in
theorem gn328_5 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT266) 5 :=
  rE 2 true 4 (rT gn1_4 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn329_6 : LBZ 5 (ttZ 5 GT372) (ttZ 5 GT373) 6 :=
  rE 1 false 5 (rT gn328_5 (by decide +kernel))
    5 0 [1, 2, 4, 5, 5] 3 0 12 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn330_7 : LBZ 6 (ttZ 6 GT370) (ttZ 6 GT371) 7 :=
  rE 1 true 6 (rT gn329_6 (by decide +kernel))
    11 0 [1, 2, 4, 8, 11, 11] 5 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn331_8 : LBZ 6 (ttZ 6 GT344) (ttZ 6 GT345) 8 :=
  mergeIZ (n := 5) _ _ 6 gn309_7
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [0, 5, 0, 6, 5, 0, 5, 6, 0, 6, 5, 0].getD (2 * i + c.toNat) 0) (fun i c => [10, 3, 10, 3, 7, 3, 7, 3, 7, 4, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 48, 6, 10, 10, 6, 26, 6, 48, 6, 0, 56, 0, 0, 0, 9, 0, 5, 0, 5, 0, 5, 0, 16, 0, 0, 0, 0, 24, 3, 16, 3, 48, 3, 0, 50, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 0 true z)) gn310_5 (by decide +kernel))
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 1 true z)) gn308_6 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT344) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 2 false z)) 3 true 5 (rT gn12_5 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7] 7 0 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 3 false z)) gn313_5 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 3 true z)) gn315_6 (by decide +kernel))
      | ⟨4, _⟩, false => r0
      | ⟨4, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 4 true z)) gn316_6 (by decide +kernel))
      | ⟨5, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT344) (insZ 5 false z)) (Ψ := fun z => (ttZ 6 GT345) (insZ 5 false z)) gn317_5 (by decide +kernel))
      | ⟨5, _⟩, true => r0
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(2, 5, false, true, true), (2, 5, false, true, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (rT gn327_7 (by decide +kernel))
      · exact (rR 5 false 7 (rT gn330_7 (by decide +kernel)) 11 0 [1, 2, 4, 8, 11, 11, 11] 11 0 (by decide +kernel)))
    (by decide +kernel)

def GT374 : ℕ := 18374273617231906944

def GT375 : ℕ := 18374403900769863808

def GT376 : ℕ := 4269863040

def GT377 : ℕ := 4278120576

def GT378 : ℕ := 61120

set_option maxRecDepth 100000 in
theorem gn332_3 : LBZ 4 (ttZ 4 GT51) (ttZ 4 GT378) 3 :=
  rE 0 true 2 (rT gn37_2 (by decide +kernel))
    6 0 [1, 2, 4, 6] 3 0 6 (by decide +kernel)

def GT379 : ℕ := 63688

set_option maxRecDepth 100000 in
theorem gn333_3 : LBZ 4 (ttZ 4 GT379) (ttZ 4 GT159) 3 :=
  rE 0 false 2 (rT gn37_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 3 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn334_5 : LBZ 5 (ttZ 5 GT376) (ttZ 5 GT377) 5 :=
  rR2 0 3 (rT gn332_3 (by decide +kernel))
    (rT gn333_3 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 6 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn335_3 : LBZ 4 (ttZ 4 GT339) (ttZ 4 GT339) 3 :=
  rE 0 false 2 (rT gn31_2 (by decide +kernel))
    4 0 [1, 2, 9, 4] 2 0 4 (by decide +kernel)

def GT380 : ℕ := 18338922119200538752

def GT381 : ℕ := 18446744073692704896

def GT382 : ℕ := 4173920392

def GT383 : ℕ := 4294967240

set_option maxRecDepth 100000 in
theorem gn336_2 : LBZ 4 (ttZ 4 GT61) (ttZ 4 GT159) 2 :=
  rE 1 true 1 (rT gn40_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn337_3 : LBZ 5 (ttZ 5 GT382) (ttZ 5 GT383) 3 :=
  rE 3 false 2 (rT gn336_2 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 3 0 4 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn338_4 : LBZ 6 (ttZ 6 GT380) (ttZ 6 GT381) 4 :=
  rE 0 true 3 (rT gn337_3 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 3 0 3 (by decide +kernel)

def GT384 : ℕ := 3770720256

def GT385 : ℕ := 4294962880

set_option maxRecDepth 100000 in
theorem gn339_1 : LBZ 4 (ttZ 4 GT140) (ttZ 4 GT83) 1 :=
  r1 6 0 [1, 2, 11, 6] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn340_2 : LBZ 5 (ttZ 5 GT384) (ttZ 5 GT385) 2 :=
  rE 0 true 1 (rT gn339_1 (by decide +kernel))
    13 0 [1, 2, 4, 8, 13] 6 0 6 (by decide +kernel)

def GT386 : ℕ := 4177062024

def GT387 : ℕ := 4294967288

set_option maxRecDepth 100000 in
theorem gn341_1 : LBZ 4 (ttZ 4 GT152) (ttZ 4 GT85) 1 :=
  r1 1 0 [6, 1, 1, 1] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn342_2 : LBZ 5 (ttZ 5 GT386) (ttZ 5 GT387) 2 :=
  rE 0 true 1 (rT gn341_1 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 1 0 1 (by decide +kernel)

def GT388 : ℕ := 4277202560

def GT389 : ℕ := 4294967024

def GT390 : ℕ := 65516

set_option maxRecDepth 100000 in
theorem gn343_2 : LBZ 4 (ttZ 4 GT170) (ttZ 4 GT390) 2 :=
  rE 0 true 1 (rT gn24_1 (by decide +kernel))
    5 0 [1, 5, 4, 5] 2 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn344_3 : LBZ 5 (ttZ 5 GT388) (ttZ 5 GT389) 3 :=
  rE 0 false 2 (rT gn343_2 (by decide +kernel))
    7 0 [1, 2, 9, 7, 7] 5 0 4 (by decide +kernel)

def GT391 : ℕ := 4034953344

def GT392 : ℕ := 4294963328

set_option maxRecDepth 100000 in
theorem gn345_3 : LBZ 5 (ttZ 5 GT391) (ttZ 5 GT392) 3 :=
  rE 0 true 2 (rT gn336_2 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 3 0 3 (by decide +kernel)

def GT393 : ℕ := 4001398912

set_option maxRecDepth 100000 in
theorem gn346_2 : LBZ 4 (ttZ 4 GT4) (ttZ 4 GT83) 2 :=
  rE 0 true 1 (rT gn40_1 (by decide +kernel))
    3 0 [1, 2, 3, 3] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn347_4 : LBZ 5 (ttZ 5 GT393) (ttZ 5 GT377) 4 :=
  rR2 2 2 (rR 2 true 2 (rT gn20_2 (by decide +kernel)) 13 0 [1, 2, 4, 8] 5 0 (by decide +kernel))
    (rT gn346_2 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 13 0 3 0 3 (by decide +kernel)

def GT394 : ℕ := 17940344786443567104

def GT395 : ℕ := 18446725283227627008

def GT396 : ℕ := 4008242688

set_option maxRecDepth 100000 in
theorem gn348_2 : LBZ 4 (ttZ 4 GT151) (ttZ 4 GT339) 2 :=
  rE 3 true 1 (rT gn40_1 (by decide +kernel))
    9 0 [1, 2, 9, 8] 1 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn349_3 : LBZ 5 (ttZ 5 GT294) (ttZ 5 GT396) 3 :=
  rE 0 true 2 (rT gn348_2 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16] 9 0 9 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn350_4 : LBZ 6 (ttZ 6 GT394) (ttZ 6 GT395) 4 :=
  rE 4 false 3 (rT gn349_3 (by decide +kernel))
    35 0 [1, 2, 4, 8, 35, 32] 19 0 20 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn351_5 : LBZ 6 (ttZ 6 GT380) (ttZ 6 GT381) 5 :=
  mergeIZ (n := 5) _ _ 3 gn338_4
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [2, 3, 2, 3, 2, 2, 2, 3, 3, 2, 4, 0].getD (2 * i + c.toNat) 0) (fun i c => [13, 3, 13, 3, 13, 3, 7, 7, 7, 7, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 0, 24, 0, 24, 0, 6, 0, 6, 0, 6, 0, 0, 0, 0, 0, 24, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 11, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 0 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 0 false z)) gn340_2 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 0 true z)) gn337_3 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 1 false z)) gn340_2 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 1 true z)) gn337_3 (by decide +kernel))
      | ⟨2, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT380) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 2 false z)) 2 true 2 (rR 3 false 2 (rT gn20_2 (by decide +kernel)) 5 0 [1, 2, 4, 5] 5 0 (by decide +kernel)) 13 0 [1, 2, 4, 8, 13] 5 0 (by decide +kernel))
      | ⟨2, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 2 true z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 2 true z)) gn342_2 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT380) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 3 false z)) 3 false 2 (rR 3 false 2 (rT gn49_2 (by decide +kernel)) 7 0 [1, 2, 4, 7] 7 0 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7] 7 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 3 true z)) gn344_3 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 4 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 4 false z)) gn345_3 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT380) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 4 true z)) 3 true 2 (rT gn113_2 (by decide +kernel)) 7 0 [10, 9, 9, 7, 7] 1 0 (by decide +kernel))
      | ⟨5, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT380) (insZ 5 false z)) (Ψ := fun z => (ttZ 6 GT381) (insZ 5 false z)) gn347_4 (by decide +kernel))
      | ⟨5, _⟩, true => r0
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(2, 4, false, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 2 false 4 (rT gn350_4 (by decide +kernel)) 67 0 [1, 2, 4, 8, 16, 67, 64] 35 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn352_5 : LBZ 5 (ttZ 5 GT388) (ttZ 5 GT81) 5 :=
  rE 4 false 4 (rT gn114_4 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 7 0 4 (by decide +kernel)

def GT397 : ℕ := 18338922115199139840

def GT398 : ℕ := 18374403394065330304

set_option maxRecDepth 100000 in
theorem gn353_4 : LBZ 6 (ttZ 6 GT397) (ttZ 6 GT398) 4 :=
  rE 0 false 3 (rT gn319_3 (by decide +kernel))
    39 0 [1, 2, 4, 8, 16, 32] 22 0 19 (by decide +kernel)

def GT399 : ℕ := 4173856768

def GT400 : ℕ := 4294639560

def GT401 : ℕ := 51200

set_option maxRecDepth 100000 in
theorem gn354_1 : LBZ 4 (ttZ 4 GT401) (ttZ 4 GT27) 1 :=
  r1 11 0 [1, 2, 11, 8] (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn355_2 : LBZ 5 (ttZ 5 GT399) (ttZ 5 GT400) 2 :=
  rE 0 false 1 (rT gn354_1 (by decide +kernel))
    19 0 [1, 2, 4, 19, 16] 11 0 9 (by decide +kernel)

def GT402 : ℕ := 3758096384

set_option maxRecDepth 100000 in
theorem gn356_2 : LBZ 5 (ttZ 5 GT402) (ttZ 5 GT396) 2 :=
  rE 0 false 1 (rT gn322_1 (by decide +kernel))
    29 0 [1, 2, 4, 8, 16] 15 0 14 (by decide +kernel)

def GT403 : ℕ := 4277141504

def GT404 : ℕ := 4278124272

set_option maxRecDepth 100000 in
theorem gn357_3 : LBZ 5 (ttZ 5 GT403) (ttZ 5 GT404) 3 :=
  rE 0 false 2 (rT gn318_2 (by decide +kernel))
    20 0 [1, 2, 25, 8, 16] 10 0 12 (by decide +kernel)

def GT405 : ℕ := 4034920448

def GT406 : ℕ := 4270387328

def GT407 : ℕ := 64200

set_option maxRecDepth 100000 in
theorem gn358_2 : LBZ 4 (ttZ 4 GT401) (ttZ 4 GT407) 2 :=
  rE 0 false 1 (rT gn43_1 (by decide +kernel))
    11 0 [1, 2, 4, 8] 7 0 5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn359_3 : LBZ 5 (ttZ 5 GT405) (ttZ 5 GT406) 3 :=
  rE 0 true 2 (rT gn358_2 (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 11 0 11 (by decide +kernel)

def GT408 : ℕ := 4278124168

set_option maxRecDepth 100000 in
theorem gn360_2 : LBZ 4 (ttZ 4 GT89) (ttZ 4 GT201) 2 :=
  rE 0 false 1 (rT gn58_1 (by decide +kernel))
    13 0 [1, 2, 4, 8] 7 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn361_4 : LBZ 5 (ttZ 5 GT376) (ttZ 5 GT408) 4 :=
  rR2 2 2 (rT gn360_2 (by decide +kernel))
    (rR 3 false 2 (rT gn21_2 (by decide +kernel)) 3 0 [1, 2, 3, 3] 3 0 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 13 0 3 0 4 (by decide +kernel)

def GT409 : ℕ := 17940089119531597824

def GT410 : ℕ := 18446744073422827008

def GT411 : ℕ := 4294962920

def GT412 : ℕ := 52352

def GT413 : ℕ := 65448

set_option maxRecDepth 100000 in
theorem gn362_2 : LBZ 4 (ttZ 4 GT412) (ttZ 4 GT413) 2 :=
  rE 3 false 1 (rT gn58_1 (by decide +kernel))
    7 0 [1, 2, 4, 7] 7 0 2 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn363_3 : LBZ 5 (ttZ 5 GT386) (ttZ 5 GT411) 3 :=
  rE 0 false 2 (rT gn362_2 (by decide +kernel))
    3 0 [1, 2, 3, 3, 3] 7 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn364_4 : LBZ 6 (ttZ 6 GT409) (ttZ 6 GT410) 4 :=
  rE 4 true 3 (rT gn363_3 (by decide +kernel))
    19 0 [1, 2, 4, 8, 16, 19] 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn365_5 : LBZ 6 (ttZ 6 GT397) (ttZ 6 GT398) 5 :=
  mergeIZ (n := 5) _ _ 3 gn353_4
    39 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 8, 16, 32].getD i 0) (by decide +kernel)
    (fun i c => [3, 2, 3, 2, 2, 2, 2, 3, 3, 2, 0, 4].getD (2 * i + c.toNat) 0) (fun i c => [22, 19, 22, 19, 29, 19, 23, 20, 23, 23, 0, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 38, 0, 38, 0, 56, 0, 56, 0, 38, 0, 0, 0, 0, 0, 37, 0, 56, 0, 56, 0, 37, 0, 0, 0, 0, 0, 0, 0, 40, 0, 56, 40, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD ((i * 6 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 0 false z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 0 false z)) gn319_3 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 0 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 0 true z)) gn355_2 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 1 false z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 1 false z)) gn319_3 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 1 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 1 true z)) gn355_2 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 2 false z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 2 false z)) gn356_2 (by decide +kernel))
      | ⟨2, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT397) (insZ 2 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 2 true z)) 3 false 2 (rR 3 true 2 (rT gn21_2 (by decide +kernel)) 11 0 [1, 2, 11, 8] 3 0 (by decide +kernel)) 19 0 [1, 2, 19, 19, 16] 11 0 (by decide +kernel))
      | ⟨3, _⟩, false => (rR (Φ := fun z => (ttZ 6 GT397) (insZ 3 false z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 3 false z)) 3 false 2 (rT gn117_2 (by decide +kernel)) 23 0 [1, 2, 4, 8, 16] 15 0 (by decide +kernel))
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 3 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 3 true z)) gn357_3 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 4 false z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 4 false z)) gn359_3 (by decide +kernel))
      | ⟨4, _⟩, true => (rR (Φ := fun z => (ttZ 6 GT397) (insZ 4 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 4 true z)) 3 true 2 (rR 3 true 2 (rT gn27_2 (by decide +kernel)) 9 0 [10, 9, 9, 8] 1 0 (by decide +kernel)) 23 0 [26, 25, 25, 8, 16] 9 0 (by decide +kernel))
      | ⟨5, _⟩, false => r0
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 6 GT397) (insZ 5 true z)) (Ψ := fun z => (ttZ 6 GT398) (insZ 5 true z)) gn361_4 (by decide +kernel))
      | ⟨_ + 6, h⟩, _ => absurd h (by omega))
    [(2, 3, true, false, false)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      · exact (rR 2 false 4 (rT gn364_4 (by decide +kernel)) 35 0 [1, 2, 4, 8, 16, 32, 35] 19 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn366_5 : LBZ 5 (ttZ 5 GT87) (ttZ 5 GT406) 5 :=
  rE 4 true 4 (rT (rW 4 gn302_5 (by decide)) (by decide +kernel))
    23 0 [1, 2, 4, 8, 16] 7 0 9 (by decide +kernel)

def GT414 : ℕ := 4277206656

def GT415 : ℕ := 60640

set_option maxRecDepth 100000 in
theorem gn367_3 : LBZ 4 (ttZ 4 GT363) (ttZ 4 GT415) 3 :=
  rE 0 true 2 (rT gn55_2 (by decide +kernel))
    10 0 [1, 2, 4, 8] 5 0 6 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn368_3 : LBZ 4 (ttZ 4 GT121) (ttZ 4 GT27) 3 :=
  rE 0 false 2 (rT gn55_2 (by decide +kernel))
    3 0 [1, 2, 3, 3] 5 0 1 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn369_5 : LBZ 5 (ttZ 5 GT105) (ttZ 5 GT414) 5 :=
  rR2 0 3 (rT gn367_3 (by decide +kernel))
    (rT gn368_3 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7] 10 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn370_6 : LBZ 5 (ttZ 5 GT376) (ttZ 5 GT377) 6 :=
  mergeIZ (n := 4) _ _ 4 gn334_5
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [3, 3, 3, 3, 0, 0, 0, 3, 3, 0].getD (2 * i + c.toNat) 0) (fun i c => [6, 3, 6, 3, 13, 3, 7, 4, 7, 7].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 24, 6, 24, 24, 6, 24, 6, 0, 0, 0, 0, 5, 24, 24, 5, 24, 5, 0, 0, 0, 0, 0, 0, 8, 3, 24, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 9, 9, 0, 0, 0].getD ((i * 5 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 0 false z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 0 false z)) gn332_3 (by decide +kernel))
      | ⟨0, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 0 true z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 0 true z)) gn333_3 (by decide +kernel))
      | ⟨1, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 1 false z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 1 false z)) gn332_3 (by decide +kernel))
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 1 true z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 1 true z)) gn333_3 (by decide +kernel))
      | ⟨2, _⟩, false => r0
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 3 true z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 3 true z)) gn335_3 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 5 GT376) (insZ 4 false z)) (Ψ := fun z => (ttZ 5 GT377) (insZ 4 false z)) gn140_3 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨_ + 5, h⟩, _ => absurd h (by omega))
    [(2, 3, true, true, true), (2, 3, true, true, false), (2, 4, false, true, true), (2, 4, false, true, false), (3, 4, true, true, false), (3, 4, false, false, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rT gn351_5 (by decide +kernel))
      · exact (rR 3 false 5 (rT gn352_5 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7] 7 0 (by decide +kernel))
      · exact (rT gn365_5 (by decide +kernel))
      · exact (rR 4 false 5 (rT gn366_5 (by decide +kernel)) 39 0 [1, 2, 4, 8, 16, 32] 23 0 (by decide +kernel))
      · exact (rR 4 false 5 (rT gn334_5 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7] 7 0 (by decide +kernel))
      · exact (rR 3 false 5 (rT gn369_5 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7] 7 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn371_8 : LBZ 6 (ttZ 6 GT374) (ttZ 6 GT375) 8 :=
  rR2 3 6 (rT gn370_6 (by decide +kernel))
    (rT gn315_6 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7] 7 0 3 0 3 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn372_10 : LBZ 7 (ttZ 7 GT342) (ttZ 7 GT343) 10 :=
  rR2 4 8 (rT gn331_8 (by decide +kernel))
    (rT gn371_8 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7] 7 0 7 0 50 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn373_11 : LBZ 8 (ttZ 8 GT340) (ttZ 8 GT341) 11 :=
  rE 3 true 10 (rT gn372_10 (by decide +kernel))
    7 0 [1, 2, 4, 7, 7, 7, 7, 7] 7 0 11 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gn374_12 : LBZ 8 (ttZ 8 GT0) (ttZ 8 GT0) 12 :=
  mergeIZ (n := 7) _ _ 10 gn11_11
    7 0 (by decide +kernel) (by decide +kernel) (fun i => [1, 2, 4, 7, 7, 7, 7, 7].getD i 0) (by decide +kernel)
    (fun i c => [0, 0, 0, 10, 9, 0, 0, 10, 9, 0, 9, 10, 0, 10, 0, 9].getD (2 * i + c.toNat) 0) (fun i c => [66, 3, 66, 3, 15, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 4].getD (2 * i + c.toNat) 0)
    (fun i c => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD (2 * i + c.toNat) 0)
    (fun i j o => [0, 0, 6, 192, 6, 26, 14, 6, 22, 6, 38, 6, 70, 6, 154, 6, 0, 216, 0, 0, 0, 25, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 3, 128, 0, 0, 0, 0, 11, 3, 19, 3, 35, 3, 67, 3, 128, 3, 0, 210, 0, 0, 0, 0, 0, 0, 0, 226, 0, 19, 0, 19, 0, 19, 11, 202, 0, 0, 0, 0, 0, 0, 0, 0, 43, 11, 75, 11, 139, 11, 0, 202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129, 0, 0, 0, 0, 5, 4, 0, 0, 4, 0, 0, 0, 20, 0, 0, 4, 0, 4, 0, 0].getD ((i * 8 + j) * 2 + o.toNat) 0)
    (fun i c => match i, c with
      | ⟨0, _⟩, false => r0
      | ⟨0, _⟩, true => r0
      | ⟨1, _⟩, false => r0
      | ⟨1, _⟩, true => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 1 true z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 1 true z)) gn10_10 (by decide +kernel))
      | ⟨2, _⟩, false => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 2 false z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 2 false z)) gn16_9 (by decide +kernel))
      | ⟨2, _⟩, true => r0
      | ⟨3, _⟩, false => r0
      | ⟨3, _⟩, true => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 3 true z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 3 true z)) gn123_10 (by decide +kernel))
      | ⟨4, _⟩, false => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 4 false z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 4 false z)) gn126_9 (by decide +kernel))
      | ⟨4, _⟩, true => r0
      | ⟨5, _⟩, false => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 5 false z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 5 false z)) gn127_9 (by decide +kernel))
      | ⟨5, _⟩, true => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 5 true z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 5 true z)) gn130_10 (by decide +kernel))
      | ⟨6, _⟩, false => r0
      | ⟨6, _⟩, true => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 6 true z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 6 true z)) gn131_10 (by decide +kernel))
      | ⟨7, _⟩, false => r0
      | ⟨7, _⟩, true => (rT (Φ := fun z => (ttZ 8 GT0) (insZ 7 true z)) (Ψ := fun z => (ttZ 8 GT0) (insZ 7 true z)) gn133_9 (by decide +kernel))
      | ⟨_ + 8, h⟩, _ => absurd h (by omega))
    [(0, 2, false, true, true), (0, 4, false, true, true), (2, 4, false, true, true), (2, 4, false, true, false), (0, 7, true, true, true), (5, 7, true, false, true), (6, 7, true, false, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (rT gn186_11 (by decide +kernel))
      · exact (rT gn189_11 (by decide +kernel))
      · exact (rT gn230_11 (by decide +kernel))
      · exact (rR 4 false 11 (rT gn234_11 (by decide +kernel)) 193 0 [1, 2, 4, 8, 16, 32, 64, 128, 193] 97 0 (by decide +kernel))
      · exact (rT gn270_11 (by decide +kernel))
      · exact (rR 5 false 11 (rT gn307_11 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7, 7, 7, 7] 7 0 (by decide +kernel))
      · exact (rR 6 false 11 (rT gn373_11 (by decide +kernel)) 7 0 [1, 2, 4, 7, 7, 7, 7, 7, 7] 7 0 (by decide +kernel)))
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g53_lb : LB 8 (zf 8 g53) 12 := by
  have h := lbzZ (n := 8) g53 g53 (ttZ 8 GT0) (ttZ 8 GT0) 12 gn374_12 (by decide +kernel) (by decide +kernel)
  exact h _ (fun _ hx => hx) (fun _ hx => hx)

end P115628

end PEqualNP.Outside.L_meta_139092

theorem PEqualNP.Outside.L_meta_139092 :
    ∃ (s : ℕ) (f : (Fin 12 → Bool) → Bool), Monotone f ∧
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
        (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧
        ∀ x : Fin 12 → Bool, C.eval (List.ofFn x) = f x) ∧
      ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
        ∀ x : Fin 12 → Bool, C.eval (List.ofFn x) = f x) :=
  PEqualNP.Outside.L_meta_139092.P115628.saving29 PEqualNP.Outside.L_meta_139092.P115628.g53_lb
