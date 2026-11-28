import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1580

open Classical
open PEqualNP.CircuitLowerBounds

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_stepW_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepW]
    omega

lemma foldl_stepW_getD_lt (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hi' : i < (stepW w g).length := by
      simp only [stepW, List.length_append, List.length_singleton]
      omega
    rw [List.foldl_cons, ih (stepW w g) hi']
    simp only [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wires_getD_input (C : Circuit) (inp : List Bool) (i : Nat) (hi : i < inp.length) :
    (C.wires inp).getD i false = inp.getD i false :=
  foldl_stepW_getD_lt C.gates inp i hi

lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : Nat)
    (hj : j < C.gates.length)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack inp.length C) :
    (C.wires inp).getD (inp.length + j) false =
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op.eval
        ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.map
          fun i => (C.wires inp).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc C.gates
        = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [h2]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  have hg : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
    simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  set w1 := (C.gates.take j).foldl stepW inp
  have hw1_len : w1.length = inp.length + j := by
    rw [foldl_stepW_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hwires : C.wires inp = (C.gates.drop (j + 1)).foldl stepW (stepW w1 C.gates[j]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hlt : inp.length + j < (stepW w1 C.gates[j]).length := by
    simp only [stepW, List.length_append, List.length_singleton, hw1_len]
    omega
  have hget : (stepW w1 C.gates[j]).getD (inp.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => w1.getD i false) := by
    simp only [stepW, List.getD_eq_getElem?_getD]
    have hge : w1.length ≤ inp.length + j := by omega
    rw [List.getElem?_append_right hge]
    have hsub : inp.length + j - w1.length = 0 := by omega
    rw [hsub]
    simp
  have hLHS : (C.wires inp).getD (inp.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => w1.getD i false) := by
    rw [hwires, foldl_stepW_getD_lt _ _ _ hlt, hget]
  rw [hLHS, hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < inp.length + j := by
    have := hRB j hj i
    rw [hg] at this
    exact this hi
  have hi_w1 : i < w1.length := by omega
  have h1 : (C.wires inp).getD i false = w1.getD i false := by
    rw [hwires]
    have hi_s : i < (stepW w1 C.gates[j]).length := by
      simp only [stepW, List.length_append, List.length_singleton]
      omega
    rw [foldl_stepW_getD_lt _ _ _ hi_s]
    simp only [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi_w1]
  exact h1.symm

def wireFn {n : Nat} (C : Circuit) (x : Fin n → Bool) (v : Nat) : Bool :=
  (C.wires (List.ofFn x ++ [false, true])).getD v false

lemma wireFn_input {n : Nat} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    wireFn C x i.val = x i := by
  unfold wireFn
  have hlen : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
  have hi : i.val < (List.ofFn x ++ [false, true]).length := by omega
  rw [wires_getD_input C _ i.val hi]
  have hi' : i.val < (List.ofFn x).length := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
    List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

lemma wireFn_false {n : Nat} (C : Circuit) (x : Fin n → Bool) :
    wireFn C x n = false := by
  unfold wireFn
  have hlen : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
  have hi : n < (List.ofFn x ++ [false, true]).length := by omega
  rw [wires_getD_input C _ n hi]
  have hge : (List.ofFn x).length ≤ n := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma wireFn_true {n : Nat} (C : Circuit) (x : Fin n → Bool) :
    wireFn C x (n + 1) = true := by
  unfold wireFn
  have hlen : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
  have hi : n + 1 < (List.ofFn x ++ [false, true]).length := by omega
  rw [wires_getD_input C _ (n + 1) hi]
  have hge : (List.ofFn x).length ≤ n + 1 := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn]
  have hsub : n + 1 - n = 1 := by omega
  rw [hsub]
  simp

lemma wireFn_gate {n : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.gates.length) :
    wireFn C x (n + 2 + j) =
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op.eval
        ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.map (wireFn C x)) := by
  unfold wireFn
  have hlen : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
  have hRB' : PEqualNP.MetaComplexity.NestedCover.ReadsBack (List.ofFn x ++ [false, true]).length C := by
    rw [hlen]; exact hRB
  have h := wires_getD_gate C (List.ofFn x ++ [false, true]) j hj hRB'
  rw [hlen] at h
  exact h

noncomputable def rowsP {n k : Nat} (C : Circuit) (sample : Fin k → Fin n → Bool)
    (j : Nat) (p q : Bool) : Prop :=
  ∃ t : Fin k,
    wireFn C (sample t) ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 0 0) = p ∧
    wireFn C (sample t) ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 1 0) = q

noncomputable def childrenAnd (a b : Nat) (p q : Bool) (rTF rFT : Prop) : Finset (Nat × Bool) :=
  if p = true ∧ q = true then {(a, true), (b, true)}
  else if p = false ∧ q = true then {(a, false)}
  else if p = true ∧ q = false then {(b, false)}
  else if rTF ∧ ¬ rFT then {(b, false)}
  else {(a, false)}

noncomputable def childrenOr (a b : Nat) (p q : Bool) (rTF rFT : Prop) : Finset (Nat × Bool) :=
  if p = false ∧ q = false then {(a, false), (b, false)}
  else if p = true ∧ q = false then {(a, true)}
  else if p = false ∧ q = true then {(b, true)}
  else if rFT ∧ ¬ rTF then {(b, true)}
  else {(a, true)}

noncomputable def childrenGate {n k : Nat} (C : Circuit) (sample : Fin k → Fin n → Bool)
    (t : Fin k) (j : Nat) : Finset (Nat × Bool) :=
  let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
  let a := g.inputs.getD 0 0
  let b := g.inputs.getD 1 0
  let p := wireFn C (sample t) a
  let q := wireFn C (sample t) b
  if g.inputs.length = 0 then ∅
  else if g.op = .not then {(a, p)}
  else if g.inputs.length = 1 ∨ a = b then {(a, p)}
  else if g.op = .and then childrenAnd a b p q (rowsP C sample j true false) (rowsP C sample j false true)
  else if g.op = .or then childrenOr a b p q (rowsP C sample j true false) (rowsP C sample j false true)
  else ∅

noncomputable def children {n k : Nat} (C : Circuit) (sample : Fin k → Fin n → Bool)
    (t : Fin k) (v : Nat) : Finset (Nat × Bool) :=
  if n + 2 ≤ v ∧ v - (n + 2) < C.size then
    childrenGate C sample t (v - (n + 2))
  else ∅

lemma children_gate_eq {n k : Nat} (C : Circuit) (sample : Fin k → Fin n → Bool)
    (t : Fin k) (j : Nat) (hj : j < C.size) :
    children C sample t (n + 2 + j) = childrenGate C sample t j := by
  unfold children
  have hc : n + 2 ≤ n + 2 + j ∧ n + 2 + j - (n + 2) < C.size := ⟨by omega, by omega⟩
  rw [if_pos hc]
  have hsub : n + 2 + j - (n + 2) = j := by omega
  rw [hsub]

lemma childrenAnd_mem {a b : Nat} {p q : Bool} {rTF rFT : Prop} {u : Nat × Bool}
    (hu : u ∈ childrenAnd a b p q rTF rFT) : u = (a, p) ∨ u = (b, q) := by
  unfold childrenAnd at hu
  cases p <;> cases q
  · simp only [Bool.false_eq_true, and_self, ↓reduceIte, true_and, and_false] at hu
    split_ifs at hu <;> rw [Finset.mem_singleton] at hu <;> simp [hu]
  · simp only [Bool.false_eq_true, and_true, ↓reduceIte, true_and, Finset.mem_singleton] at hu
    exact Or.inl hu
  · simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, ↓reduceIte,
      Finset.mem_singleton] at hu
    exact Or.inr hu
  · simp only [and_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu

lemma childrenOr_mem {a b : Nat} {p q : Bool} {rTF rFT : Prop} {u : Nat × Bool}
    (hu : u ∈ childrenOr a b p q rTF rFT) : u = (a, p) ∨ u = (b, q) := by
  unfold childrenOr at hu
  cases p <;> cases q
  · simp only [and_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, false_and, true_and, Finset.mem_singleton] at hu
    exact Or.inr hu
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self, Finset.mem_singleton] at hu
    exact Or.inl hu
  · simp only [Bool.true_eq_false, and_self, ↓reduceIte, and_false, false_and] at hu
    split_ifs at hu <;> rw [Finset.mem_singleton] at hu <;> simp [hu]

lemma childrenAnd_cert {a b : Nat} {p q ya yb : Bool} {rTF rFT : Prop}
    (h : ∀ u ∈ childrenAnd a b p q rTF rFT, (if u.1 = a then ya else yb) = u.2)
    (hab : a ≠ b) :
    (ya && yb) = (p && q) := by
  have hba : b ≠ a := hab.symm
  unfold childrenAnd at h
  cases p <;> cases q
  · simp only [Bool.false_eq_true, and_self, ↓reduceIte, true_and, and_false] at h
    by_cases hr : rTF ∧ ¬ rFT
    · rw [if_pos hr] at h
      have hb := h (b, false) (Finset.mem_singleton_self _)
      simp only [hba, ↓reduceIte] at hb
      simp [hb]
    · rw [if_neg hr] at h
      have ha := h (a, false) (Finset.mem_singleton_self _)
      simp only [↓reduceIte] at ha
      simp [ha]
  · simp only [Bool.false_eq_true, and_true, ↓reduceIte, true_and] at h
    have ha := h (a, false) (Finset.mem_singleton_self _)
    simp only [↓reduceIte] at ha
    simp [ha]
  · simp only [Bool.false_eq_true, true_and, ↓reduceIte, false_and] at h
    have hb := h (b, false) (Finset.mem_singleton_self _)
    simp only [hba, ↓reduceIte] at hb
    simp [hb]
  · simp only [and_self, ↓reduceIte] at h
    have ha := h (a, true) (Finset.mem_insert_self _ _)
    have hb := h (b, true) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [↓reduceIte, hba] at ha hb
    simp [ha, hb]

lemma childrenOr_cert {a b : Nat} {p q ya yb : Bool} {rTF rFT : Prop}
    (h : ∀ u ∈ childrenOr a b p q rTF rFT, (if u.1 = a then ya else yb) = u.2)
    (hab : a ≠ b) :
    (ya || yb) = (p || q) := by
  have hba : b ≠ a := hab.symm
  unfold childrenOr at h
  cases p <;> cases q
  · simp only [and_self, ↓reduceIte] at h
    have ha := h (a, false) (Finset.mem_insert_self _ _)
    have hb := h (b, false) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [↓reduceIte, hba] at ha hb
    simp [ha, hb]
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, false_and, true_and] at h
    have hb := h (b, true) (Finset.mem_singleton_self _)
    simp only [hba, ↓reduceIte] at hb
    simp [hb]
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self] at h
    have ha := h (a, true) (Finset.mem_singleton_self _)
    simp only [↓reduceIte] at ha
    simp [ha]
  · simp only [Bool.true_eq_false, and_self, ↓reduceIte, and_false, false_and] at h
    by_cases hr : rFT ∧ ¬ rTF
    · rw [if_pos hr] at h
      have hb := h (b, true) (Finset.mem_singleton_self _)
      simp only [hba, ↓reduceIte] at hb
      simp [hb]
    · rw [if_neg hr] at h
      have ha := h (a, true) (Finset.mem_singleton_self _)
      simp only [↓reduceIte] at ha
      simp [ha]

lemma childrenGate_lt_and_val {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (j : Nat) (hj : j < C.size) :
    ∀ u ∈ childrenGate C sample t j, u.1 < n + 2 + j ∧ u.2 = wireFn C (sample t) u.1 := by
  intro u hu
  set g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
  set a := g.inputs.getD 0 0
  set b := g.inputs.getD 1 0
  have ha_lt : 0 < g.inputs.length → a < n + 2 + j := fun hpos => by
    apply hRB j hj
    simp only [a, g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hb_lt : 1 < g.inputs.length → b < n + 2 + j := fun hpos => by
    apply hRB j hj
    simp only [b, g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  unfold childrenGate at hu
  change u ∈ (if g.inputs.length = 0 then ∅
    else if g.op = .not then {(a, wireFn C (sample t) a)}
    else if g.inputs.length = 1 ∨ a = b then {(a, wireFn C (sample t) a)}
    else if g.op = .and then childrenAnd a b (wireFn C (sample t) a) (wireFn C (sample t) b)
      (rowsP C sample j true false) (rowsP C sample j false true)
    else if g.op = .or then childrenOr a b (wireFn C (sample t) a) (wireFn C (sample t) b)
      (rowsP C sample j true false) (rowsP C sample j false true)
    else ∅) at hu
  split_ifs at hu with h0 hnot h1 hand hor
  · exact False.elim (Finset.notMem_empty _ hu)
  · rw [Finset.mem_singleton] at hu; subst hu; exact ⟨ha_lt (by omega), rfl⟩
  · rw [Finset.mem_singleton] at hu; subst hu; exact ⟨ha_lt (by omega), rfl⟩
  · rcases childrenAnd_mem hu with rfl | rfl
    · exact ⟨ha_lt (by omega), rfl⟩
    · exact ⟨hb_lt (by omega), rfl⟩
  · rcases childrenOr_mem hu with rfl | rfl
    · exact ⟨ha_lt (by omega), rfl⟩
    · exact ⟨hb_lt (by omega), rfl⟩
  · exact False.elim (Finset.notMem_empty _ hu)

lemma children_lt_and_val {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (v : Nat) :
    ∀ u ∈ children C sample t v, u.1 < v ∧ u.2 = wireFn C (sample t) u.1 := by
  intro u hu
  unfold children at hu
  by_cases hc : n + 2 ≤ v ∧ v - (n + 2) < C.size
  · rw [if_pos hc] at hu
    have h := childrenGate_lt_and_val C hRB sample t (v - (n + 2)) hc.2 u hu
    exact ⟨by omega, h.2⟩
  · rw [if_neg hc] at hu
    exact False.elim (Finset.notMem_empty _ hu)

lemma children_cert {n k : Nat} (C : Circuit)
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (y : Fin n → Bool)
    (j : Nat) (hj : j < C.size)
    (hch : ∀ u ∈ childrenGate C sample t j, wireFn C y u.1 = u.2) :
    wireFn C y (n + 2 + j) = wireFn C (sample t) (n + 2 + j) := by
  rw [wireFn_gate C hRB y j hj, wireFn_gate C hRB (sample t) j hj]
  set g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
  have hgmem : g ∈ C.gates := by
    have : g = C.gates[j] := by
      simp only [g, PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]
    rw [this]
    exact List.getElem_mem hj
  rcases hF g hgmem with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hinputs : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [GateOp.eval]
  · have hne0 : g.inputs.length ≠ 0 := by rw [hinputs]; simp
    have hlen1 : g.inputs.length = 1 := by rw [hinputs]; rfl
    have ha0 : g.inputs.getD 0 0 = a := by rw [hinputs]; rfl
    have ha : (a, wireFn C (sample t) a) ∈ childrenGate C sample t j := by
      unfold childrenGate
      change (a, wireFn C (sample t) a) ∈ (if g.inputs.length = 0 then ∅
        else if g.op = .not then {(g.inputs.getD 0 0, wireFn C (sample t) (g.inputs.getD 0 0))}
        else if g.inputs.length = 1 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0 then
          {(g.inputs.getD 0 0, wireFn C (sample t) (g.inputs.getD 0 0))}
        else _)
      rw [if_neg hne0]
      by_cases hnot : g.op = .not
      · rw [if_pos hnot, ha0]; exact Finset.mem_singleton_self _
      · rw [if_neg hnot, if_pos (Or.inl hlen1), ha0]; exact Finset.mem_singleton_self _
    have hya := hch _ ha
    simp only [List.map_cons, List.map_nil, hya]
  · have hne0 : g.inputs.length ≠ 0 := by rw [hinputs]; simp
    have ha0 : g.inputs.getD 0 0 = a := by rw [hinputs]; rfl
    have hb0 : g.inputs.getD 1 0 = b := by rw [hinputs]; rfl
    by_cases hnot : g.op = .not
    · have ha : (a, wireFn C (sample t) a) ∈ childrenGate C sample t j := by
        unfold childrenGate
        change (a, wireFn C (sample t) a) ∈ (if g.inputs.length = 0 then ∅
          else if g.op = .not then {(g.inputs.getD 0 0, wireFn C (sample t) (g.inputs.getD 0 0))}
          else _)
        rw [if_neg hne0, if_pos hnot, ha0]
        exact Finset.mem_singleton_self _
      have hya := hch _ ha
      simp only [hnot, GateOp.eval, List.map_cons, List.headD_cons, hya]
    · by_cases hab : a = b
      · subst hab
        have ha : (a, wireFn C (sample t) a) ∈ childrenGate C sample t j := by
          unfold childrenGate
          change (a, wireFn C (sample t) a) ∈ (if g.inputs.length = 0 then ∅
            else if g.op = .not then _
            else if g.inputs.length = 1 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0 then
              {(g.inputs.getD 0 0, wireFn C (sample t) (g.inputs.getD 0 0))}
            else _)
          rw [if_neg hne0, if_neg hnot, if_pos (Or.inr (ha0.trans hb0.symm)), ha0]
          exact Finset.mem_singleton_self _
        have hya := hch _ ha
        simp only [List.map_cons, List.map_nil, hya]
      · have hne1 : ¬ (g.inputs.length = 1 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0) := by
          rw [hinputs]; simp [hab]
        rcases hop with hand | hor | hnot'
        · simp only [hand, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
            id_eq, Bool.and_true]
          apply childrenAnd_cert (rTF := rowsP C sample j true false) (rFT := rowsP C sample j false true) _ hab
          intro u hu
          have hu' : u ∈ childrenGate C sample t j := by
            unfold childrenGate
            change u ∈ (if g.inputs.length = 0 then ∅
              else if g.op = .not then _
              else if g.inputs.length = 1 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0 then _
              else if g.op = .and then _ else _)
            rw [if_neg hne0, if_neg hnot, if_neg hne1, if_pos hand, ha0, hb0]
            exact hu
          have hy := hch u hu'
          rcases childrenAnd_mem hu with rfl | rfl
          · simp [hy]
          · have hba : b ≠ a := Ne.symm hab
            simp [hba, hy]
        · have hnotand : g.op ≠ .and := by rw [hor]; intro h; exact GateOp.noConfusion h
          simp only [hor, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false]
          apply childrenOr_cert (rTF := rowsP C sample j true false) (rFT := rowsP C sample j false true) _ hab
          intro u hu
          have hu' : u ∈ childrenGate C sample t j := by
            unfold childrenGate
            change u ∈ (if g.inputs.length = 0 then ∅
              else if g.op = .not then _
              else if g.inputs.length = 1 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0 then _
              else if g.op = .and then _
              else if g.op = .or then _ else _)
            rw [if_neg hne0, if_neg hnot, if_neg hne1, if_neg hnotand, if_pos hor, ha0, hb0]
            exact hu
          have hy := hch u hu'
          rcases childrenOr_mem hu with rfl | rfl
          · simp [hy]
          · have hba : b ≠ a := Ne.symm hab
            simp [hba, hy]
        · exact False.elim (hnot hnot')
  · rw [hinputs] at hlen
    simp at hlen

noncomputable def traceV {n k : Nat} (C : Circuit) (sample : Fin k → Fin n → Bool)
    (t : Fin k) : Nat → Finset (Nat × Bool) :=
  WellFounded.fix Nat.lt_wfRel.wf (fun v ih =>
    insert (v, wireFn C (sample t) v)
      ((children C sample t v).biUnion (fun u =>
        if hu : u.1 < v then ih u.1 hu else ∅)))

lemma traceV_eq {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (v : Nat) :
    traceV C sample t v =
      insert (v, wireFn C (sample t) v)
        ((children C sample t v).biUnion (fun u => traceV C sample t u.1)) := by
  unfold traceV
  rw [WellFounded.fix_eq]
  congr 1
  apply Finset.biUnion_congr rfl
  intro u hu
  have hlt := (children_lt_and_val C hRB sample t v u hu).1
  rw [dite_eq_left_iff]
  intro hnot
  exact False.elim (hnot hlt)

lemma self_mem_traceV {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (v : Nat) :
    (v, wireFn C (sample t) v) ∈ traceV C sample t v := by
  rw [traceV_eq C hRB]
  exact Finset.mem_insert_self _ _

lemma traceV_sub_of_child {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (v : Nat)
    {u : Nat × Bool} (hu : u ∈ children C sample t v) :
    traceV C sample t u.1 ⊆ traceV C sample t v := by
  intro x hx
  rw [traceV_eq C hRB]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩)

lemma traceV_val_eq {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) :
    ∀ v : Nat, ∀ x ∈ traceV C sample t v, x.2 = wireFn C (sample t) x.1 ∧ x.1 ≤ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro x hx
    rw [traceV_eq C hRB] at hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact ⟨rfl, Nat.le_refl _⟩
    · rcases Finset.mem_biUnion.mp hmem with ⟨u, hu, hxu⟩
      have hlt := (children_lt_and_val C hRB sample t v u hu).1
      have hres := ih u.1 hlt x hxu
      exact ⟨hres.1, Nat.le_trans hres.2 (Nat.le_of_lt hlt)⟩

lemma traceV_closed {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) :
    ∀ v : Nat, ∀ x ∈ traceV C sample t v, ∀ u ∈ children C sample t x.1, u ∈ traceV C sample t v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro x hx u hu
    rw [traceV_eq C hRB] at hx ⊢
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩)
      have hval := (children_lt_and_val C hRB sample t v u hu).2
      have hself := self_mem_traceV C hRB sample t u.1
      rw [← hval] at hself
      exact hself
    · rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hxw⟩
      have hlt := (children_lt_and_val C hRB sample t v w hw).1
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hw, ih w.1 hlt x hxw u hu⟩)

lemma traceV_cert {n k : Nat} (C : Circuit)
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (y : Fin n → Bool) :
    ∀ v : Nat, v < n + 2 + C.size →
      (∀ i : Fin n, (i.val, sample t i) ∈ traceV C sample t v → y i = sample t i) →
      wireFn C y v = wireFn C (sample t) v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv hagree
    by_cases hlt : v < n
    · have hself := self_mem_traceV C hRB sample t v
      rw [wireFn_input C (sample t) ⟨v, hlt⟩] at hself
      have hy := hagree ⟨v, hlt⟩ hself
      rw [wireFn_input C y ⟨v, hlt⟩, wireFn_input C (sample t) ⟨v, hlt⟩, hy]
    · by_cases heq0 : v = n
      · subst heq0
        rw [wireFn_false, wireFn_false]
      · by_cases heq1 : v = n + 1
        · subst heq1
          rw [wireFn_true, wireFn_true]
        · have hj : v - (n + 2) < C.size := by omega
          have hveq : n + 2 + (v - (n + 2)) = v := by omega
          rw [← hveq]
          apply children_cert C hF hRB sample t y (v - (n + 2)) hj
          intro u hu
          have hu' : u ∈ children C sample t v := by
            rw [← hveq, children_gate_eq C sample t (v - (n + 2)) hj]
            exact hu
          have hcv := children_lt_and_val C hRB sample t v u hu'
          rw [hcv.2]
          apply ih u.1 hcv.1 (by omega)
          intro i hi
          exact hagree i (traceV_sub_of_child C hRB sample t v hu' hi)

lemma eqvGen_empty_eq {α : Type*} {a b : α} (h : Relation.EqvGen (fun _ _ : α => False) a b) : a = b := by
  induction h with
  | rel _ _ hf => exact False.elim hf
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma graph_verts_le_edges_add_comps {α : Type*}
    (key : α → Nat) (hkey : Function.Injective key)
    (V : Finset α) (E : Finset (α × α))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) :
    let adj := fun x y : α => (x, y) ∈ E ∨ (y, x) ∈ E
    let comps := (V.filter (fun x => ∀ y ∈ V, Relation.EqvGen adj y x → key x ≤ key y)).card
    V.card ≤ E.card + comps := by
  induction E using Finset.induction_on with
  | empty =>
    intro adj comps
    have hfilt : V.filter (fun x => ∀ y ∈ V, Relation.EqvGen adj y x → key x ≤ key y) = V := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _ y _ hrel
      have hrel' : Relation.EqvGen (fun _ _ : α => False) y x := by
        have hfalse : adj = (fun _ _ : α => False) := by
          funext a b; simp [adj]
        rwa [hfalse] at hrel
      have hxy := eqvGen_empty_eq hrel'
      subst hxy
      exact Nat.le_refl _
    simp [comps, hfilt]
  | insert e E he ih =>
    have hE' : ∀ e' ∈ E, e'.1 ∈ V ∧ e'.2 ∈ V := fun e' he' => hE e' (Finset.mem_insert_of_mem he')
    have hih := ih hE'
    dsimp only at hih ⊢
    set adj0 := fun x y : α => (x, y) ∈ E ∨ (y, x) ∈ E
    set adj1 := fun x y : α => (x, y) ∈ insert e E ∨ (y, x) ∈ insert e E
    set R0 := V.filter (fun x => ∀ y ∈ V, Relation.EqvGen adj0 y x → key x ≤ key y)
    set R1 := V.filter (fun x => ∀ y ∈ V, Relation.EqvGen adj1 y x → key x ≤ key y)
    have hmono : ∀ x y, Relation.EqvGen adj0 x y → Relation.EqvGen adj1 x y := by
      intro x y h
      induction h with
      | rel a b hab =>
        apply Relation.EqvGen.rel
        rcases hab with h1 | h2
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · exact Or.inr (Finset.mem_insert_of_mem h2)
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hsub : R1 ⊆ R0 := by
      intro x hx
      simp only [R0, R1, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, fun y hy hrel => hx.2 y hy (hmono y x hrel)⟩
    have hsplit : ∀ x y, Relation.EqvGen adj1 x y →
        Relation.EqvGen adj0 x y ∨
        (Relation.EqvGen adj0 x e.1 ∧ Relation.EqvGen adj0 e.2 y) ∨
        (Relation.EqvGen adj0 x e.2 ∧ Relation.EqvGen adj0 e.1 y) := by
      intro x y h
      induction h with
      | rel a b hab =>
        rcases hab with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hEq | hIn
          · have ha : a = e.1 := congrArg Prod.fst hEq
            have hb : b = e.2 := congrArg Prod.snd hEq
            exact Or.inr (Or.inl ⟨ha ▸ Relation.EqvGen.refl _, hb ▸ Relation.EqvGen.refl _⟩)
          · exact Or.inl (Relation.EqvGen.rel a b (Or.inl hIn))
        · rcases Finset.mem_insert.mp h2 with hEq | hIn
          · have hb : b = e.1 := congrArg Prod.fst hEq
            have ha : a = e.2 := congrArg Prod.snd hEq
            exact Or.inr (Or.inr ⟨ha ▸ Relation.EqvGen.refl _, hb ▸ Relation.EqvGen.refl _⟩)
          · exact Or.inl (Relation.EqvGen.rel a b (Or.inr hIn))
      | refl => exact Or.inl (Relation.EqvGen.refl _)
      | symm a b _ ih =>
        rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h0)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
    have hdiff_sub : ∀ x ∈ R0 \ R1, ∀ y ∈ R0 \ R1, x = y := by
      intro x hx y hy
      rw [Finset.mem_sdiff] at hx hy
      have hxV : x ∈ V := (Finset.mem_filter.mp hx.1).1
      have hyV : y ∈ V := (Finset.mem_filter.mp hy.1).1
      have hxMin := (Finset.mem_filter.mp hx.1).2
      have hyMin := (Finset.mem_filter.mp hy.1).2
      have hxn : ∃ zx ∈ V, Relation.EqvGen adj1 zx x ∧ key zx < key x := by
        by_contra hall
        apply hx.2
        refine Finset.mem_filter.mpr ⟨hxV, fun zx hzxV hzxRel => ?_⟩
        by_contra hlt
        exact hall ⟨zx, hzxV, hzxRel, by omega⟩
      have hyn : ∃ zy ∈ V, Relation.EqvGen adj1 zy y ∧ key zy < key y := by
        by_contra hall
        apply hy.2
        refine Finset.mem_filter.mpr ⟨hyV, fun zy hzyV hzyRel => ?_⟩
        by_contra hlt
        exact hall ⟨zy, hzyV, hzyRel, by omega⟩
      rcases hxn with ⟨zx, hzxV, hzxRel, hzxLt⟩
      rcases hyn with ⟨zy, hzyV, hzyRel, hzyLt⟩
      have hcaseX : (Relation.EqvGen adj0 zx e.1 ∧ Relation.EqvGen adj0 e.2 x) ∨
          (Relation.EqvGen adj0 zx e.2 ∧ Relation.EqvGen adj0 e.1 x) := by
        rcases hsplit zx x hzxRel with h0 | h1 | h2
        · have := hxMin zx hzxV h0; omega
        · exact Or.inl h1
        · exact Or.inr h2
      have hcaseY : (Relation.EqvGen adj0 zy e.1 ∧ Relation.EqvGen adj0 e.2 y) ∨
          (Relation.EqvGen adj0 zy e.2 ∧ Relation.EqvGen adj0 e.1 y) := by
        rcases hsplit zy y hzyRel with h0 | h1 | h2
        · have := hyMin zy hzyV h0; omega
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hcaseX with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ <;> rcases hcaseY with ⟨hya, hyb⟩ | ⟨hya, hyb⟩
      · have hxy0 : Relation.EqvGen adj0 x y := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxb) hyb
        have h1 := hxMin y hyV (Relation.EqvGen.symm _ _ hxy0)
        have h2 := hyMin x hxV hxy0
        exact hkey (by omega)
      · have hzx_le_y : key y ≤ key zx := hyMin zx hzxV (Relation.EqvGen.trans _ _ _ hxa hyb)
        have hzy_le_x : key x ≤ key zy := hxMin zy hzyV (Relation.EqvGen.trans _ _ _ hya hxb)
        omega
      · have hzx_le_y : key y ≤ key zx := hyMin zx hzxV (Relation.EqvGen.trans _ _ _ hxa hyb)
        have hzy_le_x : key x ≤ key zy := hxMin zy hzyV (Relation.EqvGen.trans _ _ _ hya hxb)
        omega
      · have hxy0 : Relation.EqvGen adj0 x y := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxb) hyb
        have h1 := hxMin y hyV (Relation.EqvGen.symm _ _ hxy0)
        have h2 := hyMin x hxV hxy0
        exact hkey (by omega)
    have hdiff_le : (R0 \ R1).card ≤ 1 := Finset.card_le_one.mpr hdiff_sub
    have hcard : R0.card = R1.card + (R0 \ R1).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [Finset.card_insert_of_notMem he]
    omega

lemma traceV_connected {n k : Nat} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (t : Fin k) (v₀ : Nat)
    (adj : Nat × Bool → Nat × Bool → Prop)
    (hadj : ∀ x u, x ∈ traceV C sample t v₀ → u ∈ children C sample t x.1 → adj x u) :
    ∀ v : Nat, traceV C sample t v ⊆ traceV C sample t v₀ →
      ∀ x ∈ traceV C sample t v, Relation.EqvGen adj (v, wireFn C (sample t) v) x := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hsub x hx
    rw [traceV_eq C hRB] at hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact Relation.EqvGen.refl _
    · rcases Finset.mem_biUnion.mp hmem with ⟨u, hu, hxu⟩
      have hcv := children_lt_and_val C hRB sample t v u hu
      have hself : (v, wireFn C (sample t) v) ∈ traceV C sample t v₀ :=
        hsub (self_mem_traceV C hRB sample t v)
      have hstep : Relation.EqvGen adj (v, wireFn C (sample t) v) u :=
        Relation.EqvGen.rel _ _ (hadj _ _ hself hu)
      have hsub_u : traceV C sample t u.1 ⊆ traceV C sample t v₀ :=
        Finset.Subset.trans (traceV_sub_of_child C hRB sample t v hu) hsub
      have hrest := ih u.1 hcv.1 hsub_u x hxu
      have hu_eq : (u.1, wireFn C (sample t) u.1) = u := by
        cases u; simp only [Prod.mk.injEq, true_and]; exact hcv.2.symm
      rw [hu_eq] at hrest
      exact Relation.EqvGen.trans _ _ _ hstep hrest

def pairKey (p : Nat × Bool) : Nat := 2 * p.1 + if p.2 then 1 else 0

lemma pairKey_inj : Function.Injective pairKey := by
  intro a b h
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases a2 <;> cases b2 <;> simp only [pairKey, Bool.false_eq_true, ↓reduceIte, add_zero] at h
  · exact Prod.ext (by omega) rfl
  · omega
  · omega
  · exact Prod.ext (by omega) rfl

lemma childrenAnd_sub_false {a b : Nat} {p q : Bool} {rTF rFT : Prop}
    (hfalse : (p && q) = false) :
    childrenAnd a b p q rTF rFT ⊆ {(a, false), (b, false)} ∧
    (¬ rFT → ¬ (p = false ∧ q = true) → rTF → childrenAnd a b p q rTF rFT ⊆ {(b, false)}) ∧
    (¬ rTF → ¬ (p = true ∧ q = false) → childrenAnd a b p q rTF rFT ⊆ {(a, false)}) := by
  cases p <;> cases q
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenAnd
      simp only [Bool.false_eq_true, eq_self_iff_true, and_self, and_false, true_and, false_and, ↓reduceIte]
      split_ifs <;> intro u hu <;> rw [Finset.mem_singleton] at hu <;> simp [hu]
    · intro h1 _ h2
      unfold childrenAnd
      simp only [Bool.false_eq_true, eq_self_iff_true, and_self, and_false, true_and, false_and, ↓reduceIte]
      rw [if_pos ⟨h2, h1⟩]
    · intro h1 _
      unfold childrenAnd
      simp only [Bool.false_eq_true, eq_self_iff_true, and_self, and_false, true_and, false_and, ↓reduceIte]
      rw [if_neg (fun h => h1 h.1)]
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenAnd
      simp only [Bool.false_eq_true, and_true, true_and, ↓reduceIte]
      intro u hu; rw [Finset.mem_singleton] at hu; simp [hu]
    · intro _ h _; exact False.elim (h ⟨rfl, rfl⟩)
    · intro _ _
      unfold childrenAnd
      simp only [Bool.false_eq_true, and_true, true_and, ↓reduceIte]
      exact Finset.Subset.refl _
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenAnd
      simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, ↓reduceIte]
      intro u hu; rw [Finset.mem_singleton] at hu; simp [hu]
    · intro _ _ _
      unfold childrenAnd
      simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, ↓reduceIte]
      exact Finset.Subset.refl _
    · intro _ h; exact False.elim (h ⟨rfl, rfl⟩)
  · simp at hfalse

lemma childrenOr_sub_true {a b : Nat} {p q : Bool} {rTF rFT : Prop}
    (htrue : (p || q) = true) :
    childrenOr a b p q rTF rFT ⊆ {(a, true), (b, true)} ∧
    (¬ rTF → ¬ (p = true ∧ q = false) → rFT → childrenOr a b p q rTF rFT ⊆ {(b, true)}) ∧
    (¬ rFT → ¬ (p = false ∧ q = true) → childrenOr a b p q rTF rFT ⊆ {(a, true)}) := by
  cases p <;> cases q
  · simp at htrue
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenOr
      simp only [Bool.true_eq_false, and_false, false_and, true_and, ↓reduceIte]
      intro u hu; rw [Finset.mem_singleton] at hu; simp [hu]
    · intro _ _ _
      unfold childrenOr
      simp only [Bool.true_eq_false, and_false, false_and, true_and, ↓reduceIte]
      exact Finset.Subset.refl _
    · intro _ h; exact False.elim (h ⟨rfl, rfl⟩)
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenOr
      simp only [Bool.true_eq_false, false_and, and_self, ↓reduceIte]
      intro u hu; rw [Finset.mem_singleton] at hu; simp [hu]
    · intro _ h _; exact False.elim (h ⟨rfl, rfl⟩)
    · intro _ _
      unfold childrenOr
      simp only [Bool.true_eq_false, false_and, and_self, ↓reduceIte]
      exact Finset.Subset.refl _
  · refine ⟨?_, ?_, ?_⟩
    · unfold childrenOr
      simp only [Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
      split_ifs <;> intro u hu <;> rw [Finset.mem_singleton] at hu <;> simp [hu]
    · intro h1 _ h2
      unfold childrenOr
      simp only [Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
      rw [if_pos ⟨h2, h1⟩]
    · intro h1 _
      unfold childrenOr
      simp only [Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
      rw [if_neg (fun h => h1 h.1)]

lemma outN_bound {n k : Nat} (C : Circuit)
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (tap : Fin k → Fin (n + 2 + C.size))
    (x : Nat × Bool)
    (hxV : x ∈ Finset.univ.biUnion (fun t : Fin k => traceV C sample t (tap t).val)) :
    let outN := (Finset.univ.filter (fun t : Fin k => x ∈ traceV C sample t (tap t).val)).biUnion
      (fun t => children C sample t x.1)
    let binary := (Finset.range C.size).filter (fun j =>
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op ≠ .not ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.length = 2 ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 0 0 ≠
        (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 1 0)
    let branching := binary.filter (fun j =>
      ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .and ∧ rowsP C sample j true true) ∨
      ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .or ∧ rowsP C sample j false false))
    let crossing := binary.filter (fun j =>
      rowsP C sample j true false ∧ rowsP C sample j false true)
    outN.card ≤ 2 ∧
      (2 ≤ outN.card →
        ∃ j < C.size, x.1 = n + 2 + j ∧
          ((j ∈ branching ∧ x.2 = decide ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .and)) ∨
           (j ∈ crossing ∧ x.2 = decide ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .or)))) := by
  intro outN binary branching crossing
  by_cases hgate : n + 2 ≤ x.1 ∧ x.1 - (n + 2) < C.size
  · set j := x.1 - (n + 2)
    set g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
    set a := g.inputs.getD 0 0
    set b := g.inputs.getD 1 0
    have hj : j < C.size := hgate.2
    have hx1 : x.1 = n + 2 + j := by omega
    have hch_eq : ∀ t : Fin k, children C sample t x.1 = childrenGate C sample t j := fun t => by
      rw [hx1, children_gate_eq C sample t j hj]
    have hgmem : g ∈ C.gates := by
      have : g = C.gates[j] := by
        simp only [g, PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj, Option.getD_some]
      rw [this]; exact List.getElem_mem hj
    rcases hF g hgmem with ⟨hop, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hx_val : ∀ t : Fin k, x ∈ traceV C sample t (tap t).val →
        wireFn C (sample t) (n + 2 + j) = x.2 := by
      intro t hxt
      have htv := (traceV_val_eq C hRB sample t (tap t).val x hxt).1
      rw [hx1] at htv
      exact htv.symm
    by_cases hlen0 : g.inputs.length = 0
    · have hempty : outN = ∅ := by
        ext u; simp only [outN, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_exists, not_and]
        intro t _ hu
        rw [hch_eq t] at hu
        unfold childrenGate at hu
        change u ∈ (if g.inputs.length = 0 then ∅ else _) at hu
        rw [if_pos hlen0] at hu
        exact Finset.notMem_empty _ hu
      rw [hempty, Finset.card_empty]
      exact ⟨by omega, fun h => by omega⟩
    · by_cases hnot : g.op = .not
      · have hsub1 : outN ⊆ {(a, !x.2)} := by
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
          have hxt := (Finset.mem_filter.mp ht).2
          have hxv := hx_val t hxt
          rw [wireFn_gate C hRB (sample t) j hj] at hxv
          have hpa : wireFn C (sample t) a = !x.2 := by
            have hpos : 0 < g.inputs.length := by omega
            rcases hgi : g.inputs with _ | ⟨a0, tl⟩
            · rw [hgi] at hpos; simp at hpos
            · simp only [g, hgi, hnot, GateOp.eval, List.map_cons, List.headD_cons] at hxv
              have ha0 : a = a0 := by simp [a, g, hgi]
              rw [ha0, ← hxv, Bool.not_not]
          rw [hch_eq t] at htu
          unfold childrenGate at htu
          change u ∈ (if g.inputs.length = 0 then ∅ else if g.op = .not then {(a, wireFn C (sample t) a)} else _) at htu
          rw [if_neg hlen0, if_pos hnot, Finset.mem_singleton] at htu
          rw [htu, Finset.mem_singleton, hpa]
        have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
        exact ⟨by omega, fun h => by omega⟩
      · by_cases hlen1 : g.inputs.length = 1 ∨ a = b
        · have hsub1 : outN ⊆ {(a, x.2)} := by
            intro u hu
            rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
            have hxt := (Finset.mem_filter.mp ht).2
            have hxv := hx_val t hxt
            rw [wireFn_gate C hRB (sample t) j hj] at hxv
            have hpa : wireFn C (sample t) a = x.2 := by
              rcases hgi : g.inputs with _ | ⟨a0, _ | ⟨b0, _ | ⟨c0, rest⟩⟩⟩
              · rw [hgi] at hlen0; simp at hlen0
              · have ha0 : a = a0 := by simp [a, g, hgi]
                rw [ha0]
                rcases hop with hand | hor | hnot'
                · simpa [g, hgi, hand, GateOp.eval] using hxv
                · simpa [g, hgi, hor, GateOp.eval] using hxv
                · exact False.elim (hnot hnot')
              · have hab : a0 = b0 := by
                  rcases hlen1 with h1 | h2
                  · rw [hgi] at h1; simp at h1
                  · simpa [a, b, g, hgi] using h2
                subst hab
                have ha0 : a = a0 := by simp [a, g, hgi]
                rw [ha0]
                rcases hop with hand | hor | hnot'
                · simpa [g, hgi, hand, GateOp.eval] using hxv
                · simpa [g, hgi, hor, GateOp.eval] using hxv
                · exact False.elim (hnot hnot')
              · rw [hgi] at hlen; simp at hlen
            rw [hch_eq t] at htu
            unfold childrenGate at htu
            change u ∈ (if g.inputs.length = 0 then ∅ else if g.op = .not then _
              else if g.inputs.length = 1 ∨ a = b then {(a, wireFn C (sample t) a)} else _) at htu
            rw [if_neg hlen0, if_neg hnot, if_pos hlen1, Finset.mem_singleton] at htu
            rw [htu, Finset.mem_singleton, hpa]
          have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
          exact ⟨by omega, fun h => by omega⟩
        · have hlen2 : g.inputs.length = 2 := by omega
          have hab : a ≠ b := fun h => hlen1 (Or.inr h)
          have hjbin : j ∈ binary :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hnot, hlen2, hab⟩
          have hgi_eq : g.inputs = [a, b] := by
            rcases hgi : g.inputs with _ | ⟨a0, _ | ⟨b0, _ | ⟨c0, rest⟩⟩⟩
            · rw [hgi] at hlen2; simp at hlen2
            · rw [hgi] at hlen2; simp at hlen2
            · have ha0 : a = a0 := by simp [a, g, hgi]
              have hb0 : b = b0 := by simp [b, g, hgi]
              rw [ha0, hb0]
            · rw [hgi] at hlen2; simp at hlen2
          rcases hop with hand | hor | hnot'
          · have hchA : ∀ t : Fin k, childrenGate C sample t j =
                childrenAnd a b (wireFn C (sample t) a) (wireFn C (sample t) b)
                  (rowsP C sample j true false) (rowsP C sample j false true) := fun t => by
              unfold childrenGate
              change (if g.inputs.length = 0 then ∅ else if g.op = .not then _
                else if g.inputs.length = 1 ∨ a = b then _ else if g.op = .and then _ else _) = _
              rw [if_neg hlen0, if_neg hnot, if_neg hlen1, if_pos hand]
            have hvalA : ∀ t : Fin k, x ∈ traceV C sample t (tap t).val →
                (wireFn C (sample t) a && wireFn C (sample t) b) = x.2 := fun t hxt => by
              have hxv := hx_val t hxt
              rw [wireFn_gate C hRB (sample t) j hj] at hxv
              simpa only [g, hgi_eq, hand, GateOp.eval, List.map_cons, List.map_nil,
                List.all_cons, List.all_nil, id_eq, Bool.and_true] using hxv
            cases hx2 : x.2
            · by_cases hcr : rowsP C sample j true false ∧ rowsP C sample j false true
              · have hsub2 : outN ⊆ {(a, false), (b, false)} := by
                  intro u hu
                  rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                  rw [hch_eq t, hchA t] at htu
                  have hff := hvalA t (Finset.mem_filter.mp ht).2
                  rw [hx2] at hff
                  exact (childrenAnd_sub_false hff).1 htu
                have hle2 : outN.card ≤ 2 := le_trans (Finset.card_le_card hsub2) Finset.card_le_two
                refine ⟨hle2, fun _ => ⟨j, hj, hx1, Or.inr ⟨Finset.mem_filter.mpr ⟨hjbin, hcr⟩, ?_⟩⟩⟩
                simp [g, hand]
              · by_cases htf : rowsP C sample j true false
                · have hnft : ¬ rowsP C sample j false true := fun h => hcr ⟨htf, h⟩
                  have hsub1 : outN ⊆ {(b, false)} := by
                    intro u hu
                    rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                    rw [hch_eq t, hchA t] at htu
                    have hff := hvalA t (Finset.mem_filter.mp ht).2
                    rw [hx2] at hff
                    exact (childrenAnd_sub_false hff).2.1 hnft (fun h => hnft ⟨t, h.1, h.2⟩) htf htu
                  have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
                  exact ⟨by omega, fun h => by omega⟩
                · have hsub1 : outN ⊆ {(a, false)} := by
                    intro u hu
                    rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                    rw [hch_eq t, hchA t] at htu
                    have hff := hvalA t (Finset.mem_filter.mp ht).2
                    rw [hx2] at hff
                    exact (childrenAnd_sub_false hff).2.2 htf (fun h => htf ⟨t, h.1, h.2⟩) htu
                  have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
                  exact ⟨by omega, fun h => by omega⟩
            · have hsub2 : outN ⊆ {(a, true), (b, true)} := by
                intro u hu
                rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                rw [hch_eq t, hchA t] at htu
                have htt := hvalA t (Finset.mem_filter.mp ht).2
                rw [hx2, Bool.and_eq_true] at htt
                unfold childrenAnd at htu
                rw [if_pos htt] at htu
                exact htu
              have hle2 : outN.card ≤ 2 := le_trans (Finset.card_le_card hsub2) Finset.card_le_two
              refine ⟨hle2, fun _ => ?_⟩
              rcases Finset.mem_biUnion.mp hxV with ⟨t0, _, hxt0⟩
              have htt := hvalA t0 hxt0
              rw [hx2, Bool.and_eq_true] at htt
              have hbr : j ∈ branching :=
                Finset.mem_filter.mpr ⟨hjbin, Or.inl ⟨hand, ⟨t0, htt.1, htt.2⟩⟩⟩
              exact ⟨j, hj, hx1, Or.inl ⟨hbr, by simp [g, hand]⟩⟩
          · have hnotand : g.op ≠ .and := by rw [hor]; intro h; exact GateOp.noConfusion h
            have hchO : ∀ t : Fin k, childrenGate C sample t j =
                childrenOr a b (wireFn C (sample t) a) (wireFn C (sample t) b)
                  (rowsP C sample j true false) (rowsP C sample j false true) := fun t => by
              unfold childrenGate
              change (if g.inputs.length = 0 then ∅ else if g.op = .not then _
                else if g.inputs.length = 1 ∨ a = b then _ else if g.op = .and then _
                else if g.op = .or then _ else _) = _
              rw [if_neg hlen0, if_neg hnot, if_neg hlen1, if_neg hnotand, if_pos hor]
            have hvalO : ∀ t : Fin k, x ∈ traceV C sample t (tap t).val →
                (wireFn C (sample t) a || wireFn C (sample t) b) = x.2 := fun t hxt => by
              have hxv := hx_val t hxt
              rw [wireFn_gate C hRB (sample t) j hj] at hxv
              simpa only [g, hgi_eq, hor, GateOp.eval, List.map_cons, List.map_nil,
                List.any_cons, List.any_nil, id_eq, Bool.or_false] using hxv
            cases hx2 : x.2
            · have hsub2 : outN ⊆ {(a, false), (b, false)} := by
                intro u hu
                rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                rw [hch_eq t, hchO t] at htu
                have hff := hvalO t (Finset.mem_filter.mp ht).2
                rw [hx2, Bool.or_eq_false_iff] at hff
                unfold childrenOr at htu
                rw [if_pos hff] at htu
                exact htu
              have hle2 : outN.card ≤ 2 := le_trans (Finset.card_le_card hsub2) Finset.card_le_two
              refine ⟨hle2, fun _ => ?_⟩
              rcases Finset.mem_biUnion.mp hxV with ⟨t0, _, hxt0⟩
              have hff := hvalO t0 hxt0
              rw [hx2, Bool.or_eq_false_iff] at hff
              have hbr : j ∈ branching :=
                Finset.mem_filter.mpr ⟨hjbin, Or.inr ⟨hor, ⟨t0, hff.1, hff.2⟩⟩⟩
              exact ⟨j, hj, hx1, Or.inl ⟨hbr, by simp [g, hor]⟩⟩
            · by_cases hcr : rowsP C sample j true false ∧ rowsP C sample j false true
              · have hsub2 : outN ⊆ {(a, true), (b, true)} := by
                  intro u hu
                  rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                  rw [hch_eq t, hchO t] at htu
                  have htt := hvalO t (Finset.mem_filter.mp ht).2
                  rw [hx2] at htt
                  exact (childrenOr_sub_true htt).1 htu
                have hle2 : outN.card ≤ 2 := le_trans (Finset.card_le_card hsub2) Finset.card_le_two
                refine ⟨hle2, fun _ => ⟨j, hj, hx1, Or.inr ⟨Finset.mem_filter.mpr ⟨hjbin, hcr⟩, ?_⟩⟩⟩
                simp [g, hor]
              · by_cases hft : rowsP C sample j false true
                · have hntf : ¬ rowsP C sample j true false := fun h => hcr ⟨h, hft⟩
                  have hsub1 : outN ⊆ {(b, true)} := by
                    intro u hu
                    rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                    rw [hch_eq t, hchO t] at htu
                    have htt := hvalO t (Finset.mem_filter.mp ht).2
                    rw [hx2] at htt
                    exact (childrenOr_sub_true htt).2.1 hntf (fun h => hntf ⟨t, h.1, h.2⟩) hft htu
                  have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
                  exact ⟨by omega, fun h => by omega⟩
                · have hsub1 : outN ⊆ {(a, true)} := by
                    intro u hu
                    rcases Finset.mem_biUnion.mp hu with ⟨t, ht, htu⟩
                    rw [hch_eq t, hchO t] at htu
                    have htt := hvalO t (Finset.mem_filter.mp ht).2
                    rw [hx2] at htt
                    exact (childrenOr_sub_true htt).2.2 hft (fun h => hft ⟨t, h.1, h.2⟩) htu
                  have hle1 : outN.card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
                  exact ⟨by omega, fun h => by omega⟩
          · exact False.elim (hnot hnot')
  · have hempty : outN = ∅ := by
      ext u; simp only [outN, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro t _ hu
      unfold children at hu
      rw [if_neg hgate] at hu
      exact Finset.notMem_empty _ hu
    rw [hempty, Finset.card_empty]
    exact ⟨by omega, fun h => by omega⟩

lemma main_thm (n k : Nat) (C : Circuit)
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + 2) C)
    (sample : Fin k → Fin n → Bool) (tap : Fin k → Fin (n + 2 + C.size)) :
    let binary := (Finset.range C.size).filter (fun j =>
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op ≠ .not ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.length = 2 ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 0 0 ≠
        (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.getD 1 0)
    let branching := binary.filter (fun j =>
      ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .and ∧ rowsP C sample j true true) ∨
      ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .or ∧ rowsP C sample j false false))
    let crossing := binary.filter (fun j =>
      rowsP C sample j true false ∧ rowsP C sample j false true)
    ∃ S : Fin k → Finset (Fin n),
      (∀ t (y : Fin n → Bool), (∀ i ∈ S t, y i = sample t i) →
        wireFn C y (tap t).val = wireFn C (sample t) (tap t).val) ∧
      let labels := fun t : Fin k => (S t).image (fun i => (i, sample t i))
      let linked := fun a b : Fin k =>
        (tap a = tap b ∧ wireFn C (sample a) (tap a).val = wireFn C (sample b) (tap b).val) ∨
        (∃ z, z ∈ labels a ∧ z ∈ labels b)
      let groups := (Finset.univ.filter (fun t : Fin k => ∀ s : Fin k,
        Relation.EqvGen linked s t → t.val ≤ s.val)).card
      (Finset.univ.biUnion labels).card ≤ branching.card + crossing.card + groups := by
  intro binary branching crossing
  let S : Fin k → Finset (Fin n) := fun t =>
    Finset.univ.filter (fun i : Fin n => (i.val, sample t i) ∈ traceV C sample t (tap t).val)
  refine ⟨S, ?_, ?_⟩
  · intro t y hagree
    apply traceV_cert C hF hRB sample t y (tap t).val (tap t).isLt
    intro i hi
    exact hagree i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · intro labels linked groups
    let V : Finset (Nat × Bool) := Finset.univ.biUnion (fun t : Fin k => traceV C sample t (tap t).val)
    let outN : Nat × Bool → Finset (Nat × Bool) := fun x =>
      (Finset.univ.filter (fun t : Fin k => x ∈ traceV C sample t (tap t).val)).biUnion
        (fun t => children C sample t x.1)
    let E : Finset ((Nat × Bool) × (Nat × Bool)) :=
      V.biUnion (fun x => (outN x).image (fun y => (x, y)))
    have hE_mem : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨x, hxV, hxe⟩
      rcases Finset.mem_image.mp hxe with ⟨y, hy, rfl⟩
      refine ⟨hxV, ?_⟩
      rcases Finset.mem_biUnion.mp hy with ⟨t, ht, hyt⟩
      have hxt : x ∈ traceV C sample t (tap t).val := (Finset.mem_filter.mp ht).2
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, traceV_closed C hRB sample t (tap t).val x hxt y hyt⟩
    have hE_card : E.card = ∑ x ∈ V, (outN x).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro x _
        exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨b, _, hEq⟩
        exact hxy (congrArg Prod.fst hEq).symm
    let adj := fun x y : Nat × Bool => (x, y) ∈ E ∨ (y, x) ∈ E
    let compReps := V.filter (fun x => ∀ y ∈ V, Relation.EqvGen adj y x → pairKey x ≤ pairKey y)
    have hVEc : V.card ≤ E.card + compReps.card :=
      graph_verts_le_edges_add_comps pairKey pairKey_inj V E hE_mem
    let leaves := V.filter (fun x => (outN x).card = 0)
    have hsum_id : E.card + leaves.card = V.card + ∑ x ∈ V, ((outN x).card - 1) := by
      rw [hE_card]
      have hL : leaves.card = ∑ x ∈ V, if (outN x).card = 0 then 1 else 0 := by
        exact Finset.card_filter _ _
      rw [hL, ← Finset.sum_add_distrib]
      have hR : V.card + ∑ x ∈ V, ((outN x).card - 1) = ∑ x ∈ V, (1 + ((outN x).card - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hR]
      apply Finset.sum_congr rfl
      intro x _
      cases h : (outN x).card with
      | zero => simp only [↓reduceIte, zero_add, Nat.zero_sub, add_zero]
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel]; omega
    have hlab_le_L : (Finset.univ.biUnion labels).card ≤ leaves.card := by
      let f : Fin n × Bool → Nat × Bool := fun p => (p.1.val, p.2)
      have hinj : Set.InjOn f (Finset.univ.biUnion labels : Set (Fin n × Bool)) := by
        intro a _ b _ h
        rcases a with ⟨a1, a2⟩
        rcases b with ⟨b1, b2⟩
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) h.2
      have hmaps : (Finset.univ.biUnion labels).image f ⊆ leaves := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
        rcases Finset.mem_image.mp hpt with ⟨i, hiS, rfl⟩
        have hiV : (i.val, sample t i) ∈ traceV C sample t (tap t).val := (Finset.mem_filter.mp hiS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hiV⟩, ?_⟩
        have hempty : outN (i.val, sample t i) = ∅ := by
          ext u
          simp only [outN, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_exists, not_and]
          intro t' _ hu
          unfold children at hu
          have hnotge : ¬ (n + 2 ≤ i.val ∧ i.val - (n + 2) < C.size) := by omega
          rw [if_neg hnotge] at hu
          exact Finset.notMem_empty _ hu
        rw [hempty, Finset.card_empty]
      calc (Finset.univ.biUnion labels).card
          = ((Finset.univ.biUnion labels).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ leaves.card := Finset.card_le_card hmaps
    let root : Fin k → Nat × Bool := fun t => ((tap t).val, wireFn C (sample t) (tap t).val)
    have htrace_conn : ∀ t : Fin k, ∀ x ∈ traceV C sample t (tap t).val,
        Relation.EqvGen adj (root t) x := by
      intro t x hx
      apply traceV_connected C hRB sample t (tap t).val adj _ (tap t).val (Finset.Subset.refl _) x hx
      intro y u hy hu
      left
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hy⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hy⟩, hu⟩
    have hlinked_conn : ∀ a b : Fin k, Relation.EqvGen linked a b →
        Relation.EqvGen adj (root a) (root b) := by
      intro a b h
      induction h with
      | rel x y hxy =>
        rcases hxy with ⟨htap, hval⟩ | ⟨z, hza, hzb⟩
        · have heq : root x = root y := Prod.ext (congrArg Fin.val htap) hval
          rw [heq]
          exact Relation.EqvGen.refl _
        · rcases Finset.mem_image.mp hza with ⟨i, hiS, rfl⟩
          rcases Finset.mem_image.mp hzb with ⟨i', hi'S, hEq⟩
          have hii : i' = i := congrArg Prod.fst hEq
          have hss : sample y i' = sample x i := congrArg Prod.snd hEq
          have hx_in : (i.val, sample x i) ∈ traceV C sample x (tap x).val := (Finset.mem_filter.mp hiS).2
          have hy_in : (i.val, sample x i) ∈ traceV C sample y (tap y).val := by
            rw [← hss, ← hii]
            exact (Finset.mem_filter.mp hi'S).2
          exact Relation.EqvGen.trans _ _ _ (htrace_conn x _ hx_in)
            (Relation.EqvGen.symm _ _ (htrace_conn y _ hy_in))
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    let groupReps := Finset.univ.filter (fun t : Fin k => ∀ s : Fin k,
      Relation.EqvGen linked s t → t.val ≤ s.val)
    have hcomp_le_groups : compReps.card ≤ groups := by
      have hsurj : ∀ c ∈ compReps, ∃ g ∈ groupReps, Relation.EqvGen adj (root g) c := by
        intro c hc
        have hcV : c ∈ V := (Finset.mem_filter.mp hc).1
        rcases Finset.mem_biUnion.mp hcV with ⟨t, _, hct⟩
        have hne : (Finset.univ.filter (fun s : Fin k => Relation.EqvGen linked s t)).Nonempty :=
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, Relation.EqvGen.refl t⟩⟩
        obtain ⟨g, hgmem, hgmin⟩ := Finset.exists_min_image _ (fun s : Fin k => s.val) hne
        have hgt : Relation.EqvGen linked g t := (Finset.mem_filter.mp hgmem).2
        refine ⟨g, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun s hsg => ?_⟩
          have hst : Relation.EqvGen linked s t := Relation.EqvGen.trans _ _ _ hsg hgt
          exact hgmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hst⟩)
        · exact Relation.EqvGen.trans _ _ _ (hlinked_conn g t hgt) (htrace_conn t c hct)
      choose f hfmem hfconn using hsurj
      let f' : compReps → groupReps := fun c => ⟨f c.val c.property, hfmem c.val c.property⟩
      have hinj : Function.Injective f' := by
        intro c₁ c₂ heq
        have hfeq : f c₁.val c₁.property = f c₂.val c₂.property := congrArg Subtype.val heq
        have hc1 := hfconn c₁.val c₁.property
        have hc2 := hfconn c₂.val c₂.property
        rw [hfeq] at hc1
        have hrel : Relation.EqvGen adj c₁.val c₂.val :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc1) hc2
        have h1V := (Finset.mem_filter.mp c₁.property).1
        have h1M := (Finset.mem_filter.mp c₁.property).2
        have h2V := (Finset.mem_filter.mp c₂.property).1
        have h2M := (Finset.mem_filter.mp c₂.property).2
        have hk1 := h1M c₂.val h2V (Relation.EqvGen.symm _ _ hrel)
        have hk2 := h2M c₁.val h1V hrel
        exact Subtype.ext (pairKey_inj (by omega))
      have hcard := Fintype.card_le_of_injective f' hinj
      simpa only [Fintype.card_coe, groups, groupReps] using hcard
    have hB_le : (∑ x ∈ V, ((outN x).card - 1)) ≤ branching.card + crossing.card := by
      let Vge2 := V.filter (fun x => 2 ≤ (outN x).card)
      have hsum_le : (∑ x ∈ V, ((outN x).card - 1)) ≤ Vge2.card := by
        rw [Finset.card_filter]
        apply Finset.sum_le_sum
        intro x hxV
        have hle2 : (outN x).card ≤ 2 := (outN_bound C hF hRB sample tap x hxV).1
        split_ifs <;> omega
      let fBr : Nat → Nat × Bool := fun j =>
        (n + 2 + j, decide ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .and))
      let fCr : Nat → Nat × Bool := fun j =>
        (n + 2 + j, decide ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .or))
      have hVge2_sub : Vge2 ⊆ branching.image fBr ∪ crossing.image fCr := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxV, hge2⟩
        rcases (outN_bound C hF hRB sample tap x hxV).2 hge2 with ⟨j, _, hx1, hcase⟩
        rw [Finset.mem_union]
        rcases hcase with ⟨hjbr, hx2⟩ | ⟨hjcr, hx2⟩
        · left
          refine Finset.mem_image.mpr ⟨j, hjbr, ?_⟩
          exact Prod.ext hx1.symm hx2.symm
        · right
          refine Finset.mem_image.mpr ⟨j, hjcr, ?_⟩
          exact Prod.ext hx1.symm hx2.symm
      calc (∑ x ∈ V, ((outN x).card - 1))
          ≤ Vge2.card := hsum_le
        _ ≤ (branching.image fBr ∪ crossing.image fCr).card := Finset.card_le_card hVge2_sub
        _ ≤ (branching.image fBr).card + (crossing.image fCr).card := Finset.card_union_le _ _
        _ ≤ branching.card + crossing.card := add_le_add Finset.card_image_le Finset.card_image_le
    omega

lemma filter_card_eq {α : Type*} (s₁ s₂ : Finset α)
    (p₁ p₂ : α → Prop) (d₁ : DecidablePred p₁) (d₂ : DecidablePred p₂)
    (hs : ∀ x, x ∈ s₁ ↔ x ∈ s₂) (hp : ∀ x, p₁ x ↔ p₂ x) :
    (@Finset.filter α p₁ d₁ s₁).card = (@Finset.filter α p₂ d₂ s₂).card := by
  congr 1
  ext x
  rw [@Finset.mem_filter α p₁ d₁ s₁ x, @Finset.mem_filter α p₂ d₂ s₂ x, hs x, hp x]

lemma filter_mem_iff_any {α : Type*} (s : Finset α) (p : α → Prop) (d : DecidablePred p) (x : α) :
    x ∈ @Finset.filter α p d s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p d s x

lemma eqvGen_iff_of_iff {α : Type*} {r₁ r₂ : α → α → Prop} (h : ∀ a b, r₁ a b ↔ r₂ a b)
    (a b : α) : Relation.EqvGen r₁ a b ↔ Relation.EqvGen r₂ a b := by
  have heq : r₁ = r₂ := by funext x y; exact propext (h x y)
  rw [heq]

end PEqualNP.Outside.L_lib_1580

theorem PEqualNP.Outside.L_lib_1580 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
  ∀ (sample : Fin k → Fin n → Bool) (tap : Fin k → Fin (n+2+C.size)),
    let wire := fun (x : Fin n → Bool) (v : Nat) => (C.wires (List.ofFn x ++ [false,true])).getD v false
    let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
    let rows := fun (j : Nat) (p q : Bool) => ∃ t : Fin k,
      wire (sample t) ((gate j).inputs.getD 0 0) = p ∧ wire (sample t) ((gate j).inputs.getD 1 0) = q
    let binary := (Finset.range C.size).filter (fun j => (gate j).op ≠ .not ∧
      (gate j).inputs.length = 2 ∧ (gate j).inputs.getD 0 0 ≠ (gate j).inputs.getD 1 0)
    let branching := binary.filter (fun j => ((gate j).op = .and ∧ rows j true true) ∨
      ((gate j).op = .or ∧ rows j false false))
    let crossing := binary.filter (fun j => rows j true false ∧ rows j false true)
    ∃ S : Fin k → Finset (Fin n),
      (∀ t (y : Fin n → Bool), (∀ i ∈ S t, y i = sample t i) →
        wire y (tap t).val = wire (sample t) (tap t).val) ∧
      let labels := fun t : Fin k => (S t).image (fun i => (i, sample t i))
      let linked := fun a b : Fin k =>
        (tap a = tap b ∧ wire (sample a) (tap a).val = wire (sample b) (tap b).val) ∨
        (∃ z, z ∈ labels a ∧ z ∈ labels b)
      let groups := (Finset.univ.filter (fun t : Fin k => ∀ s : Fin k,
        Relation.EqvGen linked s t → t.val ≤ s.val)).card
      (Finset.univ.biUnion labels).card ≤ branching.card + crossing.card + groups) := by
  dsimp only
  intro n k C hF hRB sample tap
  rcases PEqualNP.Outside.L_lib_1580.main_thm n k C hF hRB sample tap with ⟨S, hcert, hcard⟩
  dsimp only at hcard
  refine ⟨S, hcert, ?_⟩
  have hle : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Nat),
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → a₂ ≤ b₂ + c₂ + d₂ → a₁ ≤ b₁ + c₁ + d₁ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ h1 h2 h3 h4 h
    omega
  refine hle _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ hcard
  · congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  · refine PEqualNP.Outside.L_lib_1580.filter_card_eq _ _ _ _ _ _ (fun j => ?_) (fun j => Iff.rfl)
    rw [PEqualNP.Outside.L_lib_1580.filter_mem_iff_any, PEqualNP.Outside.L_lib_1580.filter_mem_iff_any]
  · refine PEqualNP.Outside.L_lib_1580.filter_card_eq _ _ _ _ _ _ (fun j => ?_) (fun j => Iff.rfl)
    rw [PEqualNP.Outside.L_lib_1580.filter_mem_iff_any, PEqualNP.Outside.L_lib_1580.filter_mem_iff_any]
  · refine PEqualNP.Outside.L_lib_1580.filter_card_eq _ _ _ _ _ _ (fun _ => Iff.rfl) (fun t => ?_)
    exact forall_congr' (fun s => imp_congr_left
      (PEqualNP.Outside.L_lib_1580.eqvGen_iff_of_iff (fun a b => by
        simp only [Finset.mem_image, PEqualNP.Outside.L_lib_1580.wireFn]) s t))
