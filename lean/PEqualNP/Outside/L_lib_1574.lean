import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1574_aux

namespace Lib1574

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

abbrev wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_wireStep_length (gs : List Gate) (w : List Bool) :
    (gs.foldl wireStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, wireStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma foldl_wireStep_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ)
    (hk : k < w.length) :
    (gs.foldl wireStep w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hlen : k < (wireStep w g).length := by
      simp only [wireStep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (wireStep w g) hlen]
    simp only [wireStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma wires_getD_input (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  foldl_wireStep_getD_lt C.gates x k hk

lemma wires_getD_gate (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun u => (C.wires x).getD u false) := by
  unfold Circuit.wires
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [List.cons_getElem_drop_succ (h := hj), List.take_append_drop]
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate]
  conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  set wj := (C.gates.take j).foldl wireStep x
  have hwj_len : wj.length = x.length + j := by
    rw [foldl_wireStep_length, List.length_take_of_le (le_of_lt hj)]
  have hstep_len : x.length + j < (wireStep wj C.gates[j]).length := by
    simp only [wireStep, List.length_append, List.length_cons, List.length_nil, hwj_len]
    omega
  rw [foldl_wireStep_getD_lt _ _ _ hstep_len]
  have hlast : (wireStep wj C.gates[j]).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun u => wj.getD u false) := by
    simp only [wireStep, List.getD_eq_getElem?_getD, ← hwj_len, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hu_lt : u < x.length + j := by
    have := hRB j hj u
    rw [hgate] at this
    exact this hu
  have hu_wj : u < wj.length := by omega
  conv_rhs => unfold Circuit.wires; rw [hsplit, List.foldl_append]
  rw [foldl_wireStep_getD_lt _ _ _ hu_wj]

def reachSweep (ch : ℕ → Finset ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, S => S
  | k + 1, S => reachSweep ch k (if k ∈ S then S ∪ ch k else S)

lemma subset_reachSweep (ch : ℕ → Finset ℕ) (n : ℕ) (S : Finset ℕ) :
    S ⊆ reachSweep ch n S := by
  induction n generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ k ih =>
    simp only [reachSweep]
    split_ifs
    · exact Finset.Subset.trans Finset.subset_union_left (ih _)
    · exact ih _

lemma reachSweep_ge_mem (ch : ℕ → Finset ℕ) (hdec : ∀ w u, u ∈ ch w → u < w)
    (n : ℕ) (S : Finset ℕ) (x : ℕ) (hx : x ∈ reachSweep ch n S) (hge : n ≤ x) :
    x ∈ S := by
  induction n generalizing S with
  | zero => exact hx
  | succ k ih =>
    simp only [reachSweep] at hx
    have hxk : k ≤ x := by omega
    have hmem := ih _ hx hxk
    split_ifs at hmem with hk
    · rcases Finset.mem_union.mp hmem with hS | hch
      · exact hS
      · exfalso
        have := hdec k x hch
        omega
    · exact hmem

lemma reachSweep_closed (ch : ℕ → Finset ℕ) (hdec : ∀ w u, u ∈ ch w → u < w)
    (n : ℕ) (S : Finset ℕ) :
    ∀ w ∈ reachSweep ch n S, w < n → ch w ⊆ reachSweep ch n S := by
  induction n generalizing S with
  | zero =>
    intro w _ hw
    omega
  | succ k ih =>
    intro w hw hwn
    simp only [reachSweep] at hw ⊢
    by_cases hwk : w < k
    · exact ih _ w hw hwk
    · have hweq : w = k := by omega
      rw [hweq] at hw ⊢
      have hmem' := reachSweep_ge_mem ch hdec k _ k hw le_rfl
      split_ifs at hmem' ⊢ with hkS
      · exact Finset.Subset.trans Finset.subset_union_right (subset_reachSweep ch k _)
      · exfalso
        exact hkS hmem'

lemma reachSweep_parent (ch : ℕ → Finset ℕ) (n : ℕ) (S : Finset ℕ) :
    ∀ x ∈ reachSweep ch n S, x ∈ S ∨ ∃ w ∈ reachSweep ch n S, x ∈ ch w := by
  induction n generalizing S with
  | zero =>
    intro x hx
    exact Or.inl hx
  | succ k ih =>
    intro x hx
    simp only [reachSweep] at hx ⊢
    rcases ih _ x hx with hS' | ⟨w, hw, hxw⟩
    · split_ifs at hS' with hk
      · rcases Finset.mem_union.mp hS' with hS | hch
        · exact Or.inl hS
        · refine Or.inr ⟨k, ?_, hch⟩
          have hkS' : k ∈ (if k ∈ S then S ∪ ch k else S) := by
            rw [if_pos hk]
            exact Finset.mem_union_left _ hk
          exact subset_reachSweep ch k _ hkS'
      · exact Or.inl hS'
    · exact Or.inr ⟨w, hw, hxw⟩

lemma reachSweep_prop (ch : ℕ → Finset ℕ) (P : ℕ → Prop)
    (hstep : ∀ w, P w → ∀ u ∈ ch w, P u) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, P x) :
    ∀ x ∈ reachSweep ch n S, P x := by
  induction n generalizing S with
  | zero => exact hS
  | succ k ih =>
    simp only [reachSweep]
    apply ih
    intro x hx
    split_ifs at hx with hk
    · rcases Finset.mem_union.mp hx with h1 | h2
      · exact hS x h1
      · exact hstep k (hS k hk) x h2
    · exact hS x hx

lemma reach_leaves_le_branch (ch : ℕ → Finset ℕ)
    (hdec : ∀ w u, u ∈ ch w → u < w)
    (hdeg : ∀ w, (ch w).card ≤ 2) (r : ℕ) :
    let V := reachSweep ch (r + 1) {r}
    (V.filter (fun w => ch w = ∅)).card ≤
      (V.filter (fun w => (ch w).card = 2)).card + 1 := by
  intro V
  have hrV : r ∈ V := subset_reachSweep ch (r + 1) {r} (Finset.mem_singleton_self r)
  have hsub : V.erase r ⊆ V.biUnion ch := by
    intro x hx
    have hxV : x ∈ V := Finset.mem_of_mem_erase hx
    have hxne : x ≠ r := Finset.ne_of_mem_erase hx
    rcases reachSweep_parent ch (r + 1) {r} x hxV with hsing | ⟨w, hw, hxw⟩
    · exact absurd (Finset.mem_singleton.mp hsing) hxne
    · exact Finset.mem_biUnion.mpr ⟨w, hw, hxw⟩
  have hcard1 : V.card - 1 ≤ ∑ w ∈ V, (ch w).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hrV] at h1
    exact le_trans h1 Finset.card_biUnion_le
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨r, hrV⟩
  have hpt : ∀ w ∈ V,
      (ch w).card + (if ch w = ∅ then 1 else 0) ≤
        1 + (if (ch w).card = 2 then 1 else 0) := by
    intro w _
    have hle := hdeg w
    by_cases h0 : ch w = ∅
    · simp [h0]
    · have hpos : 1 ≤ (ch w).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      by_cases h2 : (ch w).card = 2
      · simp [h0, h2]
      · simp [h0, h2]
        omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  simp only [Nat.cast_id] at hsum
  omega

lemma filter_three_disj_le {α : Type*} (l : List α) (p1 p2 p3 : α → Bool)
    (h12 : ∀ a, ¬(p1 a = true ∧ p2 a = true))
    (h13 : ∀ a, ¬(p1 a = true ∧ p3 a = true))
    (h23 : ∀ a, ¬(p2 a = true ∧ p3 a = true)) :
    (l.filter p1).length + (l.filter p2).length + (l.filter p3).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp1 : p1 a <;> cases hp2 : p2 a <;> cases hp3 : p3 a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd ⟨hp2, hp3⟩ (h23 a)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd ⟨hp1, hp3⟩ (h13 a)
    · exact absurd ⟨hp1, hp2⟩ (h12 a)
    · exact absurd ⟨hp1, hp2⟩ (h12 a)

lemma filter_length_eq_finset_card (gs : List Gate) (p : Gate → Bool) :
    (gs.filter p).length =
      ((Finset.range gs.length).filter (fun j => p (gs.getD j ⟨GateOp.or, []⟩) = true)).card := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    rw [List.filter_append, List.length_append, ih, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hnotmem : l.length ∉ (Finset.range l.length).filter
        (fun j => p ((l ++ [g]).getD j ⟨GateOp.or, []⟩) = true) := by
      simp
    have hcongr : (Finset.range l.length).filter (fun j => p (l.getD j ⟨GateOp.or, []⟩) = true) =
        (Finset.range l.length).filter
          (fun j => p ((l ++ [g]).getD j ⟨GateOp.or, []⟩) = true) := by
      apply Finset.filter_congr
      intro j hj
      have hjlt : j < l.length := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
    rw [hcongr]
    have hlast : (l ++ [g]).getD l.length ⟨GateOp.or, []⟩ = g := by
      simp [List.getD_eq_getElem?_getD]
    rw [hlast]
    cases hp : p g
    · simp [List.filter_cons, hp]
    · simp [List.filter_cons, hp, Finset.card_insert_of_notMem hnotmem]

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def inputs {n : Nat} (x : Fin n → Bool) : List Bool := List.ofFn x ++ [false,true]

abbrev value {n : Nat} (C : Circuit) (x : Fin n → Bool) (w : Nat) :=
  (C.wires (inputs x)).getD w false

def SafeNot (n : Nat) (C : Circuit) : Prop :=
  ∀ j < C.size, (gateAt C j).op = .not →
    (∃ b : Bool, ∀ x : Fin n → Bool, value C x (n+2+j) = b) ∨
    (value C (fun _ : Fin n => true) (n+2+j) = false ∧
     value C (fun _ : Fin n => false) (n+2+j) = true)

theorem inputs_length {n : Nat} (x : Fin n → Bool) : (inputs x).length = n+2 := by
  simp [inputs]

theorem inputs_getD {n : Nat} (x : Fin n → Bool) (i : Nat) (hi : i < n) :
    (inputs x).getD i false = x ⟨i,hi⟩ := by
  have hi1 : i < (List.ofFn x).length := by simp [hi]
  simp only [inputs, List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
    List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

theorem inputs_false {n : Nat} (x : Fin n → Bool) :
    (inputs x).getD n false = false := by
  simp [inputs, List.getD_eq_getElem?_getD]

theorem inputs_true {n : Nat} (x : Fin n → Bool) :
    (inputs x).getD (n+1) false = true := by
  simp [inputs, List.getD_eq_getElem?_getD]

theorem safe_true {n : Nat} (C : Circuit) (hs : SafeNot n C) {j : Nat}
    (hj : j < C.size) (hop : (gateAt C j).op = .not)
    (h : value C (fun _ : Fin n => true) (n+2+j) = true) (x : Fin n → Bool) :
    value C x (n+2+j) = true := by
  rcases hs j hj hop with ⟨b,hb⟩ | hb
  · rw [hb] at h
    simpa only [h] using hb x
  · exact (Bool.false_ne_true (hb.1.symm.trans h)).elim

theorem safe_false {n : Nat} (C : Circuit) (hs : SafeNot n C) {j : Nat}
    (hj : j < C.size) (hop : (gateAt C j).op = .not)
    (h : value C (fun _ : Fin n => false) (n+2+j) = false) (x : Fin n → Bool) :
    value C x (n+2+j) = false := by
  rcases hs j hj hop with ⟨b,hb⟩ | hb
  · rw [hb] at h
    simpa only [h] using hb x
  · exact (Bool.false_ne_true (hb.2.symm.trans h).symm).elim

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem lower_and {n : Nat} (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (n+2) C) (hSafe : SafeNot n C)
    (p : Fin (n+2+C.size))
    (hp : ∀ x : Fin n → Bool, value C x p.val = decide (∀ i, x i = true)) :
    n-1 ≤ (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length := by
  let all1x : Fin n → Bool := fun _ => true
  let v1 : ℕ → Bool := fun w => (C.wires (inputs all1x)).getD w false
  let ch1 : ℕ → Finset ℕ := fun w =>
    if n + 2 ≤ w ∧ w < n + 2 + C.gates.length then
      let g := gateAt C (w - (n + 2))
      match g.op with
      | .and =>
        match g.inputs with
        | [u1, u2] => {u1, u2}
        | [u] => {u}
        | _ => ∅
      | .or =>
        match g.inputs.find? (fun u => v1 u) with
        | some u => {u}
        | none => ∅
      | _ => ∅
    else ∅
  have hdec : ∀ w u, u ∈ ch1 w → u < w := by
    intro w u hu
    simp only [ch1] at hu
    split_ifs at hu with h1
    · set j := w - (n + 2)
      have hj : j < C.gates.length := by omega
      cases hop : (gateAt C j).op with
      | and =>
        simp only [hop] at hu
        cases hins : (gateAt C j).inputs with
        | nil => simp [hins] at hu
        | cons a l1 =>
          cases l1 with
          | nil =>
            simp only [hins, Finset.mem_singleton] at hu
            subst hu
            have := hRB j hj u (by rw [hins]; simp)
            omega
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · have := hRB j hj u (by rw [hins]; simp); omega
              · have := hRB j hj u (by rw [hins]; simp); omega
            | cons c l3 => simp [hins] at hu
      | or =>
        simp only [hop] at hu
        cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
        | none => simp [hfind] at hu
        | some a =>
          simp only [hfind, Finset.mem_singleton] at hu
          subst hu
          have hmem := List.mem_of_find?_eq_some hfind
          have := hRB j hj u hmem
          omega
      | not => simp [hop] at hu
      | mod k => simp [hop] at hu
      | maj => simp [hop] at hu
    · exact absurd hu (Finset.notMem_empty u)
  have hdeg : ∀ w, (ch1 w).card ≤ 2 := by
    intro w
    simp only [ch1]
    split_ifs
    · cases (gateAt C (w - (n + 2))).op <;> simp
      · cases (gateAt C (w - (n + 2))).inputs with
        | nil => simp
        | cons a l1 =>
          cases l1 with
          | nil => simp
          | cons b l2 =>
            cases l2 with
            | nil => exact Finset.card_le_two
            | cons c l3 => simp
      · cases (gateAt C (w - (n + 2))).inputs.find? (fun u => v1 u) <;> simp
    · simp
  set V := reachSweep ch1 (p.val + 1) {p.val}
  have hV_true : ∀ w ∈ V, w < n + 2 + C.gates.length ∧ v1 w = true := by
    apply reachSweep_prop ch1 (fun w => w < n + 2 + C.gates.length ∧ v1 w = true)
    · intro w ⟨hwbd, hw1⟩ u hu
      refine ⟨lt_trans (hdec w u hu) hwbd, ?_⟩
      simp only [ch1] at hu
      split_ifs at hu with h1
      · set j := w - (n + 2)
        have hj : j < C.gates.length := by omega
        have hw : n + 2 + j = w := by omega
        have hRB1 : ReadsBack (inputs all1x).length C := by rw [inputs_length]; exact hRB
        have hval : v1 w = (gateAt C j).op.eval ((gateAt C j).inputs.map v1) := by
          simp only [v1]
          rw [← hw, ← inputs_length all1x, wires_getD_gate C (inputs all1x) hRB1 j hj]
        rw [hval] at hw1
        cases hop : (gateAt C j).op with
        | and =>
          simp only [hop] at hu hw1
          cases hins : (gateAt C j).inputs with
          | nil => simp [hins] at hu
          | cons a l1 =>
            cases l1 with
            | nil =>
              simp only [hins, Finset.mem_singleton] at hu
              subst hu
              simp [hins, GateOp.eval] at hw1
              exact hw1
            | cons b l2 =>
              cases l2 with
              | nil =>
                simp only [hins, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
                  List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hw1
                simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact hw1.1
                · exact hw1.2
              | cons c l3 => simp [hins] at hu
        | or =>
          simp only [hop] at hu
          cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
          | none => simp [hfind] at hu
          | some a =>
            simp only [hfind, Finset.mem_singleton] at hu
            subst hu
            exact List.find?_some hfind
        | not => simp [hop] at hu
        | mod k => simp [hop] at hu
        | maj => simp [hop] at hu
      · exact absurd hu (Finset.notMem_empty u)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine ⟨p.isLt, ?_⟩
      change value C all1x p.val = true
      rw [hp all1x]
      simp [all1x]
  have hraw : ∀ r0 < n, r0 ∈ V := by
    intro r0 hr0
    by_contra hr0_not
    let x' : Fin n → Bool := fun i => decide (i.val ≠ r0)
    have hstay : ∀ w ∈ V, (C.wires (inputs x')).getD w false = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwV
        have ⟨hwbd, hw1⟩ := hV_true w hwV
        have hwp : w < p.val + 1 := by
          by_contra hge
          have hmem := reachSweep_ge_mem ch1 hdec (p.val + 1) {p.val} w hwV (by omega)
          rw [Finset.mem_singleton.mp hmem] at hge
          omega
        have hch_sub : ch1 w ⊆ V := reachSweep_closed ch1 hdec (p.val + 1) {p.val} w hwV hwp
        by_cases hwN : w < n + 2
        · rw [wires_getD_input C (inputs x') w (by rw [inputs_length]; exact hwN)]
          by_cases h1 : w < n
          · rw [inputs_getD x' w h1]
            have hne : w ≠ r0 := fun heq => hr0_not (heq ▸ hwV)
            simp [x', hne]
          · by_cases h3 : w = n
            · exfalso
              simp only [v1, h3] at hw1
              rw [wires_getD_input C (inputs all1x) n (by rw [inputs_length]; omega),
                inputs_false] at hw1
              exact Bool.false_ne_true hw1
            · have h4 : w = n + 1 := by omega
              subst h4
              exact inputs_true x'
        · set j := w - (n + 2)
          have hj : j < C.gates.length := by omega
          have hw_eq : n + 2 + j = w := by omega
          have hRB' : ReadsBack (inputs x').length C := by rw [inputs_length]; exact hRB
          have hRB1 : ReadsBack (inputs all1x).length C := by rw [inputs_length]; exact hRB
          rw [← hw_eq, ← inputs_length x', wires_getD_gate C (inputs x') hRB' j hj]
          have hgmem : gateAt C j ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
              Option.getD_some]
            exact List.getElem_mem hj
          have ⟨hop, hlen2⟩ := hF2 (gateAt C j) hgmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnot
          · rw [hand]
            cases hins : (gateAt C j).inputs with
            | nil => simp [GateOp.eval]
            | cons a l1 =>
              cases l1 with
              | nil =>
                have haV : a ∈ V := by
                  apply hch_sub
                  simp [ch1, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                    j, hand, hins]
                have ha_lt : a < w := by
                  have := hRB j hj a (by rw [hins]; simp); omega
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, ih a ha_lt haV]
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have haV : a ∈ V := by
                    apply hch_sub
                    simp [ch1, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                      j, hand, hins]
                  have hbV : b ∈ V := by
                    apply hch_sub
                    simp [ch1, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                      j, hand, hins]
                  have ha_lt : a < w := by
                    have := hRB j hj a (by rw [hins]; simp); omega
                  have hb_lt : b < w := by
                    have := hRB j hj b (by rw [hins]; simp); omega
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                    id_eq, Bool.and_true, ih a ha_lt haV, ih b hb_lt hbV]
                | cons c l3 =>
                  rw [hins] at hlen2
                  simp at hlen2
          · rw [hor]
            have hval1 : (gateAt C j).inputs.any v1 = true := by
              have h1 := hw1
              simp only [v1] at h1
              rw [← hw_eq, ← inputs_length all1x,
                wires_getD_gate C (inputs all1x) hRB1 j hj, hor] at h1
              simpa [GateOp.eval, List.any_map, Function.comp_def, v1] using h1
            rcases List.any_eq_true.mp hval1 with ⟨u0, hu0_mem, hu0_v1⟩
            have hne_none : (gateAt C j).inputs.find? (fun u => v1 u) ≠ none := by
              rw [ne_eq, List.find?_eq_none]
              push_neg
              exact ⟨u0, hu0_mem, hu0_v1⟩
            cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
            | none => exact absurd hfind hne_none
            | some a =>
              have ha_mem : a ∈ (gateAt C j).inputs := List.mem_of_find?_eq_some hfind
              have haV : a ∈ V := by
                apply hch_sub
                simp [ch1, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                  j, hor, hfind]
              have ha_lt : a < w := by
                have := hRB j hj a ha_mem; omega
              have ha' := ih a ha_lt haV
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨true, ⟨a, ha_mem, ha'⟩, rfl⟩
          · rw [← wires_getD_gate C (inputs x') hRB' j hj, inputs_length x']
            have hw1' : value C (fun _ : Fin n => true) (n + 2 + j) = true := by
              simpa [v1, all1x, hw_eq] using hw1
            exact safe_true C hSafe hj hnot hw1' x'
    have hpV : p.val ∈ V := subset_reachSweep ch1 (p.val + 1) {p.val} (Finset.mem_singleton_self _)
    have hp_true := hstay p.val hpV
    change value C x' p.val = true at hp_true
    rw [hp x'] at hp_true
    have hall : ∀ i : Fin n, x' i = true := of_decide_eq_true hp_true
    have := hall ⟨r0,hr0⟩
    simp [x'] at this
  have hleaves_sub : Finset.range (n) ⊆ V.filter (fun w => ch1 w = ∅) := by
    intro r0 hr0
    have hr0_lt : r0 < n := Finset.mem_range.mp hr0
    refine Finset.mem_filter.mpr ⟨hraw r0 hr0_lt, ?_⟩
    simp [ch1, show ¬(n + 2 ≤ r0 ∧ r0 < n + 2 + C.gates.length) by omega]
  have hbranch_le :
      (V.filter (fun w => (ch1 w).card = 2)).card ≤
        (C.gates.filter (fun g => match g.op with
          | .and => g.inputs.length == 2
          | _ => false)).length := by
    rw [filter_length_eq_finset_card]
    refine Finset.card_le_card_of_injOn (fun w => w - (n + 2)) ?_ ?_
    · intro w hw
      have hcard2 : (ch1 w).card = 2 := (Finset.mem_filter.mp hw).2
      by_cases h1 : n + 2 ≤ w ∧ w < n + 2 + C.gates.length
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        simp only [ch1, h1, ↓reduceIte] at hcard2
        change (match (gateAt C (w - (n + 2))).op with
          | .and => (gateAt C (w - (n + 2))).inputs.length == 2
          | _ => false) = true
        cases hop : (gateAt C (w - (n + 2))).op with
        | and =>
          simp only [hop] at hcard2 ⊢
          cases hins : (gateAt C (w - (n + 2))).inputs with
          | nil => simp [hins] at hcard2
          | cons a l1 =>
            cases l1 with
            | nil => simp [hins] at hcard2
            | cons b l2 =>
              cases l2 with
              | nil => simp [hins]
              | cons c l3 => simp [hins] at hcard2
        | or =>
          simp only [hop] at hcard2
          cases hfind : (gateAt C (w - (n + 2))).inputs.find? (fun u => v1 u) with
          | none => simp [hfind] at hcard2
          | some a => simp [hfind] at hcard2
        | not => simp [hop] at hcard2
        | mod k => simp [hop] at hcard2
        | maj => simp [hop] at hcard2
      · simp [ch1, h1] at hcard2
    · intro w1 hw1 w2 hw2 heq
      dsimp only at heq
      have hc1 : (ch1 w1).card = 2 := (Finset.mem_filter.mp hw1).2
      have hc2 : (ch1 w2).card = 2 := (Finset.mem_filter.mp hw2).2
      have h1 : n + 2 ≤ w1 := by
        by_contra hlt
        simp [ch1, show ¬(n + 2 ≤ w1 ∧ w1 < n + 2 + C.gates.length) by omega] at hc1
      have h2 : n + 2 ≤ w2 := by
        by_contra hlt
        simp [ch1, show ¬(n + 2 ≤ w2 ∧ w2 < n + 2 + C.gates.length) by omega] at hc2
      omega
  have h1 := Finset.card_le_card hleaves_sub
  rw [Finset.card_range] at h1
  have h2 : (V.filter (fun w => ch1 w = ∅)).card ≤
      (V.filter (fun w => (ch1 w).card = 2)).card + 1 :=
    reach_leaves_le_branch ch1 hdec hdeg p.val
  omega

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem lower_or {n m : Nat} (owner : Fin n → Fin m)
    (hSurj : Function.Surjective owner) (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (n+2) C) (hSafe : SafeNot n C)
    (q : Fin (n+2+C.size))
    (hq : ∀ x : Fin n → Bool, value C x q.val =
      decide (∃ i : Fin m, ∀ j, owner j = i → x j = true)) :
    m-1 ≤ (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length := by
  classical
  let all0x : Fin n → Bool := fun _ => false
  let v0 : ℕ → Bool := fun w => (C.wires (inputs all0x)).getD w false
  let ch0 : ℕ → Finset ℕ := fun w =>
    if n + 2 ≤ w ∧ w < n + 2 + C.gates.length then
      let g := gateAt C (w - (n + 2))
      match g.op with
      | .or =>
        match g.inputs with
        | [u1, u2] => {u1, u2}
        | [u] => {u}
        | _ => ∅
      | .and =>
        match g.inputs.find? (fun u => !(v0 u)) with
        | some u => {u}
        | none => ∅
      | _ => ∅
    else ∅
  have hdec : ∀ w u, u ∈ ch0 w → u < w := by
    intro w u hu
    simp only [ch0] at hu
    split_ifs at hu with h1
    · set j := w - (n + 2)
      have hj : j < C.gates.length := by omega
      cases hop : (gateAt C j).op with
      | or =>
        simp only [hop] at hu
        cases hins : (gateAt C j).inputs with
        | nil => simp [hins] at hu
        | cons a l1 =>
          cases l1 with
          | nil =>
            simp only [hins, Finset.mem_singleton] at hu
            subst hu
            have := hRB j hj u (by rw [hins]; simp); omega
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · have := hRB j hj u (by rw [hins]; simp); omega
              · have := hRB j hj u (by rw [hins]; simp); omega
            | cons c l3 => simp [hins] at hu
      | and =>
        simp only [hop] at hu
        cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
        | none => simp [hfind] at hu
        | some a =>
          simp only [hfind, Finset.mem_singleton] at hu
          subst hu
          have hmem := List.mem_of_find?_eq_some hfind
          have := hRB j hj u hmem; omega
      | not => simp [hop] at hu
      | mod k => simp [hop] at hu
      | maj => simp [hop] at hu
    · exact absurd hu (Finset.notMem_empty u)
  have hdeg : ∀ w, (ch0 w).card ≤ 2 := by
    intro w
    simp only [ch0]
    split_ifs
    · cases (gateAt C (w - (n + 2))).op <;> simp
      · cases (gateAt C (w - (n + 2))).inputs.find? (fun u => !(v0 u)) <;> simp
      · cases (gateAt C (w - (n + 2))).inputs with
        | nil => simp
        | cons a l1 =>
          cases l1 with
          | nil => simp
          | cons b l2 =>
            cases l2 with
            | nil => exact Finset.card_le_two
            | cons c l3 => simp
    · simp
  set V := reachSweep ch0 (q.val + 1) {q.val}
  have hV_false : ∀ w ∈ V, w < n + 2 + C.gates.length ∧ v0 w = false := by
    apply reachSweep_prop ch0 (fun w => w < n + 2 + C.gates.length ∧ v0 w = false)
    · intro w ⟨hwbd, hw0⟩ u hu
      refine ⟨lt_trans (hdec w u hu) hwbd, ?_⟩
      simp only [ch0] at hu
      split_ifs at hu with h1
      · set j := w - (n + 2)
        have hj : j < C.gates.length := by omega
        have hw : n + 2 + j = w := by omega
        have hRB0 : ReadsBack (inputs all0x).length C := by rw [inputs_length]; exact hRB
        have hval : v0 w = (gateAt C j).op.eval ((gateAt C j).inputs.map v0) := by
          simp only [v0]
          rw [← hw, ← inputs_length all0x, wires_getD_gate C (inputs all0x) hRB0 j hj]
        rw [hval] at hw0
        cases hop : (gateAt C j).op with
        | or =>
          simp only [hop] at hu hw0
          cases hins : (gateAt C j).inputs with
          | nil => simp [hins] at hu
          | cons a l1 =>
            cases l1 with
            | nil =>
              simp only [hins, Finset.mem_singleton] at hu
              subst hu
              simp [hins, GateOp.eval] at hw0
              exact hw0
            | cons b l2 =>
              cases l2 with
              | nil =>
                simp only [hins, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                  List.any_nil, id_eq, Bool.or_false, Bool.or_eq_false_iff] at hw0
                simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact hw0.1
                · exact hw0.2
              | cons c l3 => simp [hins] at hu
        | and =>
          simp only [hop] at hu
          cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
          | none => simp [hfind] at hu
          | some a =>
            simp only [hfind, Finset.mem_singleton] at hu
            subst hu
            have := List.find?_some hfind
            simpa using this
        | not => simp [hop] at hu
        | mod k => simp [hop] at hu
        | maj => simp [hop] at hu
      · exact absurd hu (Finset.notMem_empty u)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine ⟨q.isLt, ?_⟩
      change value C all0x q.val = false
      rw [hq all0x]
      apply decide_eq_false
      rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := hSurj i
      have := hi j hj
      simp [all0x] at this
  have hpair : ∀ i : Fin m, ∃ r : Fin n, r.val ∈ V ∧ owner r = i := by
    intro i
    by_contra hnone
    have hmiss : ∀ r : Fin n, owner r = i → r.val ∉ V := by
      intro r hr hmem
      exact hnone ⟨r,hmem,hr⟩
    let x' : Fin n → Bool := fun j => decide (owner j = i)
    have hstay : ∀ w ∈ V, (C.wires (inputs x')).getD w false = false := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwV
        have ⟨hwbd, hw0⟩ := hV_false w hwV
        have hwq : w < q.val + 1 := by
          by_contra hge
          have hmem := reachSweep_ge_mem ch0 hdec (q.val + 1) {q.val} w hwV (by omega)
          rw [Finset.mem_singleton.mp hmem] at hge
          omega
        have hch_sub : ch0 w ⊆ V := reachSweep_closed ch0 hdec (q.val + 1) {q.val} w hwV hwq
        by_cases hwN : w < n + 2
        · rw [wires_getD_input C (inputs x') w (by rw [inputs_length]; exact hwN)]
          by_cases h1 : w < n
          · rw [inputs_getD x' w h1]
            have hne : owner ⟨w,h1⟩ ≠ i := fun heq => hmiss ⟨w,h1⟩ heq hwV
            simp [x', hne]
          · by_cases h3 : w = n
            · subst h3
              exact inputs_false x'
            · exfalso
              have h4 : w = n + 1 := by omega
              subst h4
              simp only [v0] at hw0
              rw [wires_getD_input C (inputs all0x) (n + 1)
                (by rw [inputs_length]; omega), inputs_true] at hw0
              simp at hw0
        · set j := w - (n + 2)
          have hj : j < C.gates.length := by omega
          have hw_eq : n + 2 + j = w := by omega
          have hRB' : ReadsBack (inputs x').length C := by rw [inputs_length]; exact hRB
          have hRB0 : ReadsBack (inputs all0x).length C := by rw [inputs_length]; exact hRB
          rw [← hw_eq, ← inputs_length x', wires_getD_gate C (inputs x') hRB' j hj]
          have hgmem : gateAt C j ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
              Option.getD_some]
            exact List.getElem_mem hj
          have ⟨hop, hlen2⟩ := hF2 (gateAt C j) hgmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnot
          · rw [hand]
            have hval0 : (gateAt C j).inputs.all v0 = false := by
              have h0 := hw0
              simp only [v0] at h0
              rw [← hw_eq, ← inputs_length all0x,
                wires_getD_gate C (inputs all0x) hRB0 j hj, hand] at h0
              simpa [GateOp.eval, List.all_map, Function.comp_def, v0] using h0
            have hex : ∃ u0 ∈ (gateAt C j).inputs, !(v0 u0) = true := by
              rw [Bool.eq_false_iff] at hval0
              have : ¬ ∀ u ∈ (gateAt C j).inputs, v0 u = true := by
                simpa [List.all_eq_true] using hval0
              push_neg at this
              rcases this with ⟨u0, hu0, hne⟩
              exact ⟨u0, hu0, by cases h : v0 u0 <;> simp_all⟩
            rcases hex with ⟨u0, hu0_mem, hu0_nv⟩
            have hne_none : (gateAt C j).inputs.find? (fun u => !(v0 u)) ≠ none := by
              rw [ne_eq, List.find?_eq_none]
              push_neg
              exact ⟨u0, hu0_mem, hu0_nv⟩
            cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
            | none => exact absurd hfind hne_none
            | some a =>
              have ha_mem : a ∈ (gateAt C j).inputs := List.mem_of_find?_eq_some hfind
              have haV : a ∈ V := by
                apply hch_sub
                simp [ch0, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                  j, hand, hfind]
              have ha_lt : a < w := by
                have := hRB j hj a ha_mem; omega
              have ha' := ih a ha_lt haV
              simp only [GateOp.eval, Bool.eq_false_iff, ne_eq, List.all_eq_true, List.mem_map,
                id_eq]
              intro hall
              have := hall false ⟨a, ha_mem, ha'⟩
              exact Bool.false_ne_true this
          · rw [hor]
            cases hins : (gateAt C j).inputs with
            | nil => simp [GateOp.eval]
            | cons a l1 =>
              cases l1 with
              | nil =>
                have haV : a ∈ V := by
                  apply hch_sub
                  simp [ch0, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                    j, hor, hins]
                have ha_lt : a < w := by
                  have := hRB j hj a (by rw [hins]; simp); omega
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, Bool.or_false, ih a ha_lt haV]
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have haV : a ∈ V := by
                    apply hch_sub
                    simp [ch0, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                      j, hor, hins]
                  have hbV : b ∈ V := by
                    apply hch_sub
                    simp [ch0, show n + 2 ≤ w ∧ w < n + 2 + C.gates.length by omega,
                      j, hor, hins]
                  have ha_lt : a < w := by
                    have := hRB j hj a (by rw [hins]; simp); omega
                  have hb_lt : b < w := by
                    have := hRB j hj b (by rw [hins]; simp); omega
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                    id_eq, Bool.or_false, ih a ha_lt haV, ih b hb_lt hbV]
                | cons c l3 =>
                  rw [hins] at hlen2
                  simp at hlen2
          · rw [← wires_getD_gate C (inputs x') hRB' j hj, inputs_length x']
            have hw0' : value C (fun _ : Fin n => false) (n + 2 + j) = false := by
              simpa [v0, all0x, hw_eq] using hw0
            exact safe_false C hSafe hj hnot hw0' x'
    have hqV : q.val ∈ V := subset_reachSweep ch0 (q.val + 1) {q.val} (Finset.mem_singleton_self _)
    have hq_false := hstay q.val hqV
    change value C x' q.val = false at hq_false
    rw [hq x'] at hq_false
    have hhex : ∃ i : Fin m, ∀ j, owner j = i → x' j = true :=
      ⟨i,fun j hj => by simp [x',hj]⟩
    rw [decide_eq_true hhex] at hq_false
    simp at hq_false
  choose pick hpick using hpair
  have hm_le_leaves : m ≤ (V.filter (fun w => ch0 w = ∅)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [← hcard_univ]
    refine Finset.card_le_card_of_injOn (fun i => (pick i).val) ?_ ?_
    · intro i _
      refine Finset.mem_filter.mpr ⟨(hpick i).1,?_⟩
      have hi := (pick i).isLt
      simp [ch0, show ¬(n + 2 ≤ (pick i).val ∧
        (pick i).val < n + 2 + C.gates.length) by omega]
    · intro i _ j _ heq
      have h : pick i = pick j := Fin.ext heq
      exact (hpick i).2.symm.trans ((congrArg owner h).trans (hpick j).2)
  have hbranch_le :
      (V.filter (fun w => (ch0 w).card = 2)).card ≤
        (C.gates.filter (fun g => match g.op with
          | .or => g.inputs.length == 2
          | _ => false)).length := by
    rw [filter_length_eq_finset_card]
    refine Finset.card_le_card_of_injOn (fun w => w - (n + 2)) ?_ ?_
    · intro w hw
      have hcard2 : (ch0 w).card = 2 := (Finset.mem_filter.mp hw).2
      by_cases h1 : n + 2 ≤ w ∧ w < n + 2 + C.gates.length
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        simp only [ch0, h1, ↓reduceIte] at hcard2
        change (match (gateAt C (w - (n + 2))).op with
          | .or => (gateAt C (w - (n + 2))).inputs.length == 2
          | _ => false) = true
        cases hop : (gateAt C (w - (n + 2))).op with
        | or =>
          simp only [hop] at hcard2 ⊢
          cases hins : (gateAt C (w - (n + 2))).inputs with
          | nil => simp [hins] at hcard2
          | cons a l1 =>
            cases l1 with
            | nil => simp [hins] at hcard2
            | cons b l2 =>
              cases l2 with
              | nil => simp [hins]
              | cons c l3 => simp [hins] at hcard2
        | and =>
          simp only [hop] at hcard2
          cases hfind : (gateAt C (w - (n + 2))).inputs.find? (fun u => !(v0 u)) with
          | none => simp [hfind] at hcard2
          | some a => simp [hfind] at hcard2
        | not => simp [hop] at hcard2
        | mod k => simp [hop] at hcard2
        | maj => simp [hop] at hcard2
      · simp [ch0, h1] at hcard2
    · intro w1 hw1 w2 hw2 heq
      dsimp only at heq
      have hc1 : (ch0 w1).card = 2 := (Finset.mem_filter.mp hw1).2
      have hc2 : (ch0 w2).card = 2 := (Finset.mem_filter.mp hw2).2
      have h1 : n + 2 ≤ w1 := by
        by_contra hlt
        simp [ch0, show ¬(n + 2 ≤ w1 ∧ w1 < n + 2 + C.gates.length) by omega] at hc1
      have h2 : n + 2 ≤ w2 := by
        by_contra hlt
        simp [ch0, show ¬(n + 2 ≤ w2 ∧ w2 < n + 2 + C.gates.length) by omega] at hc2
      omega
  have h2 : (V.filter (fun w => ch0 w = ∅)).card ≤
      (V.filter (fun w => (ch0 w).card = 2)).card + 1 :=
    reach_leaves_le_branch ch0 hdec hdeg q.val
  omega

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

noncomputable def operands (C : Circuit) (j : Nat) : List Nat := by
  classical
  exact if (gateAt C j).op = .not then (gateAt C j).inputs.take 1 else (gateAt C j).inputs

def edge (n : Nat) (C : Circuit) (a b : Nat) : Prop :=
  ∃ j < C.size, b = n+2+j ∧ a ∈ operands C j

def NoNested (n : Nat) (C : Circuit) : Prop := by
  classical
  exact ∀ a ∈ (Finset.range C.size).filter (fun j => (gateAt C j).op = .not),
    ∀ b ∈ (Finset.range C.size).filter (fun j => (gateAt C j).op = .not),
      ¬ Relation.TransGen (edge n C) (n+2+a) (n+2+b)

def Clean (n : Nat) (C : Circuit) (w : Nat) : Prop :=
  ∀ j < C.size, (gateAt C j).op = .not →
    ¬ (w = n+2+j ∨ Relation.TransGen (edge n C) (n+2+j) w)

theorem clean_parent {n : Nat} {C : Circuit} {u w : Nat}
    (hw : Clean n C w) (he : edge n C u w) : Clean n C u := by
  intro j hj hop hp
  apply hw j hj hop
  right
  rcases hp with heq | hp
  · rw [heq] at he
    exact Relation.TransGen.single he
  · exact hp.tail he

theorem value_gate {n : Nat} (C : Circuit) (hRB : ReadsBack (n+2) C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.size) :
    value C x (n+2+j) =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun u => value C x u) := by
  have hh : ReadsBack (inputs x).length C := by simpa only [inputs_length] using hRB
  simpa only [inputs_length] using wires_getD_gate C (inputs x) hh j hj

theorem clean_monotone {n : Nat} (C : Circuit) (hF2 : FanInTwo C)
    (hRB : ReadsBack (n+2) C) (w : Nat) (hw : w < n+2+C.size)
    (hc : Clean n C w) (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) :
    value C x w = true → value C y w = true := by
  classical
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hx
    by_cases hin : w < n+2
    · have vx : value C x w = (inputs x).getD w false :=
        wires_getD_input C (inputs x) w (by simpa only [inputs_length] using hin)
      have vy : value C y w = (inputs y).getD w false :=
        wires_getD_input C (inputs y) w (by simpa only [inputs_length] using hin)
      rw [vx] at hx
      rw [vy]
      by_cases hraw : w < n
      · rw [inputs_getD x w hraw] at hx
        rw [inputs_getD y w hraw]
        exact hxy _ hx
      · have he : w = n ∨ w = n+1 := by omega
        rcases he with rfl | rfl
        · simpa only [inputs_false] using hx
        · exact inputs_true y
    · let j := w - (n+2)
      have hj : j < C.size := by dsimp [j]; omega
      have hwj : w = n+2+j := by dsimp [j]; omega
      have hg : gateAt C j = C.gates[j] := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hm : gateAt C j ∈ C.gates := by rw [hg]; exact List.getElem_mem hj
      have hops := (hF2 _ hm).1
      change (gateAt C j).op = .and ∨ (gateAt C j).op = .or ∨
        (gateAt C j).op = .not at hops
      have step : ∀ u ∈ operands C j, value C x u = true → value C y u = true := by
        intro u hu huval
        have huin : u ∈ (gateAt C j).inputs := by
          unfold operands at hu
          split_ifs at hu
          · exact List.mem_of_mem_take hu
          · exact hu
        have hul : u < w := by
          rw [hwj]
          exact hRB j hj u huin
        have hcu : Clean n C u := clean_parent hc ⟨j,hj,hwj,hu⟩
        exact ih u hul (by omega) hcu huval
      rw [hwj, value_gate C hRB x j hj] at hx
      rw [hwj, value_gate C hRB y j hj]
      rcases hops with hop | hop | hop
      · rw [hop] at hx ⊢
        apply List.all_eq_true.mpr
        intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        have hx' := List.all_eq_true.mp hx (value C x u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
        exact step u (by simpa [operands, hop] using hu) hx'
      · rw [hop] at hx ⊢
        obtain ⟨z,hz,hzv⟩ := List.any_eq_true.mp hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact List.any_eq_true.mpr ⟨value C y u,List.mem_map.mpr ⟨u,hu,rfl⟩,
          step u (by simpa [operands, hop] using hu) hzv⟩
      · exact (hc j hj hop (Or.inl hwj)).elim

theorem no_nested_safe {n : Nat} (C : Circuit) (hF2 : FanInTwo C)
    (hRB : ReadsBack (n+2) C) (hno : NoNested n C) : SafeNot n C := by
  classical
  intro j hj hop
  cases hins : (gateAt C j).inputs with
  | nil =>
    left
    refine ⟨true,?_⟩
    intro x
    rw [value_gate C hRB x j hj, hop, hins]
    rfl
  | cons u rest =>
    have hu : u ∈ operands C j := by simp [operands, hop, hins]
    have hul : u < n+2+j := hRB j hj u (by simp [hins])
    have hc : Clean n C u := by
      intro a ha haop hp
      apply hno a (by simp [ha, haop]) j (by simp [hj, hop])
      have he : edge n C u (n+2+j) := ⟨j,hj,rfl,hu⟩
      rcases hp with heq | hp
      · rw [heq] at he
        exact Relation.TransGen.single he
      · exact hp.tail he
    have hv : ∀ x : Fin n → Bool, value C x (n+2+j) = !(value C x u) := by
      intro x
      rw [value_gate C hRB x j hj, hop, hins]
      rfl
    have mono := clean_monotone C hF2 hRB u (by omega) hc
    by_cases h0 : value C (fun _ : Fin n => false) u = true
    · left
      refine ⟨false,?_⟩
      intro x
      have hx := mono (fun _ => false) x (by intro i hi; contradiction) h0
      rw [hv x,hx]
      rfl
    · have h0' : value C (fun _ : Fin n => false) u = false := by
        cases he : value C (fun _ : Fin n => false) u <;> simp_all
      by_cases h1 : value C (fun _ : Fin n => true) u = false
      · left
        refine ⟨true,?_⟩
        intro x
        have hx : value C x u = false := by
          cases he : value C x u
          · rfl
          · have hh := mono x (fun _ => true) (by intro i hi; rfl) he
            rw [h1] at hh
            contradiction
        rw [hv x,hx]
        rfl
      · right
        have h1' : value C (fun _ : Fin n => true) u = true := by
          cases he : value C (fun _ : Fin n => true) u <;> simp_all
        constructor
        · rw [hv _,h1']; rfl
        · rw [hv _,h0']; rfl

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

noncomputable def binaryCount (C : Circuit) (op : GateOp) : Nat := by
  classical
  exact ((Finset.range C.size).filter
    (fun j => (gateAt C j).op = op ∧ (gateAt C j).inputs.length = 2)).card

open Classical in
theorem binary_list_count_eq_ids (C : Circuit) (op : GateOp) :
    (C.gates.filter (fun g => decide (g.op = op ∧ g.inputs.length = 2))).length =
      binaryCount C op := by
  classical
  rw [filter_length_eq_finset_card]
  simp only [binaryCount, Circuit.size, gateAt, decide_eq_true_eq]
  apply congrArg Finset.card
  ext j
  constructor
  · intro hj
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hj)
  · intro hj
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hj)

theorem and_count_eq_ids (C : Circuit) :
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length = binaryCount C .and := by
  classical
  rw [← binary_list_count_eq_ids]
  congr 1
  apply List.filter_congr
  intro g hg
  cases g.op <;> simp [Bool.beq_eq_decide_eq]

theorem or_count_eq_ids (C : Circuit) :
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length = binaryCount C .or := by
  classical
  rw [← binary_list_count_eq_ids]
  congr 1
  apply List.filter_congr
  intro g hg
  cases g.op <;> simp [Bool.beq_eq_decide_eq]

theorem binary_counts_le_size (C : Circuit) :
    binaryCount C .and + binaryCount C .or + notCount C ≤ C.size := by
  classical
  rw [← and_count_eq_ids, ← or_count_eq_ids]
  unfold notCount Circuit.size
  apply filter_three_disj_le
  · intro g
    cases g.op <;> simp [Bool.beq_eq_decide_eq]
  · intro g
    cases g.op <;> simp [Bool.beq_eq_decide_eq]
  · intro g
    cases g.op <;> simp [Bool.beq_eq_decide_eq]

theorem total_bound (n m : Nat) (C : Circuit)
    (ha : n - 1 ≤ binaryCount C .and)
    (ho : m - 1 ≤ binaryCount C .or) :
    n + m - 2 + notCount C ≤ C.size := by
  have hc := binary_counts_le_size C
  omega

theorem total_bound_lists (n m : Nat) (C : Circuit)
    (ha : n - 1 ≤ (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2 | _ => false)).length)
    (ho : m - 1 ≤ (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2 | _ => false)).length) :
    n + m - 2 + notCount C ≤ C.size := by
  rw [and_count_eq_ids] at ha
  rw [or_count_eq_ids] at ho
  exact total_bound n m C ha ho

end Lib1574

namespace Lib1574

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

theorem conclusion {n m : Nat} (owner : Fin n → Fin m)
    (hSurj : Function.Surjective owner) (C : Circuit)
    (f g : Fin (n+2+C.size)) (hF2 : FanInTwo C) (hRB : ReadsBack (n+2) C)
    (hfg : ∀ x : Fin n → Bool, value C x f.val = (List.ofFn x).all id ∧
      value C x g.val = decide (∃ i : Fin m, ∀ j, owner j = i → x j = true))
    (hSafe : SafeNot n C) :
    n-1 ≤ binaryCount C .and ∧ m-1 ≤ binaryCount C .or ∧
      n+m-2+notCount C ≤ C.size := by
  have hf : ∀ x : Fin n → Bool, value C x f.val = decide (∀ i, x i = true) := by
    intro x
    rw [(hfg x).1]
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true, List.mem_ofFn]
  have ha := lower_and C hF2 hRB hSafe f hf
  have ho := lower_or owner hSurj C hF2 hRB hSafe g (fun x => (hfg x).2)
  exact ⟨by simpa only [and_count_eq_ids] using ha,
    by simpa only [or_count_eq_ids] using ho, total_bound_lists n m C ha ho⟩

end Lib1574

end PEqualNP.Outside.L_lib_1574_aux

open PEqualNP.Outside.L_lib_1574_aux

theorem PEqualNP.Outside.L_lib_1574 : (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (n m : Nat) (owner : Fin n → Fin m), 2 ≤ m → Function.Surjective owner →
    ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (f g : Fin (n+2+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
      let wire := fun (v : Nat) (x : Fin n → Bool) => (C.wires (List.ofFn x ++ [false, true])).getD v false
      (∀ x : Fin n → Bool, wire f.val x = (List.ofFn x).all id ∧
        wire g.val x = decide (∃ i : Fin m, ∀ j, owner j = i → x j = true)) →
      let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
      let operands := fun j : Nat =>
        if (gate j).op = .not then (gate j).inputs.take 1 else (gate j).inputs
      let edge := fun a b : Nat => ∃ j < C.size, b = n+2+j ∧ a ∈ operands j
      let ids := Finset.range C.size
      let inv := ids.filter (fun j => (gate j).op = .not)
      ((∀ a ∈ inv, ∀ b ∈ inv, ¬ Relation.TransGen edge (n+2+a) (n+2+b)) ∨
        (∀ j ∈ inv, (∃ t : Bool, ∀ x, wire (n+2+j) x = t) ∨
          (wire (n+2+j) (fun _ => true) = false ∧ wire (n+2+j) (fun _ => false) = true))) →
      let count := fun (op : PEqualNP.CircuitLowerBounds.GateOp) =>
        (ids.filter (fun j => (gate j).op = op ∧ (gate j).inputs.length = 2)).card
      n-1 ≤ count .and ∧ m-1 ≤ count .or ∧ n+m-2+PEqualNP.NotBracket.notCount C ≤ C.size
) := by
  classical
  intro n m owner hm hSurj C f g hF2 hRB
  dsimp only
  intro hfg hcond
  have hSafe : Lib1574.SafeNot n C := by
    rcases hcond with hno | hsafe
    · exact Lib1574.no_nested_safe C hF2 hRB hno
    · intro j hj hop
      exact hsafe j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hop⟩)
  have hall := Lib1574.conclusion owner hSurj C f g hF2 hRB (by
    intro x
    constructor
    · exact (hfg x).1
    · exact (hfg x).2.trans (congrArg (@decide _) (Subsingleton.elim _ _))) hSafe
  dsimp only [Lib1574.binaryCount] at hall
  convert hall using 1 <;> congr!
