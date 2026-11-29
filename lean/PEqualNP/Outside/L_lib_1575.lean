import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1575_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def isAndOp : GateOp → Bool
  | GateOp.and => true
  | _ => false

def isOrOp : GateOp → Bool
  | GateOp.or => true
  | _ => false

theorem isNotOp_eq_true (op : GateOp) : isNotOp op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNotOp]

theorem isAndOp_eq_true (op : GateOp) : isAndOp op = true ↔ op = GateOp.and := by
  cases op <;> simp [isAndOp]

theorem isOrOp_eq_true (op : GateOp) : isOrOp op = true ↔ op = GateOp.or := by
  cases op <;> simp [isOrOp]

def operandsOf (C : Circuit) (j : Nat) : List Nat :=
  match (gateAt C j).op with
  | GateOp.not => (gateAt C j).inputs.take 1
  | _ => (gateAt C j).inputs

theorem operandsOf_eq_ite (C : Circuit) (j : Nat) (d : Decidable ((gateAt C j).op = GateOp.not)) :
    @ite _ ((gateAt C j).op = GateOp.not) d ((gateAt C j).inputs.take 1) (gateAt C j).inputs =
      operandsOf C j := by
  cases d with
  | isTrue h => simp [h, operandsOf]
  | isFalse h =>
    change (gateAt C j).inputs = operandsOf C j
    unfold operandsOf
    cases hop : (gateAt C j).op with
    | not => exact False.elim (h hop)
    | and => rfl
    | or => rfl
    | mod _ => rfl
    | maj => rfl

def binaryOf (C : Circuit) : Finset Nat :=
  (Finset.range C.size).filter (fun j => (operandsOf C j).length = 2)

def notsOf (C : Circuit) : Finset Nat :=
  (Finset.range C.size).filter (fun j => isNotOp (gateAt C j).op = true)

def and2Of (C : Circuit) : Finset Nat :=
  (Finset.range C.size).filter (fun j => isAndOp (gateAt C j).op = true ∧ (operandsOf C j).length = 2)

def or2Of (C : Circuit) : Finset Nat :=
  (Finset.range C.size).filter (fun j => isOrOp (gateAt C j).op = true ∧ (operandsOf C j).length = 2)

def evalFold (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init

def wireVal (n : Nat) (C : Circuit) (x : Fin n → Bool) (v : Nat) : Bool :=
  (C.wires (List.ofFn x ++ [false, true])).getD v false

theorem wires_eq_evalFold (C : Circuit) (inp : List Bool) :
    C.wires inp = evalFold C.gates inp := rfl

theorem evalFold_length (gs : List Gate) (init : List Bool) :
    (evalFold gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [evalFold]
  | cons g tl ih =>
    simp only [evalFold, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem evalFold_append (gs1 gs2 : List Gate) (init : List Bool) :
    evalFold (gs1 ++ gs2) init = evalFold gs2 (evalFold gs1 init) := by
  simp [evalFold, List.foldl_append]

theorem evalFold_getD_lt (gs : List Gate) (init : List Bool) (i : Nat) (hi : i < init.length) :
    (evalFold gs init).getD i false = init.getD i false := by
  induction gs generalizing init with
  | nil => simp [evalFold]
  | cons g tl ih =>
    simp only [evalFold, List.foldl_cons] at ih ⊢
    have hi' : i < (init ++ [g.op.eval (g.inputs.map fun k => init.getD k false)]).length := by
      simp
      omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wireVal_input (n : Nat) (C : Circuit) (x : Fin n → Bool) (i : Nat) (hi : i < n) :
    wireVal n C x i = x ⟨i, hi⟩ := by
  unfold wireVal
  rw [wires_eq_evalFold]
  have hlen : i < (List.ofFn x ++ [false, true]).length := by
    simp
    omega
  rw [evalFold_getD_lt _ _ i hlen]
  have hi' : i < (List.ofFn x).length := by simp [hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_ofFn]
  simp [hi]

theorem wireVal_const_false (n : Nat) (C : Circuit) (x : Fin n → Bool) :
    wireVal n C x n = false := by
  unfold wireVal
  rw [wires_eq_evalFold]
  have hlen : n < (List.ofFn x ++ [false, true]).length := by simp
  rw [evalFold_getD_lt _ _ n hlen]
  simp [List.getD_eq_getElem?_getD]

theorem wireVal_const_true (n : Nat) (C : Circuit) (x : Fin n → Bool) :
    wireVal n C x (n + 1) = true := by
  unfold wireVal
  rw [wires_eq_evalFold]
  have hlen : n + 1 < (List.ofFn x ++ [false, true]).length := by simp
  rw [evalFold_getD_lt _ _ (n + 1) hlen]
  simp [List.getD_eq_getElem?_getD]

theorem wireVal_out_of_range (n : Nat) (C : Circuit) (x : Fin n → Bool) (v : Nat)
    (hv : n + 2 + C.size ≤ v) : wireVal n C x v = false := by
  unfold wireVal
  rw [wires_eq_evalFold]
  have hlen : (evalFold C.gates (List.ofFn x ++ [false, true])).length ≤ v := by
    rw [evalFold_length]
    simp only [Circuit.size] at hv
    simp
    omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem gateAt_eq_getElem (C : Circuit) (j : Nat) (hj : j < C.size) :
    gateAt C j = C.gates[j] := by
  unfold gateAt
  simp only [List.getD_eq_getElem?_getD]
  have hj' : j < C.gates.length := hj
  rw [List.getElem?_eq_getElem hj']
  rfl

theorem wireVal_gate (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.size) :
    wireVal n C x (n + 2 + j) =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (wireVal n C x)) := by
  have hj' : j < C.gates.length := hj
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj'
    rw [h2] at h1
    simp at h1 ⊢
  set inp := List.ofFn x ++ [false, true]
  set w0 := evalFold (C.gates.take j) inp
  have hw0len : w0.length = n + 2 + j := by
    rw [evalFold_length]
    have htake : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj')
    simp [inp, htake]
  set g := C.gates[j]
  set w1 := evalFold [g] w0
  have hw1eq : w1 = w0 ++ [g.op.eval (g.inputs.map fun i => w0.getD i false)] := by
    simp [w1, evalFold]
  have hw1len : n + 2 + j < w1.length := by
    rw [hw1eq]
    simp [hw0len]
  have hwire_all : C.wires inp = evalFold (C.gates.drop (j + 1)) w1 := by
    rw [wires_eq_evalFold]
    conv_lhs => rw [hsplit]
    rw [evalFold_append, evalFold_append]
  have hval_lt : ∀ i < n + 2 + j, wireVal n C x i = w0.getD i false := by
    intro i hi
    unfold wireVal
    change (C.wires inp).getD i false = w0.getD i false
    rw [hwire_all]
    have hi1 : i < w1.length := by omega
    rw [evalFold_getD_lt _ _ i hi1]
    rw [hw1eq]
    have hi0 : i < w0.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi0]
  have hval_j : wireVal n C x (n + 2 + j) = g.op.eval (g.inputs.map fun i => w0.getD i false) := by
    unfold wireVal
    change (C.wires inp).getD (n + 2 + j) false = _
    rw [hwire_all, evalFold_getD_lt _ _ (n + 2 + j) hw1len, hw1eq]
    have hle : w0.length ≤ n + 2 + j := by omega
    have hsub : n + 2 + j - w0.length = 0 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hsub]
  rw [hval_j, gateAt_eq_getElem C j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < n + 2 + j := by
    have hr := hR j hj' i
    rw [gateAt_eq_getElem C j hj] at hr
    exact hr hi
  exact (hval_lt i hilt).symm

theorem fanInTwo_gateAt (C : Circuit) (hF : FanInTwo C) (j : Nat) (hj : j < C.size) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or ∨ (gateAt C j).op = GateOp.not) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  have hj' : j < C.gates.length := hj
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj'
  have hf := hF C.gates[j] hmem
  rw [gateAt_eq_getElem C j hj]
  refine ⟨?_, hf.2⟩
  have h1 : C.gates[j].op = GateOp.and ∨ C.gates[j].op = GateOp.or ∨ C.gates[j].op = GateOp.not := by
    simpa using hf.1
  exact h1

theorem operandsOf_len_le_two (C : Circuit) (hF : FanInTwo C) (j : Nat) (hj : j < C.size) :
    (operandsOf C j).length ≤ 2 := by
  have h := (fanInTwo_gateAt C hF j hj).2
  unfold operandsOf
  cases (gateAt C j).op <;> simp <;> omega

theorem operandsOf_mem_inputs (C : Circuit) (j a : Nat) (ha : a ∈ operandsOf C j) :
    a ∈ (gateAt C j).inputs := by
  unfold operandsOf at ha
  cases h : (gateAt C j).op <;> simp [h] at ha
  · exact ha
  · exact ha
  · exact List.mem_of_mem_take ha
  · exact ha
  · exact ha

theorem operandsOf_mem_lt (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (j a : Nat) (hj : j < C.size) (ha : a ∈ operandsOf C j) : a < n + 2 + j :=
  hR j hj a (operandsOf_mem_inputs C j a ha)

theorem wireVal_operands_nil (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (j : Nat) (hj : j < C.size) (h0 : operandsOf C j = []) :
    ∃ c : Bool, ∀ x : Fin n → Bool, wireVal n C x (n + 2 + j) = c := by
  have hft := (fanInTwo_gateAt C hF j hj).1
  rcases hft with hop | hop | hop
  · refine ⟨true, fun x => ?_⟩
    rw [wireVal_gate n C hR x j hj]
    have hins : (gateAt C j).inputs = [] := by simpa [operandsOf, hop] using h0
    simp [hop, hins, GateOp.eval]
  · refine ⟨false, fun x => ?_⟩
    rw [wireVal_gate n C hR x j hj]
    have hins : (gateAt C j).inputs = [] := by simpa [operandsOf, hop] using h0
    simp [hop, hins, GateOp.eval]
  · refine ⟨true, fun x => ?_⟩
    rw [wireVal_gate n C hR x j hj]
    have htake : (gateAt C j).inputs.take 1 = [] := by simpa [operandsOf, hop] using h0
    have hins : (gateAt C j).inputs = [] := by
      cases h : (gateAt C j).inputs with
      | nil => rfl
      | cons a tl => simp [h] at htake
    simp [hop, hins, GateOp.eval]

theorem wireVal_operands_singleton (n : Nat) (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (j a : Nat) (hj : j < C.size) (h1 : operandsOf C j = [a]) :
    ∀ x : Fin n → Bool,
      wireVal n C x (n + 2 + j) = Bool.xor (wireVal n C x a) (isNotOp (gateAt C j).op) := by
  intro x
  rw [wireVal_gate n C hR x j hj]
  have hft := (fanInTwo_gateAt C hF j hj).1
  rcases hft with hop | hop | hop
  · have hins : (gateAt C j).inputs = [a] := by simpa [operandsOf, hop] using h1
    simp [hop, hins, GateOp.eval, isNotOp]
  · have hins : (gateAt C j).inputs = [a] := by simpa [operandsOf, hop] using h1
    simp [hop, hins, GateOp.eval, isNotOp]
  · have htake : (gateAt C j).inputs.take 1 = [a] := by simpa [operandsOf, hop] using h1
    cases hins : (gateAt C j).inputs with
    | nil => simp [hins] at htake
    | cons a' tl =>
      simp [hins] at htake
      subst htake
      simp [hop, GateOp.eval, isNotOp]

theorem wireVal_operands_pair (n : Nat) (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (j a b : Nat) (hj : j < C.size) (h2 : operandsOf C j = [a, b]) :
    ((gateAt C j).op = GateOp.and ∧
      ∀ x : Fin n → Bool, wireVal n C x (n + 2 + j) = (wireVal n C x a && wireVal n C x b)) ∨
    ((gateAt C j).op = GateOp.or ∧
      ∀ x : Fin n → Bool, wireVal n C x (n + 2 + j) = (wireVal n C x a || wireVal n C x b)) := by
  have hft := (fanInTwo_gateAt C hF j hj).1
  rcases hft with hop | hop | hop
  · left
    refine ⟨hop, fun x => ?_⟩
    rw [wireVal_gate n C hR x j hj]
    have hins : (gateAt C j).inputs = [a, b] := by simpa [operandsOf, hop] using h2
    simp [hop, hins, GateOp.eval]
  · right
    refine ⟨hop, fun x => ?_⟩
    rw [wireVal_gate n C hR x j hj]
    have hins : (gateAt C j).inputs = [a, b] := by simpa [operandsOf, hop] using h2
    simp [hop, hins, GateOp.eval]
  · exfalso
    have htake : (gateAt C j).inputs.take 1 = [a, b] := by simpa [operandsOf, hop] using h2
    have hlen : ((gateAt C j).inputs.take 1).length = 2 := by rw [htake]; rfl
    have hle : ((gateAt C j).inputs.take 1).length ≤ 1 := by simp
    omega

theorem filter_range_card_eq_list_filter_length (l : List Gate) (p : Gate → Bool) (d : Gate) :
    ((Finset.range l.length).filter (fun j => p (l.getD j d) = true)).card =
      (l.filter p).length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs g ih =>
    have hlen : (xs ++ [g]).length = xs.length + 1 := by simp
    rw [hlen, Finset.range_add_one, Finset.filter_insert]
    have hget_last : (xs ++ [g]).getD xs.length d = g := by
      simp [List.getD_eq_getElem?_getD]
    have hcongr :
        (Finset.range xs.length).filter (fun j => p ((xs ++ [g]).getD j d) = true) =
        (Finset.range xs.length).filter (fun j => p (xs.getD j d) = true) := by
      apply Finset.filter_congr
      intro j hj
      have hjlt : j < xs.length := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
    rw [hget_last, hcongr, List.filter_append]
    have hnotmem : xs.length ∉ (Finset.range xs.length).filter (fun j => p (xs.getD j d) = true) := by
      simp
    by_cases hp : p g = true
    · simp only [hp, ite_true, Finset.card_insert_of_notMem hnotmem, List.filter_cons,
        List.filter_nil, List.length_append, List.length_cons, List.length_nil, ih]
    · have hpf : p g = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
        List.length_append, List.length_nil, Nat.add_zero, ih]

theorem notsOf_card_eq_notCount (C : Circuit) : (notsOf C).card = notCount C := by
  unfold notsOf notCount Circuit.size gateAt
  rw [filter_range_card_eq_list_filter_length C.gates (fun g => isNotOp g.op) ⟨GateOp.or, []⟩]
  congr 1
  apply List.filter_congr
  intro g _
  cases g with
  | mk op ins => cases op <;> simp [isNotOp]

theorem disjoint_binary_nots (C : Circuit) : Disjoint (binaryOf C) (notsOf C) := by
  rw [Finset.disjoint_left]
  intro j hjb hjn
  simp only [binaryOf, notsOf, Finset.mem_filter] at hjb hjn
  have hop : (gateAt C j).op = GateOp.not := (isNotOp_eq_true _).mp hjn.2
  have hle : (operandsOf C j).length ≤ 1 := by
    simp [operandsOf, hop]
  omega

theorem binary_add_notCount_le_size (C : Circuit) :
    (binaryOf C).card + notCount C ≤ C.size := by
  rw [← notsOf_card_eq_notCount C, ← Finset.card_union_of_disjoint (disjoint_binary_nots C)]
  have hsub : binaryOf C ∪ notsOf C ⊆ Finset.range C.size := by
    intro j hj
    simp only [Finset.mem_union, binaryOf, notsOf, Finset.mem_filter] at hj
    rcases hj with h | h <;> exact h.1
  calc (binaryOf C ∪ notsOf C).card ≤ (Finset.range C.size).card := Finset.card_le_card hsub
    _ = C.size := Finset.card_range C.size

theorem and2_or2_notCount_le_size (C : Circuit) :
    (and2Of C).card + (or2Of C).card + notCount C ≤ C.size := by
  rw [← notsOf_card_eq_notCount C]
  have hd1 : Disjoint (and2Of C) (or2Of C) := by
    rw [Finset.disjoint_left]
    intro j ha ho
    simp only [and2Of, or2Of, Finset.mem_filter] at ha ho
    have h1 := (isAndOp_eq_true _).mp ha.2.1
    have h2 := (isOrOp_eq_true _).mp ho.2.1
    rw [h1] at h2
    cases h2
  have hd2 : Disjoint (and2Of C ∪ or2Of C) (notsOf C) := by
    rw [Finset.disjoint_left]
    intro j hao hn
    simp only [Finset.mem_union, and2Of, or2Of, notsOf, Finset.mem_filter] at hao hn
    have h3 := (isNotOp_eq_true _).mp hn.2
    rcases hao with ha | ho
    · have h1 := (isAndOp_eq_true _).mp ha.2.1
      rw [h1] at h3
      cases h3
    · have h2 := (isOrOp_eq_true _).mp ho.2.1
      rw [h2] at h3
      cases h3
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  have hsub : (and2Of C ∪ or2Of C) ∪ notsOf C ⊆ Finset.range C.size := by
    intro j hj
    simp only [Finset.mem_union, and2Of, or2Of, notsOf, Finset.mem_filter] at hj
    rcases hj with (h | h) | h <;> exact h.1
  calc ((and2Of C ∪ or2Of C) ∪ notsOf C).card ≤ (Finset.range C.size).card :=
        Finset.card_le_card hsub
    _ = C.size := Finset.card_range C.size

def edgeOf (n : Nat) (C : Circuit) (a b : Nat) : Prop :=
  ∃ j < C.size, b = n + 2 + j ∧ a ∈ operandsOf C j

def ancestorOf (n : Nat) (C : Circuit) (a b : Nat) : Prop :=
  Relation.ReflTransGen (edgeOf n C) a b

noncomputable def coneOf (n : Nat) (C : Circuit) (v : Nat) : Finset Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (binaryOf C).filter (fun j => ancestorOf n C (n + 2 + j) v)

noncomputable def varsOf (n : Nat) (C : Circuit) (v : Nat) : Finset (Fin n) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun k : Fin n => ancestorOf n C k.val v)

theorem edgeOf_lt (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) {a b : Nat}
    (h : edgeOf n C a b) : a < b := by
  rcases h with ⟨j, hj, rfl, ha⟩
  exact operandsOf_mem_lt n C hR j a hj ha

theorem ancestorOf_le (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) {a b : Nat}
    (h : ancestorOf n C a b) : a ≤ b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    have hlt := edgeOf_lt n C hR hstep
    omega

theorem ancestorOf_lt (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) {a b : Nat}
    (h : ancestorOf n C a b) (hne : a ≠ b) : a < b := by
  have hle := ancestorOf_le n C hR h
  omega

def isUnaryGate (n : Nat) (C : Circuit) (v : Nat) : Prop :=
  ∃ j < C.size, v = n + 2 + j ∧ (operandsOf C j).length = 1

def traceWire (n : Nat) (C : Circuit) (v : Nat) : Nat × Bool :=
  if _h1 : n + 2 ≤ v ∧ v - (n + 2) < C.size then
    match operandsOf C (v - (n + 2)) with
    | [a] =>
      if _ha : a < v then
        let p := traceWire n C a
        (p.1, Bool.xor p.2 (isNotOp (gateAt C (v - (n + 2))).op))
      else (v, false)
    | _ => (v, false)
  else (v, false)
termination_by v

theorem traceWire_of_not_unary (n : Nat) (C : Circuit) (v : Nat) (hnu : ¬ isUnaryGate n C v) :
    traceWire n C v = (v, false) := by
  rw [traceWire]
  by_cases h1 : n + 2 ≤ v ∧ v - (n + 2) < C.size
  · simp only [h1, and_self, dite_true]
    cases h2 : operandsOf C (v - (n + 2)) with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil =>
        exfalso
        apply hnu
        refine ⟨v - (n + 2), h1.2, by omega, by simp [h2]⟩
      | cons b tl2 => rfl
  · simp [h1]

theorem traceWire_of_unary (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (j a : Nat) (hj : j < C.size) (h1 : operandsOf C j = [a]) :
    traceWire n C (n + 2 + j) =
      ((traceWire n C a).1, Bool.xor (traceWire n C a).2 (isNotOp (gateAt C j).op)) := by
  have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h1])
  rw [traceWire]
  have hsub : n + 2 + j - (n + 2) = j := by omega
  have hcond : n + 2 ≤ n + 2 + j ∧ j < C.size := ⟨Nat.le_add_right _ _, hj⟩
  simp only [hsub, hcond, and_self, dite_true, h1, ha]

theorem traceWire_val (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (x : Fin n → Bool) (v : Nat) :
    wireVal n C x v = Bool.xor (wireVal n C x (traceWire n C v).1) (traceWire n C v).2 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hu : isUnaryGate n C v
    · rcases hu with ⟨j, hj, rfl, hlen⟩
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
          rw [traceWire_of_unary n C hR j a hj h2]
          rw [wireVal_operands_singleton n C hF hR j a hj h2 x]
          rw [ih a ha]
          simp
        | cons b tl2 => simp [h2] at hlen
    · rw [traceWire_of_not_unary n C v hu]
      simp

theorem traceWire_not_unary (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (v : Nat) :
    ¬ isUnaryGate n C (traceWire n C v).1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hu : isUnaryGate n C v
    · rcases hu with ⟨j, hj, rfl, hlen⟩
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
          rw [traceWire_of_unary n C hR j a hj h2]
          exact ih a ha
        | cons b tl2 => simp [h2] at hlen
    · rw [traceWire_of_not_unary n C v hu]
      exact hu

theorem traceWire_ancestor (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (v : Nat) :
    ancestorOf n C (traceWire n C v).1 v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hu : isUnaryGate n C v
    · rcases hu with ⟨j, hj, rfl, hlen⟩
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
          rw [traceWire_of_unary n C hR j a hj h2]
          exact Relation.ReflTransGen.tail (ih a ha) ⟨j, hj, rfl, by simp [h2]⟩
        | cons b tl2 => simp [h2] at hlen
    · rw [traceWire_of_not_unary n C v hu]
      exact Relation.ReflTransGen.refl

theorem traceWire_ancestor_iff (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (w v : Nat) (hnu : ¬ isUnaryGate n C w) :
    ancestorOf n C w v ↔ ancestorOf n C w (traceWire n C v).1 := by
  constructor
  · intro hanc
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      by_cases hu : isUnaryGate n C v
      · rcases hu with ⟨j, hj, rfl, hlen⟩
        cases h2 : operandsOf C j with
        | nil => simp [h2] at hlen
        | cons a tl =>
          cases tl with
          | nil =>
            have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
            rw [traceWire_of_unary n C hR j a hj h2]
            cases Relation.ReflTransGen.cases_tail hanc with
            | inl heq =>
              exfalso
              exact hnu ⟨j, hj, heq.symm, by simp [h2]⟩
            | inr htail =>
              rcases htail with ⟨c, hprev, hstep⟩
              rcases hstep with ⟨j', _, heq, hmem⟩
              have hjj : j' = j := by omega
              subst hjj
              rw [h2] at hmem
              have hca : c = a := List.mem_singleton.mp hmem
              subst c
              exact ih a ha hprev
          | cons b tl2 => simp [h2] at hlen
      · rw [traceWire_of_not_unary n C v hu]
        exact hanc
  · intro hanc
    exact Relation.ReflTransGen.trans hanc (traceWire_ancestor n C hR v)

theorem traceWire_between (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (w v : Nat) (hanc : ancestorOf n C w v) (hnot : ¬ ancestorOf n C w (traceWire n C v).1) :
    (traceWire n C w).1 = (traceWire n C v).1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hu : isUnaryGate n C v
    · rcases hu with ⟨j, hj, rfl, hlen⟩
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
          rw [traceWire_of_unary n C hR j a hj h2] at hnot ⊢
          cases Relation.ReflTransGen.cases_tail hanc with
          | inl heq =>
            rw [← heq, traceWire_of_unary n C hR j a hj h2]
          | inr htail =>
            rcases htail with ⟨c, hprev, hstep⟩
            rcases hstep with ⟨j', _, heq, hmem⟩
            have hjj : j' = j := by omega
            subst hjj
            rw [h2] at hmem
            have hca : c = a := List.mem_singleton.mp hmem
            subst c
            exact ih a ha hprev hnot
        | cons b tl2 => simp [h2] at hlen
    · rw [traceWire_of_not_unary n C v hu] at hnot
      exact False.elim (hnot hanc)

theorem not_unary_of_lt_n (n : Nat) (C : Circuit) (k : Nat) (hk : k < n) :
    ¬ isUnaryGate n C k := by
  rintro ⟨j, _, heq, _⟩
  omega

theorem not_unary_of_binary (n : Nat) (C : Circuit) (j : Nat) (hj : j ∈ binaryOf C) :
    ¬ isUnaryGate n C (n + 2 + j) := by
  rintro ⟨j', _, heq, hlen⟩
  have hjj : j' = j := by omega
  subst hjj
  simp only [binaryOf, Finset.mem_filter] at hj
  omega

theorem coneOf_traceWire (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (v : Nat) :
    coneOf n C (traceWire n C v).1 = coneOf n C v := by
  classical
  ext j
  simp only [coneOf, Finset.mem_filter]
  constructor
  · rintro ⟨hjb, hanc⟩
    exact ⟨hjb, (traceWire_ancestor_iff n C hR (n + 2 + j) v (not_unary_of_binary n C j hjb)).mpr hanc⟩
  · rintro ⟨hjb, hanc⟩
    exact ⟨hjb, (traceWire_ancestor_iff n C hR (n + 2 + j) v (not_unary_of_binary n C j hjb)).mp hanc⟩

theorem varsOf_traceWire (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (v : Nat) :
    varsOf n C (traceWire n C v).1 = varsOf n C v := by
  classical
  ext k
  simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (traceWire_ancestor_iff n C hR k.val v (not_unary_of_lt_n n C k.val k.isLt)).symm

theorem coneOf_nonempty_trace (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (v : Nat) (hne : (coneOf n C v).Nonempty) :
    ∃ j ∈ coneOf n C v, (traceWire n C v).1 = n + 2 + j ∧ ∀ j' ∈ coneOf n C v, j' ≤ j := by
  classical
  rcases hne with ⟨j0, hj0⟩
  set u := (traceWire n C v).1
  have hnu : ¬ isUnaryGate n C u := traceWire_not_unary n C hR v
  have hj0u : j0 ∈ coneOf n C u := by rw [coneOf_traceWire n C hR v]; exact hj0
  simp only [coneOf, Finset.mem_filter] at hj0u
  have hju : ∃ j ∈ coneOf n C v, u = n + 2 + j := by
    cases Relation.ReflTransGen.cases_tail hj0u.2 with
    | inl heq =>
      exact ⟨j0, hj0, heq⟩
    | inr htail =>
      rcases htail with ⟨_, _, hstep⟩
      rcases hstep with ⟨j, hj, heq, ha⟩
      have hpos : 0 < (operandsOf C j).length := List.length_pos_of_mem ha
      have hle : (operandsOf C j).length ≤ 2 := operandsOf_len_le_two C hF j hj
      have hne1 : (operandsOf C j).length ≠ 1 := by
        intro h1
        exact hnu ⟨j, hj, heq, h1⟩
      have hlen2 : (operandsOf C j).length = 2 := by omega
      have hjb : j ∈ binaryOf C := by
        simp only [binaryOf, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, hlen2⟩
      have hjc : j ∈ coneOf n C v := by
        simp only [coneOf, Finset.mem_filter]
        refine ⟨hjb, ?_⟩
        rw [← heq]
        exact traceWire_ancestor n C hR v
      exact ⟨j, hjc, heq⟩
  rcases hju with ⟨j, hjc, hueq⟩
  refine ⟨j, hjc, hueq, ?_⟩
  intro j' hj'
  have hj'u : j' ∈ coneOf n C u := by rw [coneOf_traceWire n C hR v]; exact hj'
  simp only [coneOf, Finset.mem_filter] at hj'u
  have hle := ancestorOf_le n C hR hj'u.2
  omega

theorem same_cone_same_trace (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (v1 v2 : Nat) (heq : coneOf n C v1 = coneOf n C v2) (hne : (coneOf n C v1).Nonempty) :
    (traceWire n C v1).1 = (traceWire n C v2).1 := by
  rcases coneOf_nonempty_trace n C hF hR v1 hne with ⟨j1, hj1, hu1, hmax1⟩
  have hne2 : (coneOf n C v2).Nonempty := by rwa [← heq]
  rcases coneOf_nonempty_trace n C hF hR v2 hne2 with ⟨j2, hj2, hu2, hmax2⟩
  have h12 : j1 ≤ j2 := hmax2 j1 (heq ▸ hj1)
  have h21 : j2 ≤ j1 := hmax1 j2 (heq.symm ▸ hj2)
  have hjj : j1 = j2 := by omega
  omega

def edgeS (n : Nat) (C : Circuit) (S : Finset Nat) (a b : Nat) : Prop :=
  ∃ j < C.size, b = n + 2 + j ∧ a ∈ operandsOf C j ∧ ((operandsOf C j).length = 1 ∨ j ∈ S)

def reachS (n : Nat) (C : Circuit) (S : Finset Nat) (a b : Nat) : Prop :=
  Relation.ReflTransGen (edgeS n C S) a b

def isLeafS (n : Nat) (C : Circuit) (S : Finset Nat) (w : Nat) : Prop :=
  ¬ (∃ j < C.size, w = n + 2 + j ∧ ((operandsOf C j).length = 1 ∨ j ∈ S))

noncomputable def coneS (n : Nat) (C : Circuit) (S : Finset Nat) (v : Nat) : Finset Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  S.filter (fun j => reachS n C S (n + 2 + j) v)

noncomputable def leavesS (n : Nat) (C : Circuit) (S : Finset Nat) (v : Nat) : Finset Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.range (v + 1)).filter (fun w => isLeafS n C S w ∧ reachS n C S w v)

theorem edgeS_imp_edge (n : Nat) (C : Circuit) (S : Finset Nat) {a b : Nat}
    (h : edgeS n C S a b) : edgeOf n C a b := by
  rcases h with ⟨j, hj, rfl, ha, _⟩
  exact ⟨j, hj, rfl, ha⟩

theorem reachS_imp_ancestor (n : Nat) (C : Circuit) (S : Finset Nat) {a b : Nat}
    (h : reachS n C S a b) : ancestorOf n C a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (edgeS_imp_edge n C S hstep)

theorem reachS_le (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    {a b : Nat} (h : reachS n C S a b) : a ≤ b :=
  ancestorOf_le n C hR (reachS_imp_ancestor n C S h)

theorem edgeS_binary_iff (n : Nat) (C : Circuit) (hF : FanInTwo C) (a b : Nat) :
    edgeS n C (binaryOf C) a b ↔ edgeOf n C a b := by
  constructor
  · exact edgeS_imp_edge n C (binaryOf C)
  · rintro ⟨j, hj, rfl, ha⟩
    have hpos : 0 < (operandsOf C j).length := List.length_pos_of_mem ha
    have hle : (operandsOf C j).length ≤ 2 := operandsOf_len_le_two C hF j hj
    refine ⟨j, hj, rfl, ha, ?_⟩
    by_cases h1 : (operandsOf C j).length = 1
    · exact Or.inl h1
    · right
      simp only [binaryOf, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj, by omega⟩

theorem reachS_binary_iff (n : Nat) (C : Circuit) (hF : FanInTwo C) (a b : Nat) :
    reachS n C (binaryOf C) a b ↔ ancestorOf n C a b := by
  constructor
  · exact reachS_imp_ancestor n C (binaryOf C)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((edgeS_binary_iff n C hF _ _).mpr hstep)

theorem coneS_binary_eq (n : Nat) (C : Circuit) (hF : FanInTwo C) (v : Nat) :
    coneS n C (binaryOf C) v = coneOf n C v := by
  classical
  ext j
  simp only [coneS, coneOf, Finset.mem_filter, reachS_binary_iff n C hF]

theorem mem_leavesS_iff (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (w v : Nat) : w ∈ leavesS n C S v ↔ isLeafS n C S w ∧ reachS n C S w v := by
  classical
  simp only [leavesS, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hle := reachS_le n C hR S h.2
    exact ⟨by omega, h⟩

theorem leavesS_mono (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    {u v : Nat} (h : reachS n C S u v) : leavesS n C S u ⊆ leavesS n C S v := by
  intro w hw
  rw [mem_leavesS_iff n C hR S] at hw ⊢
  exact ⟨hw.1, Relation.ReflTransGen.trans hw.2 h⟩

theorem coneS_mono (n : Nat) (C : Circuit) (S : Finset Nat) {u v : Nat}
    (h : reachS n C S u v) : coneS n C S u ⊆ coneS n C S v := by
  classical
  intro j hj
  simp only [coneS, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, Relation.ReflTransGen.trans hj.2 h⟩

theorem leavesS_nonempty (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (hS : S ⊆ binaryOf C) (v : Nat) : (leavesS n C S v).Nonempty := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hl : isLeafS n C S v
    · refine ⟨v, ?_⟩
      rw [mem_leavesS_iff n C hR S]
      exact ⟨hl, Relation.ReflTransGen.refl⟩
    · unfold isLeafS at hl
      push Not at hl
      rcases hl with ⟨j, hj, rfl, hkind⟩
      have hpos : 0 < (operandsOf C j).length := by
        rcases hkind with h1 | hjS
        · omega
        · have hjb := hS hjS
          simp only [binaryOf, Finset.mem_filter] at hjb
          omega
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hpos
      | cons a tl =>
        have ha_mem : a ∈ operandsOf C j := by simp [h2]
        have ha_lt : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj ha_mem
        rcases ih a ha_lt with ⟨w, hw⟩
        refine ⟨w, leavesS_mono n C hR S (Relation.ReflTransGen.single ⟨j, hj, rfl, ha_mem, hkind⟩) hw⟩

theorem traceWire_reachS (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (v : Nat) : reachS n C S (traceWire n C v).1 v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hu : isUnaryGate n C v
    · rcases hu with ⟨j, hj, rfl, hlen⟩
      cases h2 : operandsOf C j with
      | nil => simp [h2] at hlen
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
          rw [traceWire_of_unary n C hR j a hj h2]
          exact Relation.ReflTransGen.tail (ih a ha) ⟨j, hj, rfl, by simp [h2], Or.inl (by simp [h2])⟩
        | cons b tl2 => simp [h2] at hlen
    · rw [traceWire_of_not_unary n C v hu]
      exact Relation.ReflTransGen.refl

theorem traceWire_reachS_iff (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (w v : Nat) (hnu : ¬ isUnaryGate n C w) :
    reachS n C S w v ↔ reachS n C S w (traceWire n C v).1 := by
  constructor
  · intro hanc
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      by_cases hu : isUnaryGate n C v
      · rcases hu with ⟨j, hj, rfl, hlen⟩
        cases h2 : operandsOf C j with
        | nil => simp [h2] at hlen
        | cons a tl =>
          cases tl with
          | nil =>
            have ha : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj (by simp [h2])
            rw [traceWire_of_unary n C hR j a hj h2]
            cases Relation.ReflTransGen.cases_tail hanc with
            | inl heq =>
              exfalso
              exact hnu ⟨j, hj, heq.symm, by simp [h2]⟩
            | inr htail =>
              rcases htail with ⟨c, hprev, hstep⟩
              rcases hstep with ⟨j', _, heq, hmem, _⟩
              have hjj : j' = j := by omega
              subst hjj
              rw [h2] at hmem
              have hca : c = a := List.mem_singleton.mp hmem
              subst c
              exact ih a ha hprev
          | cons b tl2 => simp [h2] at hlen
      · rw [traceWire_of_not_unary n C v hu]
        exact hanc
  · intro hanc
    exact Relation.ReflTransGen.trans hanc (traceWire_reachS n C hR S v)

theorem not_unary_of_leafS (n : Nat) (C : Circuit) (S : Finset Nat) (w : Nat)
    (hl : isLeafS n C S w) : ¬ isUnaryGate n C w := by
  rintro ⟨j, hj, heq, hlen⟩
  exact hl ⟨j, hj, heq, Or.inl hlen⟩

theorem coneS_traceWire (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (hS : S ⊆ binaryOf C) (v : Nat) :
    coneS n C S (traceWire n C v).1 = coneS n C S v := by
  classical
  ext j
  simp only [coneS, Finset.mem_filter]
  constructor
  · rintro ⟨hjS, hanc⟩
    exact ⟨hjS, (traceWire_reachS_iff n C hR S (n + 2 + j) v (not_unary_of_binary n C j (hS hjS))).mpr hanc⟩
  · rintro ⟨hjS, hanc⟩
    exact ⟨hjS, (traceWire_reachS_iff n C hR S (n + 2 + j) v (not_unary_of_binary n C j (hS hjS))).mp hanc⟩

theorem leavesS_traceWire (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (v : Nat) : leavesS n C S (traceWire n C v).1 = leavesS n C S v := by
  ext w
  rw [mem_leavesS_iff n C hR S, mem_leavesS_iff n C hR S]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hl, (traceWire_reachS_iff n C hR S w v (not_unary_of_leafS n C S w hl)).mpr hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl, (traceWire_reachS_iff n C hR S w v (not_unary_of_leafS n C S w hl)).mp hr⟩

theorem leavesS_of_leaf (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (u : Nat) (hl : isLeafS n C S u) : leavesS n C S u = {u} := by
  ext w
  rw [mem_leavesS_iff n C hR S, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hr⟩
    cases hr with
    | refl => rfl
    | tail _ hstep =>
      rcases hstep with ⟨j, hj, heq, _, hkind⟩
      exact False.elim (hl ⟨j, hj, heq, hkind⟩)
  · rintro rfl
    exact ⟨hl, Relation.ReflTransGen.refl⟩

theorem leavesS_of_binary (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (hS : S ⊆ binaryOf C) (j a b : Nat) (hjS : j ∈ S) (h2 : operandsOf C j = [a, b]) :
    leavesS n C S (n + 2 + j) = leavesS n C S a ∪ leavesS n C S b := by
  have hjb := hS hjS
  simp only [binaryOf, Finset.mem_filter, Finset.mem_range] at hjb
  have hj : j < C.size := hjb.1
  ext w
  simp only [Finset.mem_union, mem_leavesS_iff n C hR S]
  constructor
  · rintro ⟨hl, hr⟩
    cases hr with
    | refl =>
      exact False.elim (hl ⟨j, hj, rfl, Or.inr hjS⟩)
    | tail hprev hstep =>
      rcases hstep with ⟨j', _, heq, hmem, _⟩
      have hjj : j' = j := by omega
      subst hjj
      rw [h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl ⟨hl, hprev⟩
      · exact Or.inr ⟨hl, hprev⟩
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
    · refine ⟨hl, Relation.ReflTransGen.tail hr ⟨j, hj, rfl, by simp [h2], Or.inr hjS⟩⟩
    · refine ⟨hl, Relation.ReflTransGen.tail hr ⟨j, hj, rfl, by simp [h2], Or.inr hjS⟩⟩

theorem coneS_of_binary (n : Nat) (C : Circuit) (_hR : ReadsBack (n + 2) C) (S : Finset Nat)
    (hS : S ⊆ binaryOf C) (j a b : Nat) (hjS : j ∈ S) (h2 : operandsOf C j = [a, b]) :
    coneS n C S (n + 2 + j) = insert j (coneS n C S a ∪ coneS n C S b) := by
  classical
  have hjb := hS hjS
  simp only [binaryOf, Finset.mem_filter, Finset.mem_range] at hjb
  have hj : j < C.size := hjb.1
  ext j'
  simp only [coneS, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hj'S, hr⟩
    cases Relation.ReflTransGen.cases_tail hr with
    | inl heq =>
      left
      omega
    | inr htail =>
      right
      rcases htail with ⟨_, hprev, hstep⟩
      rcases hstep with ⟨j1, _, heq, hmem, _⟩
      have hj1 : j1 = j := by omega
      subst hj1
      rw [h2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl ⟨hj'S, hprev⟩
      · exact Or.inr ⟨hj'S, hprev⟩
  · rintro (rfl | ⟨hj'S, hr⟩ | ⟨hj'S, hr⟩)
    · exact ⟨hjS, Relation.ReflTransGen.refl⟩
    · exact ⟨hj'S, Relation.ReflTransGen.tail hr ⟨j, hj, rfl, by simp [h2], Or.inr hjS⟩⟩
    · exact ⟨hj'S, Relation.ReflTransGen.tail hr ⟨j, hj, rfl, by simp [h2], Or.inr hjS⟩⟩

theorem leavesS_locality (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (S : Finset Nat) (x y : Fin n → Bool) (v : Nat)
    (h : ∀ w ∈ leavesS n C S v, wireVal n C x w = wireVal n C y w) :
    wireVal n C x v = wireVal n C y v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hl : isLeafS n C S v
    · exact h v ((mem_leavesS_iff n C hR S v v).mpr ⟨hl, Relation.ReflTransGen.refl⟩)
    · unfold isLeafS at hl
      push Not at hl
      rcases hl with ⟨j, hj, rfl, hkind⟩
      have hlen_le := operandsOf_len_le_two C hF j hj
      cases h2 : operandsOf C j with
      | nil =>
        rcases wireVal_operands_nil n C hF hR j hj h2 with ⟨c, hc⟩
        rw [hc x, hc y]
      | cons a tl =>
        cases tl with
        | nil =>
          have ha_mem : a ∈ operandsOf C j := by simp [h2]
          have ha_lt : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj ha_mem
          have hsub : leavesS n C S a ⊆ leavesS n C S (n + 2 + j) :=
            leavesS_mono n C hR S (Relation.ReflTransGen.single ⟨j, hj, rfl, ha_mem, hkind⟩)
          have ha_eq : wireVal n C x a = wireVal n C y a := ih a ha_lt (fun w hw => h w (hsub hw))
          rw [wireVal_operands_singleton n C hF hR j a hj h2 x,
              wireVal_operands_singleton n C hF hR j a hj h2 y, ha_eq]
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have ha_mem : a ∈ operandsOf C j := by simp [h2]
            have hb_mem : b ∈ operandsOf C j := by simp [h2]
            have ha_lt : a < n + 2 + j := operandsOf_mem_lt n C hR j a hj ha_mem
            have hb_lt : b < n + 2 + j := operandsOf_mem_lt n C hR j b hj hb_mem
            have hsuba : leavesS n C S a ⊆ leavesS n C S (n + 2 + j) :=
              leavesS_mono n C hR S (Relation.ReflTransGen.single ⟨j, hj, rfl, ha_mem, hkind⟩)
            have hsubb : leavesS n C S b ⊆ leavesS n C S (n + 2 + j) :=
              leavesS_mono n C hR S (Relation.ReflTransGen.single ⟨j, hj, rfl, hb_mem, hkind⟩)
            have ha_eq : wireVal n C x a = wireVal n C y a := ih a ha_lt (fun w hw => h w (hsuba hw))
            have hb_eq : wireVal n C x b = wireVal n C y b := ih b hb_lt (fun w hw => h w (hsubb hw))
            rcases wireVal_operands_pair n C hF hR j a b hj h2 with ⟨_, heval⟩ | ⟨_, heval⟩
            · rw [heval x, heval y, ha_eq, hb_eq]
            · rw [heval x, heval y, ha_eq, hb_eq]
          | cons c tl3 =>
            simp [h2] at hlen_le

theorem wireVal_const_of_binary_leaf_ge (n : Nat) (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (w : Nat) (hl : isLeafS n C (binaryOf C) w) (hge : n ≤ w) :
    ∃ c : Bool, ∀ x : Fin n → Bool, wireVal n C x w = c := by
  by_cases h1 : w = n
  · rw [h1]
    exact ⟨false, fun x => wireVal_const_false n C x⟩
  · by_cases h2 : w = n + 1
    · rw [h2]
      exact ⟨true, fun x => wireVal_const_true n C x⟩
    · by_cases h3 : w < n + 2 + C.size
      · set j := w - (n + 2)
        have hj : j < C.size := by omega
        have hw : w = n + 2 + j := by omega
        have hlen_le := operandsOf_len_le_two C hF j hj
        have hne1 : (operandsOf C j).length ≠ 1 := fun h => hl ⟨j, hj, hw, Or.inl h⟩
        have hne2 : (operandsOf C j).length ≠ 2 := by
          intro h
          apply hl
          refine ⟨j, hj, hw, Or.inr ?_⟩
          simp only [binaryOf, Finset.mem_filter, Finset.mem_range]
          exact ⟨hj, h⟩
        have h0 : operandsOf C j = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hw]
        exact wireVal_operands_nil n C hF hR j hj h0
      · exact ⟨false, fun x => wireVal_out_of_range n C x w (by omega)⟩

theorem vars_locality (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (x y : Fin n → Bool) (v : Nat) (h : ∀ k ∈ varsOf n C v, x k = y k) :
    wireVal n C x v = wireVal n C y v := by
  apply leavesS_locality n C hF hR (binaryOf C) x y v
  intro w hw
  rw [mem_leavesS_iff n C hR (binaryOf C)] at hw
  by_cases hlt : w < n
  · rw [wireVal_input n C x w hlt, wireVal_input n C y w hlt]
    apply h ⟨w, hlt⟩
    classical
    simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (reachS_binary_iff n C hF w v).mp hw.2
  · rcases wireVal_const_of_binary_leaf_ge n C hF hR w hw.1 (by omega) with ⟨c, hc⟩
    rw [hc x, hc y]

theorem max_gate_in_canonical_W (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (S : Finset Nat) (W : Finset Nat) (hW : ∀ u ∈ W, ¬ isUnaryGate n C u)
    (hG : (W.biUnion (coneS n C S)).Nonempty) :
    let j := (W.biUnion (coneS n C S)).max' hG
    ∀ u ∈ W, j ∈ coneS n C S u → u = n + 2 + j := by
  classical
  intro j u huW hjcu
  have hjmax : ∀ j' ∈ W.biUnion (coneS n C S), j' ≤ j := fun j' hj' => Finset.le_max' _ j' hj'
  simp only [coneS, Finset.mem_filter] at hjcu
  cases Relation.ReflTransGen.cases_tail hjcu.2 with
  | inl heq => exact heq
  | inr htail =>
    exfalso
    rcases htail with ⟨a, hprev, hstep⟩
    rcases hstep with ⟨j', hj', heq, ha, hkind⟩
    have hj'S : j' ∈ S := by
      rcases hkind with h1 | hj'S
      · exact False.elim (hW u huW ⟨j', hj', heq, h1⟩)
      · exact hj'S
    have hlt_a : a < n + 2 + j' := operandsOf_mem_lt n C hR j' a hj' ha
    have hle_j : n + 2 + j ≤ a := reachS_le n C hR S hprev
    have hj'in : j' ∈ W.biUnion (coneS n C S) := by
      rw [Finset.mem_biUnion]
      refine ⟨u, huW, ?_⟩
      simp only [coneS, Finset.mem_filter]
      refine ⟨hj'S, ?_⟩
      rw [heq]
      exact Relation.ReflTransGen.refl
    have hle' := hjmax j' hj'in
    omega

theorem canonical_step_sets (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (S : Finset Nat) (hS : S ⊆ binaryOf C)
    (W : Finset Nat) (hW : ∀ u ∈ W, ¬ isUnaryGate n C u)
    (hG : (W.biUnion (coneS n C S)).Nonempty) :
    let G := W.biUnion (coneS n C S)
    let j := G.max' hG
    ∃ a b : Nat,
      operandsOf C j = [a, b] ∧
      n + 2 + j ∈ W ∧
      let a' := (traceWire n C a).1
      let b' := (traceWire n C b).1
      let W0 := W.erase (n + 2 + j)
      let W' := insert a' (insert b' W0)
      (∀ u ∈ W', ¬ isUnaryGate n C u) ∧
      W'.biUnion (leavesS n C S) = W.biUnion (leavesS n C S) ∧
      W'.biUnion (coneS n C S) = G.erase j := by
  classical
  intro G j
  have hjG : j ∈ G := Finset.max'_mem G hG
  have hjmem : ∃ u ∈ W, j ∈ coneS n C S u := Finset.mem_biUnion.mp hjG
  rcases hjmem with ⟨u0, hu0W, hju0⟩
  have hu0eq : u0 = n + 2 + j := max_gate_in_canonical_W n C hR S W hW hG u0 hu0W hju0
  have hinW : n + 2 + j ∈ W := hu0eq ▸ hu0W
  have hjS : j ∈ S := by
    simp only [coneS, Finset.mem_filter] at hju0
    exact hju0.1
  have hjb : j ∈ binaryOf C := hS hjS
  simp only [binaryOf, Finset.mem_filter, Finset.mem_range] at hjb
  have hjlt : j < C.size := hjb.1
  have hlen2 : (operandsOf C j).length = 2 := hjb.2
  cases hop : operandsOf C j with
  | nil => simp [hop] at hlen2
  | cons a tl =>
    cases tl with
    | nil => simp [hop] at hlen2
    | cons b tl2 =>
      cases tl2 with
      | nil =>
        refine ⟨a, b, rfl, hinW, ?_, ?_, ?_⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_erase] at hu
          rcases hu with rfl | rfl | ⟨_, huW⟩
          · exact traceWire_not_unary n C hR a
          · exact traceWire_not_unary n C hR b
          · exact hW u huW
        · ext w
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨u, rfl | rfl | ⟨_, huW⟩, hw⟩
            · rw [leavesS_traceWire n C hR S a] at hw
              refine ⟨n + 2 + j, hinW, ?_⟩
              rw [leavesS_of_binary n C hR S hS j a b hjS hop]
              exact Finset.mem_union_left _ hw
            · rw [leavesS_traceWire n C hR S b] at hw
              refine ⟨n + 2 + j, hinW, ?_⟩
              rw [leavesS_of_binary n C hR S hS j a b hjS hop]
              exact Finset.mem_union_right _ hw
            · exact ⟨u, huW, hw⟩
          · rintro ⟨u, huW, hw⟩
            by_cases hu : u = n + 2 + j
            · subst hu
              rw [leavesS_of_binary n C hR S hS j a b hjS hop, Finset.mem_union] at hw
              rcases hw with hwa | hwb
              · refine ⟨(traceWire n C a).1, Or.inl rfl, ?_⟩
                rwa [leavesS_traceWire n C hR S a]
              · refine ⟨(traceWire n C b).1, Or.inr (Or.inl rfl), ?_⟩
                rwa [leavesS_traceWire n C hR S b]
            · exact ⟨u, Or.inr (Or.inr ⟨hu, huW⟩), hw⟩
        · have ha_lt : a < n + 2 + j := operandsOf_mem_lt n C hR j a hjlt (by simp [hop])
          have hb_lt : b < n + 2 + j := operandsOf_mem_lt n C hR j b hjlt (by simp [hop])
          ext j'
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨u, rfl | rfl | ⟨hune, huW⟩, hj'u⟩
            · rw [coneS_traceWire n C hR S hS a] at hj'u
              have hle_a : n + 2 + j' ≤ a := by
                simp only [coneS, Finset.mem_filter] at hj'u
                exact reachS_le n C hR S hj'u.2
              refine ⟨by omega, Finset.mem_biUnion.mpr ⟨n + 2 + j, hinW, ?_⟩⟩
              rw [coneS_of_binary n C hR S hS j a b hjS hop]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hj'u)
            · rw [coneS_traceWire n C hR S hS b] at hj'u
              have hle_b : n + 2 + j' ≤ b := by
                simp only [coneS, Finset.mem_filter] at hj'u
                exact reachS_le n C hR S hj'u.2
              refine ⟨by omega, Finset.mem_biUnion.mpr ⟨n + 2 + j, hinW, ?_⟩⟩
              rw [coneS_of_binary n C hR S hS j a b hjS hop]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj'u)
            · refine ⟨?_, Finset.mem_biUnion.mpr ⟨u, huW, hj'u⟩⟩
              intro hjj
              subst hjj
              exact hune (max_gate_in_canonical_W n C hR S W hW hG u huW hj'u)
          · rintro ⟨hj'ne, hj'G⟩
            rcases Finset.mem_biUnion.mp hj'G with ⟨u, huW, hj'u⟩
            by_cases hu : u = n + 2 + j
            · subst hu
              rw [coneS_of_binary n C hR S hS j a b hjS hop] at hj'u
              simp only [Finset.mem_insert, Finset.mem_union] at hj'u
              rcases hj'u with rfl | ha' | hb'
              · exact False.elim (hj'ne rfl)
              · refine ⟨(traceWire n C a).1, Or.inl rfl, ?_⟩
                rwa [coneS_traceWire n C hR S hS a]
              · refine ⟨(traceWire n C b).1, Or.inr (Or.inl rfl), ?_⟩
                rwa [coneS_traceWire n C hR S hS b]
            · exact ⟨u, Or.inr (Or.inr ⟨hu, huW⟩), hj'u⟩
      | cons c tl3 => simp [hop] at hlen2

theorem multi_cut_le_canonical (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (S : Finset Nat) (hS : S ⊆ binaryOf C) :
    ∀ k : Nat, ∀ W : Finset Nat, (∀ u ∈ W, ¬ isUnaryGate n C u) →
      (W.biUnion (coneS n C S)).card = k →
      (W.biUnion (leavesS n C S)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hW hk
    by_cases hG : (W.biUnion (coneS n C S)).Nonempty
    · have hstep := canonical_step_sets n C hR S hS W hW hG
      rcases hstep with ⟨a, b, hop, hinW, hW', hL', hG'⟩
      set G := W.biUnion (coneS n C S)
      set j := G.max' hG
      set a' := (traceWire n C a).1
      set b' := (traceWire n C b).1
      set W0 := W.erase (n + 2 + j)
      set W' := insert a' (insert b' W0)
      have hjG : j ∈ G := Finset.max'_mem G hG
      have hG'card : (W'.biUnion (coneS n C S)).card = k - 1 := by
        rw [hG', Finset.card_erase_of_mem hjG, hk]
      have hkpos : 0 < k := by
        rw [← hk]
        exact Finset.card_pos.mpr hG
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (insert b' W0).card + 1 := Finset.card_insert_le _ _
        have h2 : (insert b' W0).card ≤ W0.card + 1 := Finset.card_insert_le _ _
        have h3 : W0.card + 1 = W.card := Finset.card_erase_add_one hinW
        omega
      have hih := ih (k - 1) (by omega) W' hW' hG'card
      rw [← hL']
      omega
    · have hGe : W.biUnion (coneS n C S) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      have hk0 : k = 0 := by rw [← hk, hGe]; simp
      subst hk0
      have hLeq : W.biUnion (leavesS n C S) = W := by
        ext w
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨u, huW, hwu⟩
          have hlu : isLeafS n C S u := by
            rintro ⟨j, hj, heq, hkind⟩
            rcases hkind with h1 | hjS
            · exact hW u huW ⟨j, hj, heq, h1⟩
            · have hjc : j ∈ W.biUnion (coneS n C S) := by
                rw [Finset.mem_biUnion]
                refine ⟨u, huW, ?_⟩
                simp only [coneS, Finset.mem_filter]
                refine ⟨hjS, ?_⟩
                rw [heq]
                exact Relation.ReflTransGen.refl
              rw [hGe] at hjc
              exact Finset.notMem_empty j hjc
          rw [leavesS_of_leaf n C hR S u hlu, Finset.mem_singleton] at hwu
          subst hwu
          exact huW
        · intro hwW
          have hlw : isLeafS n C S w := by
            rintro ⟨j, hj, heq, hkind⟩
            rcases hkind with h1 | hjS
            · exact hW w hwW ⟨j, hj, heq, h1⟩
            · have hjc : j ∈ W.biUnion (coneS n C S) := by
                rw [Finset.mem_biUnion]
                refine ⟨w, hwW, ?_⟩
                simp only [coneS, Finset.mem_filter]
                refine ⟨hjS, ?_⟩
                rw [heq]
                exact Relation.ReflTransGen.refl
              rw [hGe] at hjc
              exact Finset.notMem_empty j hjc
          refine ⟨w, hwW, ?_⟩
          rw [leavesS_of_leaf n C hR S w hlw]
          exact Finset.mem_singleton_self w
      rw [hLeq]
      omega

theorem single_cut_le (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (S : Finset Nat) (hS : S ⊆ binaryOf C) (v : Nat) :
    (leavesS n C S v).card ≤ 1 + (coneS n C S v).card := by
  set u := (traceWire n C v).1
  have hW : ∀ w ∈ ({u} : Finset Nat), ¬ isUnaryGate n C w := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact traceWire_not_unary n C hR v
  have h := multi_cut_le_canonical n C hR S hS (({u} : Finset Nat).biUnion (coneS n C S)).card
    {u} hW rfl
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at h
  rw [leavesS_traceWire n C hR S v, coneS_traceWire n C hR S hS v] at h
  exact h

theorem tight_cone_disjoint_canonical (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) :
    ∀ k : Nat, ∀ W : Finset Nat, (∀ u ∈ W, ¬ isUnaryGate n C u) →
      (W.biUnion (coneS n C (binaryOf C))).card = k →
      (W.biUnion (leavesS n C (binaryOf C))).card = W.card + k →
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v →
        Disjoint (leavesS n C (binaryOf C) u) (leavesS n C (binaryOf C) v)) ∧
      (∀ j ∈ W.biUnion (coneS n C (binaryOf C)), ∀ a b : Nat, operandsOf C j = [a, b] →
        Disjoint (leavesS n C (binaryOf C) a) (leavesS n C (binaryOf C) b)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hW hk htight
    set S := binaryOf C
    have hS : S ⊆ binaryOf C := Finset.Subset.refl _
    by_cases hG : (W.biUnion (coneS n C S)).Nonempty
    · have hstep := canonical_step_sets n C hR S hS W hW hG
      rcases hstep with ⟨a, b, hop, hinW, hW', hL', hG'⟩
      set G := W.biUnion (coneS n C S)
      set j := G.max' hG
      set a' := (traceWire n C a).1
      set b' := (traceWire n C b).1
      set W0 := W.erase (n + 2 + j)
      set W' := insert a' (insert b' W0)
      have hjG : j ∈ G := Finset.max'_mem G hG
      have hjS : j ∈ S := by
        rcases Finset.mem_biUnion.mp hjG with ⟨u, _, hju⟩
        simp only [coneS, Finset.mem_filter] at hju
        exact hju.1
      have hG'card : (W'.biUnion (coneS n C S)).card = k - 1 := by
        rw [hG', Finset.card_erase_of_mem hjG, hk]
      have hkpos : 0 < k := by
        rw [← hk]
        exact Finset.card_pos.mpr hG
      have hW0card : W0.card + 1 = W.card := Finset.card_erase_add_one hinW
      have hle_W' : (W'.biUnion (leavesS n C S)).card ≤ W'.card + (k - 1) :=
        multi_cut_le_canonical n C hR S hS (k - 1) W' hW' hG'card
      have hW'le : W'.card ≤ W0.card + 2 := by
        have h1 : W'.card ≤ (insert b' W0).card + 1 := Finset.card_insert_le _ _
        have h2 : (insert b' W0).card ≤ W0.card + 1 := Finset.card_insert_le _ _
        omega
      have hW'eq : W'.card = W0.card + 2 := by
        rw [hL', htight] at hle_W'
        omega
      have htight' : (W'.biUnion (leavesS n C S)).card = W'.card + (k - 1) := by
        rw [hL', htight]
        omega
      have hb'not : b' ∉ W0 := by
        intro hmem
        have h1 : insert b' W0 = W0 := Finset.insert_eq_of_mem hmem
        have h2 : W'.card ≤ W0.card + 1 := by
          change (insert a' (insert b' W0)).card ≤ W0.card + 1
          rw [h1]
          exact Finset.card_insert_le _ _
        omega
      have ha'not : a' ∉ insert b' W0 := by
        intro hmem
        have h1 : W' = insert b' W0 := Finset.insert_eq_of_mem hmem
        have h2 : W'.card ≤ W0.card + 1 := by
          rw [h1]
          exact Finset.card_insert_le _ _
        omega
      have hab_ne : a' ≠ b' := fun heq => ha'not (heq ▸ Finset.mem_insert_self b' W0)
      have ha'notW0 : a' ∉ W0 := fun hmem => ha'not (Finset.mem_insert_of_mem hmem)
      rcases ih (k - 1) (by omega) W' hW' hG'card htight' with ⟨hdisjW', hdisjG'⟩
      have ha'in : a' ∈ W' := Finset.mem_insert_self _ _
      have hb'in : b' ∈ W' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hdisj_ab : Disjoint (leavesS n C S a) (leavesS n C S b) := by
        have h := hdisjW' a' ha'in b' hb'in hab_ne
        rwa [leavesS_traceWire n C hR S a, leavesS_traceWire n C hR S b] at h
      constructor
      · intro u huW v hvW huv
        by_cases hu : u = n + 2 + j
        · subst hu
          have hvW0 : v ∈ W0 := Finset.mem_erase.mpr ⟨huv.symm, hvW⟩
          have hvW' : v ∈ W' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvW0)
          have ha'v : a' ≠ v := fun heq => ha'notW0 (heq ▸ hvW0)
          have hb'v : b' ≠ v := fun heq => hb'not (heq ▸ hvW0)
          rw [leavesS_of_binary n C hR S hS j a b hjS hop, Finset.disjoint_union_left]
          constructor
          · have h := hdisjW' a' ha'in v hvW' ha'v
            rwa [leavesS_traceWire n C hR S a] at h
          · have h := hdisjW' b' hb'in v hvW' hb'v
            rwa [leavesS_traceWire n C hR S b] at h
        · by_cases hv : v = n + 2 + j
          · subst hv
            have huW0 : u ∈ W0 := Finset.mem_erase.mpr ⟨hu, huW⟩
            have huW' : u ∈ W' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huW0)
            have ha'u : a' ≠ u := fun heq => ha'notW0 (heq ▸ huW0)
            have hb'u : b' ≠ u := fun heq => hb'not (heq ▸ huW0)
            rw [leavesS_of_binary n C hR S hS j a b hjS hop, Finset.disjoint_union_right]
            constructor
            · have h := hdisjW' u huW' a' ha'in ha'u.symm
              rwa [leavesS_traceWire n C hR S a] at h
            · have h := hdisjW' u huW' b' hb'in hb'u.symm
              rwa [leavesS_traceWire n C hR S b] at h
          · have huW' : u ∈ W' :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu, huW⟩))
            have hvW' : v ∈ W' :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv, hvW⟩))
            exact hdisjW' u huW' v hvW' huv
      · intro j' hj'G a1 b1 hop1
        by_cases hjj : j' = j
        · subst hjj
          rw [hop] at hop1
          simp only [List.cons.injEq, and_true] at hop1
          rcases hop1 with ⟨rfl, rfl⟩
          exact hdisj_ab
        · have hj'G' : j' ∈ W'.biUnion (coneS n C S) := by
            rw [hG']
            exact Finset.mem_erase.mpr ⟨hjj, hj'G⟩
          exact hdisjG' j' hj'G' a1 b1 hop1
    · have hGe : W.biUnion (coneS n C S) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      constructor
      · intro u huW v hvW huv
        have hlu : isLeafS n C S u := by
          rintro ⟨j, hj, heq, hkind⟩
          rcases hkind with h1 | hjS
          · exact hW u huW ⟨j, hj, heq, h1⟩
          · have hjc : j ∈ W.biUnion (coneS n C S) := by
              rw [Finset.mem_biUnion]
              refine ⟨u, huW, ?_⟩
              simp only [coneS, Finset.mem_filter]
              refine ⟨hjS, ?_⟩
              rw [heq]
              exact Relation.ReflTransGen.refl
            rw [hGe] at hjc
            exact Finset.notMem_empty j hjc
        have hlv : isLeafS n C S v := by
          rintro ⟨j, hj, heq, hkind⟩
          rcases hkind with h1 | hjS
          · exact hW v hvW ⟨j, hj, heq, h1⟩
          · have hjc : j ∈ W.biUnion (coneS n C S) := by
              rw [Finset.mem_biUnion]
              refine ⟨v, hvW, ?_⟩
              simp only [coneS, Finset.mem_filter]
              refine ⟨hjS, ?_⟩
              rw [heq]
              exact Relation.ReflTransGen.refl
            rw [hGe] at hjc
            exact Finset.notMem_empty j hjc
        rw [leavesS_of_leaf n C hR S u hlu, leavesS_of_leaf n C hR S v hlv]
        exact Finset.disjoint_singleton.mpr huv
      · intro j hjG
        rw [hGe] at hjG
        exact False.elim (Finset.notMem_empty j hjG)

def IsTreeCone (n : Nat) (C : Circuit) (v : Nat) : Prop :=
  (∀ w ∈ leavesS n C (binaryOf C) v, w < n) ∧
  (∀ j ∈ coneOf n C v, ∀ a b : Nat, operandsOf C j = [a, b] →
    Disjoint (leavesS n C (binaryOf C) a) (leavesS n C (binaryOf C) b))

theorem isTreeCone_of_ancestor (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    {w v : Nat} (ht : IsTreeCone n C v) (hanc : ancestorOf n C w v) : IsTreeCone n C w := by
  have hreach : reachS n C (binaryOf C) w v := (reachS_binary_iff n C hF w v).mpr hanc
  refine ⟨?_, ?_⟩
  · intro u hu
    exact ht.1 u (leavesS_mono n C hR (binaryOf C) hreach hu)
  · intro j hj a b hop
    have hjv : j ∈ coneOf n C v := by
      rw [← coneS_binary_eq n C hF v]
      rw [← coneS_binary_eq n C hF w] at hj
      exact coneS_mono n C (binaryOf C) hreach hj
    exact ht.2 j hjv a b hop

theorem isTreeCone_of_tight (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (v : Nat) (hn : 1 ≤ n) (hvars : varsOf n C v = Finset.univ)
    (hcard : (coneOf n C v).card ≤ n - 1) : IsTreeCone n C v := by
  have hrange_sub : Finset.range n ⊆ leavesS n C (binaryOf C) v := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    rw [mem_leavesS_iff n C hR (binaryOf C)]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, _, heq, _⟩
      omega
    · rw [reachS_binary_iff n C hF]
      have hmem : (⟨k, hklt⟩ : Fin n) ∈ varsOf n C v := by
        rw [hvars]
        exact Finset.mem_univ _
      classical
      simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
  have hcut := single_cut_le n C hR (binaryOf C) (Finset.Subset.refl _) v
  rw [coneS_binary_eq n C hF v] at hcut
  have hle_n : n ≤ (leavesS n C (binaryOf C) v).card := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (leavesS n C (binaryOf C) v).card := Finset.card_le_card hrange_sub
  have hLcard : (leavesS n C (binaryOf C) v).card = n := by omega
  have hCcard : (coneOf n C v).card = n - 1 := by omega
  have hLeq : leavesS n C (binaryOf C) v = Finset.range n :=
    (Finset.eq_of_subset_of_card_le hrange_sub (by rw [hLcard, Finset.card_range])).symm
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hLeq, Finset.mem_range] at hw
    exact hw
  · set u := (traceWire n C v).1
    have hW : ∀ x ∈ ({u} : Finset Nat), ¬ isUnaryGate n C x := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact traceWire_not_unary n C hR v
    have htight : (({u} : Finset Nat).biUnion (leavesS n C (binaryOf C))).card =
        ({u} : Finset Nat).card + (({u} : Finset Nat).biUnion (coneS n C (binaryOf C))).card := by
      simp only [Finset.singleton_biUnion, Finset.card_singleton]
      rw [leavesS_traceWire n C hR (binaryOf C) v,
          coneS_traceWire n C hR (binaryOf C) (Finset.Subset.refl _) v,
          coneS_binary_eq n C hF v]
      omega
    have hdisj := (tight_cone_disjoint_canonical n C hR _ {u} hW rfl htight).2
    intro j hj a b hop
    apply hdisj j _ a b hop
    simp only [Finset.singleton_biUnion]
    rw [coneS_traceWire n C hR (binaryOf C) (Finset.Subset.refl _) v, coneS_binary_eq n C hF v]
    exact hj

theorem disjoint_vars_of_disjoint_leaves (n : Nat) (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (a b : Nat)
    (h : Disjoint (leavesS n C (binaryOf C) a) (leavesS n C (binaryOf C) b)) :
    Disjoint (varsOf n C a) (varsOf n C b) := by
  classical
  rw [Finset.disjoint_left] at h ⊢
  intro k hka hkb
  simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hka hkb
  have hlk : isLeafS n C (binaryOf C) k.val := by
    rintro ⟨j, _, heq, _⟩
    have := k.isLt
    omega
  have ha : k.val ∈ leavesS n C (binaryOf C) a :=
    (mem_leavesS_iff n C hR (binaryOf C) k.val a).mpr ⟨hlk, (reachS_binary_iff n C hF _ _).mpr hka⟩
  have hb : k.val ∈ leavesS n C (binaryOf C) b :=
    (mem_leavesS_iff n C hR (binaryOf C) k.val b).mpr ⟨hlk, (reachS_binary_iff n C hF _ _).mpr hkb⟩
  exact h ha hb

theorem tree_surjective (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (v : Nat) (ht : IsTreeCone n C v) (t : Bool) :
    ∃ x : Fin n → Bool, wireVal n C x v = t := by
  induction v using Nat.strong_induction_on generalizing t with
  | ind v ih =>
    set u := (traceWire n C v).1
    set sv := (traceWire n C v).2
    have hnu : ¬ isUnaryGate n C u := traceWire_not_unary n C hR v
    have htu : IsTreeCone n C u := isTreeCone_of_ancestor n C hF hR ht (traceWire_ancestor n C hR v)
    suffices hsu : ∃ x : Fin n → Bool, wireVal n C x u = Bool.xor t sv by
      rcases hsu with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [traceWire_val n C hF hR x v]
      change Bool.xor (wireVal n C x u) sv = t
      rw [hx]
      cases t <;> cases sv <;> rfl
    set tu := Bool.xor t sv
    by_cases hl : isLeafS n C (binaryOf C) u
    · have hu_mem : u ∈ leavesS n C (binaryOf C) u :=
        (mem_leavesS_iff n C hR (binaryOf C) u u).mpr ⟨hl, Relation.ReflTransGen.refl⟩
      have hult : u < n := htu.1 u hu_mem
      refine ⟨fun _ => tu, ?_⟩
      rw [wireVal_input n C _ u hult]
    · unfold isLeafS at hl
      push Not at hl
      rcases hl with ⟨j, hj, hueq, hkind⟩
      have hjb : j ∈ binaryOf C := by
        rcases hkind with h1 | hjb
        · exact False.elim (hnu ⟨j, hj, hueq, h1⟩)
        · exact hjb
      have hlen2 : (operandsOf C j).length = 2 := by
        simp only [binaryOf, Finset.mem_filter] at hjb
        exact hjb.2
      cases hop : operandsOf C j with
      | nil => simp [hop] at hlen2
      | cons a tl =>
        cases tl with
        | nil => simp [hop] at hlen2
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have ha_mem : a ∈ operandsOf C j := by simp [hop]
            have hb_mem : b ∈ operandsOf C j := by simp [hop]
            have hule : u ≤ v := ancestorOf_le n C hR (traceWire_ancestor n C hR v)
            have ha_lt : a < v := by
              have := operandsOf_mem_lt n C hR j a hj ha_mem
              omega
            have hb_lt : b < v := by
              have := operandsOf_mem_lt n C hR j b hj hb_mem
              omega
            have hta : IsTreeCone n C a :=
              isTreeCone_of_ancestor n C hF hR htu
                (Relation.ReflTransGen.single ⟨j, hj, hueq, ha_mem⟩)
            have htb : IsTreeCone n C b :=
              isTreeCone_of_ancestor n C hF hR htu
                (Relation.ReflTransGen.single ⟨j, hj, hueq, hb_mem⟩)
            have hjc : j ∈ coneOf n C u := by
              classical
              simp only [coneOf, Finset.mem_filter]
              refine ⟨hjb, ?_⟩
              rw [← hueq]
              exact Relation.ReflTransGen.refl
            have hdisj : Disjoint (varsOf n C a) (varsOf n C b) :=
              disjoint_vars_of_disjoint_leaves n C hF hR a b (htu.2 j hjc a b hop)
            rcases ih a ha_lt hta tu with ⟨xa, hxa⟩
            rcases ih b hb_lt htb tu with ⟨xb, hxb⟩
            classical
            set x : Fin n → Bool := fun k => if k ∈ varsOf n C a then xa k else xb k
            have hx_a : wireVal n C x a = tu := by
              rw [← hxa]
              apply vars_locality n C hF hR x xa a
              intro k hk
              simp [x, hk]
            have hx_b : wireVal n C x b = tu := by
              rw [← hxb]
              apply vars_locality n C hF hR x xb b
              intro k hk
              have hnot : k ∉ varsOf n C a := Finset.disjoint_right.mp hdisj hk
              simp [x, hnot]
            refine ⟨x, ?_⟩
            rw [hueq]
            rcases wireVal_operands_pair n C hF hR j a b hj hop with ⟨_, hev⟩ | ⟨_, hev⟩
            · rw [hev x, hx_a, hx_b]
              cases tu <;> rfl
            · rw [hev x, hx_a, hx_b]
              cases tu <;> rfl
          | cons c tl3 => simp [hop] at hlen2

theorem tree_sensitize (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (v w : Nat) (ht : IsTreeCone n C v) (hanc : ancestorOf n C w v) :
    ∃ (fix : Fin n → Bool) (s : Bool), ∀ x : Fin n → Bool,
      wireVal n C (fun k => if k ∈ varsOf n C w then x k else fix k) v =
        Bool.xor (wireVal n C x w) s := by
  classical
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    set u := (traceWire n C v).1
    set sv := (traceWire n C v).2
    by_cases hsame : (traceWire n C w).1 = u
    · refine ⟨fun _ => false, Bool.xor (traceWire n C w).2 sv, fun x => ?_⟩
      have hveq : varsOf n C w = varsOf n C v := by
        rw [← varsOf_traceWire n C hR w, ← varsOf_traceWire n C hR v, hsame]
      have hloc : wireVal n C (fun k => if k ∈ varsOf n C w then x k else false) v =
          wireVal n C x v := by
        apply vars_locality n C hF hR _ x v
        intro k hk
        rw [← hveq] at hk
        simp [hk]
      rw [hloc, traceWire_val n C hF hR x v, traceWire_val n C hF hR x w]
      change Bool.xor (wireVal n C x u) sv = Bool.xor (Bool.xor (wireVal n C x (traceWire n C w).1) (traceWire n C w).2) (Bool.xor (traceWire n C w).2 sv)
      rw [hsame]
      cases wireVal n C x u <;> cases (traceWire n C w).2 <;> cases sv <;> rfl
    · have hwu : ancestorOf n C w u := by
        by_contra hnot
        exact hsame (traceWire_between n C hR w v hanc hnot)
      have hwne : w ≠ u := by
        intro heq
        subst heq
        apply hsame
        rw [traceWire_of_not_unary n C u (traceWire_not_unary n C hR v)]
      have hnu : ¬ isUnaryGate n C u := traceWire_not_unary n C hR v
      have htu : IsTreeCone n C u :=
        isTreeCone_of_ancestor n C hF hR ht (traceWire_ancestor n C hR v)
      cases Relation.ReflTransGen.cases_tail hwu with
      | inl heq => exact False.elim (hwne heq.symm)
      | inr htail =>
        rcases htail with ⟨c, hprev, hstep⟩
        rcases hstep with ⟨j, hj, hueq, hcmem⟩
        have hlen_le := operandsOf_len_le_two C hF j hj
        have hpos : 0 < (operandsOf C j).length := List.length_pos_of_mem hcmem
        have hne1 : (operandsOf C j).length ≠ 1 := fun h1 => hnu ⟨j, hj, hueq, h1⟩
        have hlen2 : (operandsOf C j).length = 2 := by omega
        have hjb : j ∈ binaryOf C := by
          simp only [binaryOf, Finset.mem_filter, Finset.mem_range]
          exact ⟨hj, hlen2⟩
        cases hop : operandsOf C j with
        | nil => simp [hop] at hlen2
        | cons a tl =>
          cases tl with
          | nil => simp [hop] at hlen2
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              have ha_mem : a ∈ operandsOf C j := by simp [hop]
              have hb_mem : b ∈ operandsOf C j := by simp [hop]
              have hule : u ≤ v := ancestorOf_le n C hR (traceWire_ancestor n C hR v)
              have ha_lt : a < v := by
                have := operandsOf_mem_lt n C hR j a hj ha_mem
                omega
              have hb_lt : b < v := by
                have := operandsOf_mem_lt n C hR j b hj hb_mem
                omega
              have hta : IsTreeCone n C a :=
                isTreeCone_of_ancestor n C hF hR htu
                  (Relation.ReflTransGen.single ⟨j, hj, hueq, ha_mem⟩)
              have htb : IsTreeCone n C b :=
                isTreeCone_of_ancestor n C hF hR htu
                  (Relation.ReflTransGen.single ⟨j, hj, hueq, hb_mem⟩)
              have hjc : j ∈ coneOf n C u := by
                simp only [coneOf, Finset.mem_filter]
                refine ⟨hjb, ?_⟩
                rw [← hueq]
                exact Relation.ReflTransGen.refl
              have hdisj : Disjoint (varsOf n C a) (varsOf n C b) :=
                disjoint_vars_of_disjoint_leaves n C hF hR a b (htu.2 j hjc a b hop)
              rw [hop] at hcmem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
              rcases hcmem with hca | hcb
              · subst c
                rcases ih a ha_lt hta hprev with ⟨fixa, sa, hfa⟩
                have hwa_sub : varsOf n C w ⊆ varsOf n C a := by
                  intro k hk
                  simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                  exact Relation.ReflTransGen.trans hk hprev
                rcases wireVal_operands_pair n C hF hR j a b hj hop with ⟨_, hev⟩ | ⟨_, hev⟩
                · rcases tree_surjective n C hF hR b htb true with ⟨yb, hyb⟩
                  refine ⟨fun k => if k ∈ varsOf n C a then fixa k else yb k, Bool.xor sa sv, fun x => ?_⟩
                  set y : Fin n → Bool :=
                    fun k => if k ∈ varsOf n C w then x k else if k ∈ varsOf n C a then fixa k else yb k
                  have hya : wireVal n C y a = Bool.xor (wireVal n C x w) sa := by
                    rw [← hfa x]
                    apply vars_locality n C hF hR y _ a
                    intro k hk
                    by_cases hkw : k ∈ varsOf n C w <;> simp [y, hkw, hk]
                  have hyb' : wireVal n C y b = true := by
                    rw [← hyb]
                    apply vars_locality n C hF hR y yb b
                    intro k hk
                    have hna : k ∉ varsOf n C a := Finset.disjoint_right.mp hdisj hk
                    have hnw : k ∉ varsOf n C w := fun h => hna (hwa_sub h)
                    simp [y, hna, hnw]
                  rw [traceWire_val n C hF hR y v]
                  change Bool.xor (wireVal n C y u) sv = _
                  rw [hueq, hev y, hya, hyb']
                  simp
                · rcases tree_surjective n C hF hR b htb false with ⟨yb, hyb⟩
                  refine ⟨fun k => if k ∈ varsOf n C a then fixa k else yb k, Bool.xor sa sv, fun x => ?_⟩
                  set y : Fin n → Bool :=
                    fun k => if k ∈ varsOf n C w then x k else if k ∈ varsOf n C a then fixa k else yb k
                  have hya : wireVal n C y a = Bool.xor (wireVal n C x w) sa := by
                    rw [← hfa x]
                    apply vars_locality n C hF hR y _ a
                    intro k hk
                    by_cases hkw : k ∈ varsOf n C w <;> simp [y, hkw, hk]
                  have hyb' : wireVal n C y b = false := by
                    rw [← hyb]
                    apply vars_locality n C hF hR y yb b
                    intro k hk
                    have hna : k ∉ varsOf n C a := Finset.disjoint_right.mp hdisj hk
                    have hnw : k ∉ varsOf n C w := fun h => hna (hwa_sub h)
                    simp [y, hna, hnw]
                  rw [traceWire_val n C hF hR y v]
                  change Bool.xor (wireVal n C y u) sv = _
                  rw [hueq, hev y, hya, hyb']
                  simp
              · subst c
                rcases ih b hb_lt htb hprev with ⟨fixb, sb, hfb⟩
                have hwb_sub : varsOf n C w ⊆ varsOf n C b := by
                  intro k hk
                  simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                  exact Relation.ReflTransGen.trans hk hprev
                rcases wireVal_operands_pair n C hF hR j a b hj hop with ⟨_, hev⟩ | ⟨_, hev⟩
                · rcases tree_surjective n C hF hR a hta true with ⟨ya, hya⟩
                  refine ⟨fun k => if k ∈ varsOf n C b then fixb k else ya k, Bool.xor sb sv, fun x => ?_⟩
                  set y : Fin n → Bool :=
                    fun k => if k ∈ varsOf n C w then x k else if k ∈ varsOf n C b then fixb k else ya k
                  have hyb : wireVal n C y b = Bool.xor (wireVal n C x w) sb := by
                    rw [← hfb x]
                    apply vars_locality n C hF hR y _ b
                    intro k hk
                    by_cases hkw : k ∈ varsOf n C w <;> simp [y, hkw, hk]
                  have hya' : wireVal n C y a = true := by
                    rw [← hya]
                    apply vars_locality n C hF hR y ya a
                    intro k hk
                    have hnb : k ∉ varsOf n C b := Finset.disjoint_left.mp hdisj hk
                    have hnw : k ∉ varsOf n C w := fun h => hnb (hwb_sub h)
                    simp [y, hnb, hnw]
                  rw [traceWire_val n C hF hR y v]
                  change Bool.xor (wireVal n C y u) sv = _
                  rw [hueq, hev y, hya', hyb]
                  simp
                · rcases tree_surjective n C hF hR a hta false with ⟨ya, hya⟩
                  refine ⟨fun k => if k ∈ varsOf n C b then fixb k else ya k, Bool.xor sb sv, fun x => ?_⟩
                  set y : Fin n → Bool :=
                    fun k => if k ∈ varsOf n C w then x k else if k ∈ varsOf n C b then fixb k else ya k
                  have hyb : wireVal n C y b = Bool.xor (wireVal n C x w) sb := by
                    rw [← hfb x]
                    apply vars_locality n C hF hR y _ b
                    intro k hk
                    by_cases hkw : k ∈ varsOf n C w <;> simp [y, hkw, hk]
                  have hya' : wireVal n C y a = false := by
                    rw [← hya]
                    apply vars_locality n C hF hR y ya a
                    intro k hk
                    have hnb : k ∉ varsOf n C b := Finset.disjoint_left.mp hdisj hk
                    have hnw : k ∉ varsOf n C w := fun h => hnb (hwb_sub h)
                    simp [y, hnb, hnw]
                  rw [traceWire_val n C hF hR y v]
                  change Bool.xor (wireVal n C y u) sv = _
                  rw [hueq, hev y, hya', hyb]
                  simp
            | cons c tl3 => simp [hop] at hlen2

def Ffun (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.ofFn x).all id

noncomputable def Gfun (n m : Nat) (owner : Fin n → Fin m) (x : Fin n → Bool) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  decide (∃ i : Fin m, ∀ j : Fin n, owner j = i → x j = true)

theorem Ffun_eq_true_iff (n : Nat) (x : Fin n → Bool) :
    Ffun n x = true ↔ ∀ j : Fin n, x j = true := by
  unfold Ffun
  simp [List.all_eq_true, List.mem_ofFn]

theorem Gfun_eq_true_iff (n m : Nat) (owner : Fin n → Fin m) (x : Fin n → Bool) :
    Gfun n m owner x = true ↔ ∃ i : Fin m, ∀ j : Fin n, owner j = i → x j = true := by
  unfold Gfun
  simp

theorem Ffun_ones (n : Nat) : Ffun n (fun _ => true) = true := by
  rw [Ffun_eq_true_iff]
  intro _
  rfl

theorem Ffun_hole (n : Nat) (k : Fin n) : Ffun n (fun j => decide (j ≠ k)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Ffun_eq_true_iff] at h
  have hk := h k
  simp at hk

theorem Ffun_zeros (n : Nat) (hn : 1 ≤ n) : Ffun n (fun _ => false) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Ffun_eq_true_iff] at h
  have h0 := h ⟨0, by omega⟩
  cases h0

theorem Gfun_zeros (n m : Nat) (owner : Fin n → Fin m) (hsurj : Function.Surjective owner) :
    Gfun n m owner (fun _ => false) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Gfun_eq_true_iff] at h
  rcases h with ⟨i, hi⟩
  rcases hsurj i with ⟨k, hk⟩
  have h1 := hi k hk
  cases h1

theorem Gfun_block (n m : Nat) (owner : Fin n → Fin m) (i : Fin m) :
    Gfun n m owner (fun j => decide (owner j = i)) = true := by
  rw [Gfun_eq_true_iff]
  refine ⟨i, fun j hj => ?_⟩
  simp [hj]

theorem Gfun_block_hole (n m : Nat) (owner : Fin n → Fin m) (hsurj : Function.Surjective owner)
    (k : Fin n) :
    Gfun n m owner (fun j => decide (owner j = owner k ∧ j ≠ k)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Gfun_eq_true_iff] at h
  rcases h with ⟨i, hi⟩
  by_cases hik : i = owner k
  · have h1 := hi k hik.symm
    simp at h1
  · rcases hsurj i with ⟨k', hk'⟩
    have h1 := hi k' hk'
    simp [hk', hik] at h1

theorem Gfun_mono (n m : Nat) (owner : Fin n → Fin m) {x y : Fin n → Bool}
    (hle : ∀ k, x k ≤ y k) : Gfun n m owner x ≤ Gfun n m owner y := by
  cases hx : Gfun n m owner x with
  | false => simp
  | true =>
    have hy : Gfun n m owner y = true := by
      rw [Gfun_eq_true_iff] at hx ⊢
      rcases hx with ⟨i, hi⟩
      refine ⟨i, fun j hj => ?_⟩
      have h1 := hi j hj
      have h2 := hle j
      rw [h1] at h2
      cases hyj : y j with
      | true => rfl
      | false => rw [hyj] at h2; exact h2 rfl
    simp [hy]

theorem m_le_n_of_surj (n m : Nat) (owner : Fin n → Fin m) (hsurj : Function.Surjective owner) :
    m ≤ n := by
  have h := Fintype.card_le_of_surjective owner hsurj
  simpa using h

theorem vars_full_f (n : Nat) (C : Circuit) (f : Nat) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcomp : ∀ x : Fin n → Bool, wireVal n C x f = Ffun n x) :
    varsOf n C f = Finset.univ := by
  ext k
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot
  have heq : wireVal n C (fun _ => true) f = wireVal n C (fun j => decide (j ≠ k)) f := by
    apply vars_locality n C hF hR _ _ f
    intro j hj
    have hjk : j ≠ k := fun h => hnot (h ▸ hj)
    simp [hjk]
  rw [hcomp, hcomp, Ffun_ones, Ffun_hole] at heq
  cases heq

theorem vars_full_g (n m : Nat) (owner : Fin n → Fin m) (hsurj : Function.Surjective owner)
    (C : Circuit) (g : Nat) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcomp : ∀ x : Fin n → Bool, wireVal n C x g = Gfun n m owner x) :
    varsOf n C g = Finset.univ := by
  ext k
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot
  have heq : wireVal n C (fun j => decide (owner j = owner k)) g =
      wireVal n C (fun j => decide (owner j = owner k ∧ j ≠ k)) g := by
    apply vars_locality n C hF hR _ _ g
    intro j hj
    have hjk : j ≠ k := fun h => hnot (h ▸ hj)
    simp [hjk]
  rw [hcomp, hcomp, Gfun_block, Gfun_block_hole n m owner hsurj k] at heq
  cases heq

theorem cone_ge_n_sub_one (n : Nat) (C : Circuit) (v : Nat) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (hvars : varsOf n C v = Finset.univ) :
    n - 1 ≤ (coneOf n C v).card := by
  have hrange_sub : Finset.range n ⊆ leavesS n C (binaryOf C) v := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    rw [mem_leavesS_iff n C hR (binaryOf C)]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, _, heq, _⟩
      omega
    · rw [reachS_binary_iff n C hF]
      have hmem : (⟨k, hklt⟩ : Fin n) ∈ varsOf n C v := by
        rw [hvars]
        exact Finset.mem_univ _
      classical
      simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
  have hcut := single_cut_le n C hR (binaryOf C) (Finset.Subset.refl _) v
  rw [coneS_binary_eq n C hF v] at hcut
  have hle : n ≤ (leavesS n C (binaryOf C) v).card := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (leavesS n C (binaryOf C) v).card := Finset.card_le_card hrange_sub
  omega

theorem leaf_of_sdiff_is_ancestor_or_const (n : Nat) (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n + 2) C) (v1 v2 w : Nat)
    (hvars1 : varsOf n C v1 = Finset.univ)
    (hw : w ∈ leavesS n C (coneOf n C v2 \ coneOf n C v1) v2) :
    ancestorOf n C w v1 ∨ ∃ c : Bool, ∀ x : Fin n → Bool, wireVal n C x w = c := by
  classical
  set S := coneOf n C v2 \ coneOf n C v1
  rw [mem_leavesS_iff n C hR S] at hw
  rcases hw with ⟨hl, hr⟩
  by_cases hlt : w < n
  · left
    have hmem : (⟨w, hlt⟩ : Fin n) ∈ varsOf n C v1 := by
      rw [hvars1]
      exact Finset.mem_univ _
    simp only [varsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · by_cases hbin : ∃ j ∈ binaryOf C, w = n + 2 + j
    · rcases hbin with ⟨j, hjb, rfl⟩
      left
      have hjv2 : j ∈ coneOf n C v2 := by
        simp only [coneOf, Finset.mem_filter]
        exact ⟨hjb, reachS_imp_ancestor n C S hr⟩
      have hnotS : j ∉ S := by
        intro hjS
        have hjlt : j < C.size := by
          simp only [binaryOf, Finset.mem_filter, Finset.mem_range] at hjb
          exact hjb.1
        exact hl ⟨j, hjlt, rfl, Or.inr hjS⟩
      have hjv1 : j ∈ coneOf n C v1 := by
        by_contra h1
        exact hnotS (Finset.mem_sdiff.mpr ⟨hjv2, h1⟩)
      simp only [coneOf, Finset.mem_filter] at hjv1
      exact hjv1.2
    · right
      apply wireVal_const_of_binary_leaf_ge n C hF hR w _ (by omega)
      rintro ⟨j, hj, heq, hkind⟩
      rcases hkind with h1 | hjb
      · exact hl ⟨j, hj, heq, Or.inl h1⟩
      · exact hbin ⟨j, hjb, heq⟩

theorem bound_of_left_tight (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Nat)
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g = Gfun n m owner x)
    (hleft : (coneOf n C f).card ≤ n - 1) :
    m - 1 ≤ (coneOf n C g \ coneOf n C f).card ∧ n + m - 2 + notCount C ≤ C.size := by
  classical
  have hmn : m ≤ n := m_le_n_of_surj n m owner hsurj
  have hvarsf : varsOf n C f = Finset.univ := vars_full_f n C f hF hR hcf
  have htreef : IsTreeCone n C f := isTreeCone_of_tight n C hF hR f (by omega) hvarsf hleft
  set S := coneOf n C g \ coneOf n C f
  have hSsub : S ⊆ binaryOf C := by
    intro j hj
    have hjg : j ∈ coneOf n C g := (Finset.mem_sdiff.mp hj).1
    simp only [coneOf, Finset.mem_filter] at hjg
    exact hjg.1
  have hex : ∀ i : Fin m, ∃ w ∈ leavesS n C S g,
      wireVal n C (fun j => decide (owner j = i)) w ≠ wireVal n C (fun _ => false) w := by
    intro i
    by_contra hnone
    push Not at hnone
    have heq : wireVal n C (fun j => decide (owner j = i)) g =
        wireVal n C (fun _ => false) g :=
      leavesS_locality n C hF hR S _ _ g hnone
    rw [hcg, hcg, Gfun_block, Gfun_zeros n m owner hsurj] at heq
    cases heq
  choose w hwmem hwne using hex
  have hinj : Function.Injective w := by
    intro i1 i2 heq
    set u := w i1
    have hmem1 : u ∈ leavesS n C S g := hwmem i1
    have hne1 : wireVal n C (fun j => decide (owner j = i1)) u ≠
        wireVal n C (fun _ => false) u := hwne i1
    have hne2 : wireVal n C (fun j => decide (owner j = i2)) u ≠
        wireVal n C (fun _ => false) u := heq ▸ hwne i2
    have hanc : ancestorOf n C u f := by
      rcases leaf_of_sdiff_is_ancestor_or_const n C hF hR f g u hvarsf hmem1 with h1 | ⟨c, hc⟩
      · exact h1
      · exfalso
        rw [hc, hc] at hne1
        exact hne1 rfl
    have hvars_ne : (varsOf n C u).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne1
      apply vars_locality n C hF hR _ _ u
      intro k hk
      rw [hempty] at hk
      exact False.elim (Finset.notMem_empty k hk)
    rcases tree_sensitize n C hF hR f u htreef hanc with ⟨fix, s, hsens⟩
    have hf0 : Ffun n (fun k => if k ∈ varsOf n C u then false else fix k) = false := by
      apply Bool.eq_false_iff.mpr
      intro hall
      rw [Ffun_eq_true_iff] at hall
      rcases hvars_ne with ⟨k0, hk0⟩
      have h0 := hall k0
      simp [hk0] at h0
    have hsub1 : ∀ k ∈ varsOf n C u, owner k = i1 := by
      have hneqf : Ffun n (fun k => if k ∈ varsOf n C u then decide (owner k = i1) else fix k) ≠
          Ffun n (fun k => if k ∈ varsOf n C u then false else fix k) := by
        rw [← hcf, ← hcf, hsens, hsens]
        intro hxor
        apply hne1
        cases h1 : wireVal n C (fun j => decide (owner j = i1)) u <;>
          cases h2 : wireVal n C (fun _ => false) u <;> cases s <;> simp_all
      rw [hf0] at hneqf
      have htrue : Ffun n (fun k => if k ∈ varsOf n C u then decide (owner k = i1) else fix k) = true :=
        Bool.eq_true_of_not_eq_false hneqf
      rw [Ffun_eq_true_iff] at htrue
      intro k hk
      have h := htrue k
      simp [hk] at h
      exact h
    have hsub2 : ∀ k ∈ varsOf n C u, owner k = i2 := by
      have hneqf : Ffun n (fun k => if k ∈ varsOf n C u then decide (owner k = i2) else fix k) ≠
          Ffun n (fun k => if k ∈ varsOf n C u then false else fix k) := by
        rw [← hcf, ← hcf, hsens, hsens]
        intro hxor
        apply hne2
        cases h1 : wireVal n C (fun j => decide (owner j = i2)) u <;>
          cases h2 : wireVal n C (fun _ => false) u <;> cases s <;> simp_all
      rw [hf0] at hneqf
      have htrue : Ffun n (fun k => if k ∈ varsOf n C u then decide (owner k = i2) else fix k) = true :=
        Bool.eq_true_of_not_eq_false hneqf
      rw [Ffun_eq_true_iff] at htrue
      intro k hk
      have h := htrue k
      simp [hk] at h
      exact h
    rcases hvars_ne with ⟨k0, hk0⟩
    rw [← hsub1 k0 hk0, ← hsub2 k0 hk0]
  have hm_le_L : m ≤ (leavesS n C S g).card := by
    have hsub : Finset.univ.image w ⊆ leavesS n C S g := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hwmem i
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image w).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (leavesS n C S g).card := Finset.card_le_card hsub
  have hcut := single_cut_le n C hR S hSsub g
  have hcone_le : (coneS n C S g).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsdiff_ge : m - 1 ≤ S.card := by omega
  have hleft_ge : n - 1 ≤ (coneOf n C f).card := cone_ge_n_sub_one n C f hF hR hvarsf
  have hunion_eq : (coneOf n C f ∪ coneOf n C g).card = (coneOf n C f).card + S.card := by
    have hu : coneOf n C f ∪ S = coneOf n C f ∪ coneOf n C g := Finset.union_sdiff_self_eq_union
    rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hunion_sub : coneOf n C f ∪ coneOf n C g ⊆ binaryOf C := by
    intro j hj
    simp only [Finset.mem_union, coneOf, Finset.mem_filter] at hj
    rcases hj with h | h <;> exact h.1
  have hbin_ge : (coneOf n C f ∪ coneOf n C g).card ≤ (binaryOf C).card :=
    Finset.card_le_card hunion_sub
  have hsize_ge := binary_add_notCount_le_size C
  refine ⟨hsdiff_ge, ?_⟩
  omega

theorem bound_of_right_tight (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Nat)
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g = Gfun n m owner x)
    (hright : (coneOf n C g).card ≤ n - 1) :
    m - 1 ≤ (coneOf n C f \ coneOf n C g).card ∧ n + m - 2 + notCount C ≤ C.size := by
  classical
  have hmn : m ≤ n := m_le_n_of_surj n m owner hsurj
  have hvarsg : varsOf n C g = Finset.univ := vars_full_g n m owner hsurj C g hF hR hcg
  have htreeg : IsTreeCone n C g := isTreeCone_of_tight n C hF hR g (by omega) hvarsg hright
  set S := coneOf n C f \ coneOf n C g
  have hSsub : S ⊆ binaryOf C := by
    intro j hj
    have hjf : j ∈ coneOf n C f := (Finset.mem_sdiff.mp hj).1
    simp only [coneOf, Finset.mem_filter] at hjf
    exact hjf.1
  choose rep hrep using hsurj
  have hex : ∀ i : Fin m, ∃ w ∈ leavesS n C S f,
      wireVal n C (fun j => decide (j ≠ rep i)) w ≠ wireVal n C (fun _ => true) w := by
    intro i
    by_contra hnone
    push Not at hnone
    have heq : wireVal n C (fun j => decide (j ≠ rep i)) f =
        wireVal n C (fun _ => true) f :=
      leavesS_locality n C hF hR S _ _ f hnone
    rw [hcf, hcf, Ffun_hole, Ffun_ones] at heq
    cases heq
  choose w hwmem hwne using hex
  have hinj : Function.Injective w := by
    intro i1 i2 heq
    set u := w i1
    have hmem1 : u ∈ leavesS n C S f := hwmem i1
    have hne1 : wireVal n C (fun j => decide (j ≠ rep i1)) u ≠
        wireVal n C (fun _ => true) u := hwne i1
    have hne2 : wireVal n C (fun j => decide (j ≠ rep i2)) u ≠
        wireVal n C (fun _ => true) u := heq ▸ hwne i2
    have hanc : ancestorOf n C u g := by
      rcases leaf_of_sdiff_is_ancestor_or_const n C hF hR g f u hvarsg hmem1 with h1 | ⟨c, hc⟩
      · exact h1
      · exfalso
        rw [hc, hc] at hne1
        exact hne1 rfl
    rcases tree_sensitize n C hF hR g u htreeg hanc with ⟨fix, s, hsens⟩
    set y1 : Fin n → Bool := fun k => if k ∈ varsOf n C u then true else fix k
    set yh1 : Fin n → Bool := fun k => if k ∈ varsOf n C u then decide (k ≠ rep i1) else fix k
    set yh2 : Fin n → Bool := fun k => if k ∈ varsOf n C u then decide (k ≠ rep i2) else fix k
    have hg_ne1 : Gfun n m owner yh1 ≠ Gfun n m owner y1 := by
      rw [← hcg, ← hcg, hsens, hsens]
      intro hxor
      apply hne1
      cases h1 : wireVal n C (fun j => decide (j ≠ rep i1)) u <;>
        cases h2 : wireVal n C (fun _ => true) u <;> cases s <;> simp_all
    have hg_ne2 : Gfun n m owner yh2 ≠ Gfun n m owner y1 := by
      rw [← hcg, ← hcg, hsens, hsens]
      intro hxor
      apply hne2
      cases h1 : wireVal n C (fun j => decide (j ≠ rep i2)) u <;>
        cases h2 : wireVal n C (fun _ => true) u <;> cases s <;> simp_all
    have hle1 : ∀ k, yh1 k ≤ y1 k := by
      intro k
      by_cases hk : k ∈ varsOf n C u
      · simp [yh1, y1, hk]
      · simp [yh1, y1, hk]
    have hle2 : ∀ k, yh2 k ≤ y1 k := by
      intro k
      by_cases hk : k ∈ varsOf n C u
      · simp [yh2, y1, hk]
      · simp [yh2, y1, hk]
    have hm1 := Gfun_mono n m owner hle1
    have hm2 := Gfun_mono n m owner hle2
    have hy1_true : Gfun n m owner y1 = true := by
      cases h : Gfun n m owner y1 with
      | true => rfl
      | false =>
        rw [h] at hm1 hg_ne1
        cases h' : Gfun n m owner yh1 with
        | false => exact False.elim (hg_ne1 h')
        | true => rw [h'] at hm1; exact hm1 rfl
    have hyh1_false : Gfun n m owner yh1 = false := by
      rw [hy1_true] at hg_ne1
      exact Bool.eq_false_iff.mpr hg_ne1
    have hyh2_false : Gfun n m owner yh2 = false := by
      rw [hy1_true] at hg_ne2
      exact Bool.eq_false_iff.mpr hg_ne2
    rw [Gfun_eq_true_iff] at hy1_true
    rcases hy1_true with ⟨i0, hi0⟩
    have hi1_eq : owner (rep i1) = i0 := by
      by_contra hne
      have htrue : Gfun n m owner yh1 = true := by
        rw [Gfun_eq_true_iff]
        refine ⟨i0, fun j hj => ?_⟩
        have hjne : j ≠ rep i1 := fun heq => hne (heq ▸ hj)
        have h1 := hi0 j hj
        by_cases hju : j ∈ varsOf n C u
        · simp [yh1, hju, hjne]
        · simpa [yh1, y1, hju] using h1
      rw [htrue] at hyh1_false
      cases hyh1_false
    have hi2_eq : owner (rep i2) = i0 := by
      by_contra hne
      have htrue : Gfun n m owner yh2 = true := by
        rw [Gfun_eq_true_iff]
        refine ⟨i0, fun j hj => ?_⟩
        have hjne : j ≠ rep i2 := fun heq => hne (heq ▸ hj)
        have h1 := hi0 j hj
        by_cases hju : j ∈ varsOf n C u
        · simp [yh2, hju, hjne]
        · simpa [yh2, y1, hju] using h1
      rw [htrue] at hyh2_false
      cases hyh2_false
    rw [hrep i1] at hi1_eq
    rw [hrep i2] at hi2_eq
    exact hi1_eq.trans hi2_eq.symm
  have hm_le_L : m ≤ (leavesS n C S f).card := by
    have hsub : Finset.univ.image w ⊆ leavesS n C S f := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hwmem i
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image w).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (leavesS n C S f).card := Finset.card_le_card hsub
  have hcut := single_cut_le n C hR S hSsub f
  have hcone_le : (coneS n C S f).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsdiff_ge : m - 1 ≤ S.card := by omega
  have hright_ge : n - 1 ≤ (coneOf n C g).card := cone_ge_n_sub_one n C g hF hR hvarsg
  have hunion_eq : (coneOf n C g ∪ coneOf n C f).card = (coneOf n C g).card + S.card := by
    have hu : coneOf n C g ∪ S = coneOf n C g ∪ coneOf n C f := Finset.union_sdiff_self_eq_union
    rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hunion_sub : coneOf n C g ∪ coneOf n C f ⊆ binaryOf C := by
    intro j hj
    simp only [Finset.mem_union, coneOf, Finset.mem_filter] at hj
    rcases hj with h | h <;> exact h.1
  have hbin_ge : (coneOf n C g ∪ coneOf n C f).card ≤ (binaryOf C).card :=
    Finset.card_le_card hunion_sub
  have hsize_ge := binary_add_notCount_le_size C
  refine ⟨hsdiff_ge, ?_⟩
  omega

theorem cones_ne (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Nat)
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g = Gfun n m owner x) :
    coneOf n C f ≠ coneOf n C g := by
  intro heq
  have hmn : m ≤ n := m_le_n_of_surj n m owner hsurj
  have hvarsf : varsOf n C f = Finset.univ := vars_full_f n C f hF hR hcf
  have hge := cone_ge_n_sub_one n C f hF hR hvarsf
  have hne : (coneOf n C f).Nonempty := Finset.card_pos.mp (by omega)
  have htr : (traceWire n C f).1 = (traceWire n C g).1 :=
    same_cone_same_trace n C hF hR f g heq hne
  have hrel : ∀ x : Fin n → Bool,
      Ffun n x = Bool.xor (Gfun n m owner x) (Bool.xor (traceWire n C f).2 (traceWire n C g).2) := by
    intro x
    rw [← hcf x, ← hcg x, traceWire_val n C hF hR x f, traceWire_val n C hF hR x g, htr]
    cases wireVal n C x (traceWire n C g).1 <;>
      cases (traceWire n C f).2 <;> cases (traceWire n C g).2 <;> rfl
  have h0 := hrel (fun _ => false)
  rw [Ffun_zeros n (by omega), Gfun_zeros n m owner hsurj] at h0
  have hs : Bool.xor (traceWire n C f).2 (traceWire n C g).2 = false := by
    simpa using h0.symm
  have hb0 := hrel (fun j => decide (owner j = ⟨0, by omega⟩))
  rw [hs, Gfun_block] at hb0
  have hf_b0 : Ffun n (fun j => decide (owner j = ⟨0, by omega⟩)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    rw [Ffun_eq_true_iff] at hall
    rcases hsurj ⟨1, by omega⟩ with ⟨k1, hk1⟩
    have h1 := hall k1
    simp [hk1] at h1
  rw [hf_b0] at hb0
  cases hb0

theorem union_ge_n_add_one_of_both_ge_n (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Nat)
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g = Gfun n m owner x)
    (hl : n ≤ (coneOf n C f).card) (hr : n ≤ (coneOf n C g).card) :
    n + 1 ≤ (coneOf n C f ∪ coneOf n C g).card := by
  by_contra hlt
  have hle : (coneOf n C f ∪ coneOf n C g).card ≤ n := by omega
  have heq1 : coneOf n C f = coneOf n C f ∪ coneOf n C g :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have heq2 : coneOf n C g = coneOf n C f ∪ coneOf n C g :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact cones_ne n m owner hm hsurj C f g hF hR hcf hcg (heq1.trans heq2.symm)

def constGate (b : Bool) : Gate :=
  if b then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩

def substNot (C : Circuit) (z : Bool) : Circuit :=
  ⟨C.gates.map (fun g => if isNotOp g.op then constGate z else g), C.output⟩

theorem substNot_size (C : Circuit) (z : Bool) : (substNot C z).size = C.size := by
  simp [substNot, Circuit.size]

theorem substNot_gateAt (C : Circuit) (z : Bool) (j : Nat) (hj : j < C.size) :
    gateAt (substNot C z) j =
      if isNotOp (gateAt C j).op then constGate z else gateAt C j := by
  have hj' : j < (substNot C z).size := by rw [substNot_size]; exact hj
  rw [gateAt_eq_getElem (substNot C z) j hj', gateAt_eq_getElem C j hj]
  simp only [substNot, List.getElem_map]
  cases isNotOp C.gates[j].op
  · simp
    rfl
  · simp

theorem substNot_readsBack (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (z : Bool) :
    ReadsBack (n + 2) (substNot C z) := by
  intro j hj i hi
  have hj' : j < C.size := by simpa [substNot, Circuit.size] using hj
  rw [substNot_gateAt C z j hj'] at hi
  by_cases hnot : isNotOp (gateAt C j).op = true
  · simp [hnot, constGate] at hi
    cases z <;> simp at hi
  · simp [hnot] at hi
    exact hR j hj' i hi

theorem substNot_mono_basis (C : Circuit) (hF : FanInTwo C) (z : Bool) :
    ∀ g ∈ (substNot C z).gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [substNot, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have h0 := hF g0 hg0
  by_cases hnot : isNotOp g0.op = true
  · simp only [hnot, ↓reduceIte, constGate]
    cases z <;> simp
  · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, h0.2⟩
    have hmem : g0.op = GateOp.and ∨ g0.op = GateOp.or ∨ g0.op = GateOp.not := by
      simpa using h0.1
    rcases hmem with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      exact hnot ((isNotOp_eq_true _).mpr h)

theorem substNot_and2_eq (C : Circuit) (z : Bool) :
    and2Of (substNot C z) = and2Of C := by
  ext j
  simp only [and2Of, Finset.mem_filter, Finset.mem_range, substNot_size]
  constructor
  · rintro ⟨hj, hand, hlen⟩
    rw [substNot_gateAt C z j hj] at hand
    by_cases hnot : isNotOp (gateAt C j).op = true
    · exfalso
      unfold operandsOf at hlen
      rw [substNot_gateAt C z j hj] at hlen
      simp only [hnot, ↓reduceIte, constGate] at hlen
      cases z <;> simp at hlen
    · refine ⟨hj, ?_, ?_⟩
      · simpa [hnot] using hand
      · unfold operandsOf at hlen ⊢
        rw [substNot_gateAt C z j hj] at hlen
        simpa [hnot] using hlen
  · rintro ⟨hj, hand, hlen⟩
    have hnot : isNotOp (gateAt C j).op = false := by
      have h1 := (isAndOp_eq_true _).mp hand
      simp [h1, isNotOp]
    refine ⟨hj, ?_, ?_⟩
    · rw [substNot_gateAt C z j hj]
      simpa [hnot] using hand
    · unfold operandsOf at hlen ⊢
      rw [substNot_gateAt C z j hj]
      simpa [hnot] using hlen

theorem substNot_or2_eq (C : Circuit) (z : Bool) :
    or2Of (substNot C z) = or2Of C := by
  ext j
  simp only [or2Of, Finset.mem_filter, Finset.mem_range, substNot_size]
  constructor
  · rintro ⟨hj, hor, hlen⟩
    rw [substNot_gateAt C z j hj] at hor
    by_cases hnot : isNotOp (gateAt C j).op = true
    · exfalso
      unfold operandsOf at hlen
      rw [substNot_gateAt C z j hj] at hlen
      simp only [hnot, ↓reduceIte, constGate] at hlen
      cases z <;> simp at hlen
    · refine ⟨hj, ?_, ?_⟩
      · simpa [hnot] using hor
      · unfold operandsOf at hlen ⊢
        rw [substNot_gateAt C z j hj] at hlen
        simpa [hnot] using hlen
  · rintro ⟨hj, hor, hlen⟩
    have hnot : isNotOp (gateAt C j).op = false := by
      have h1 := (isOrOp_eq_true _).mp hor
      simp [h1, isNotOp]
    refine ⟨hj, ?_, ?_⟩
    · rw [substNot_gateAt C z j hj]
      simpa [hnot] using hor
    · unfold operandsOf at hlen ⊢
      rw [substNot_gateAt C z j hj]
      simpa [hnot] using hlen

theorem list_all_mono {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] ≤ l2[i]) :
    l1.all id ≤ l2.all id := by
  cases h1 : l1.all id with
  | false => simp
  | true =>
    have h2 : l2.all id = true := by
      rw [List.all_eq_true]
      intro b hb
      rcases List.getElem_of_mem hb with ⟨i, hi2, rfl⟩
      have hi1 : i < l1.length := by omega
      have h1i : l1[i] = true := by
        rw [List.all_eq_true] at h1
        exact h1 l1[i] (List.getElem_mem hi1)
      have hle_i := hle i hi1 hi2
      rw [h1i] at hle_i
      cases h2i : l2[i] with
      | true => rfl
      | false => rw [h2i] at hle_i; exact hle_i rfl
    simp [h2]

theorem list_any_mono {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] ≤ l2[i]) :
    l1.any id ≤ l2.any id := by
  cases h1 : l1.any id with
  | false => simp
  | true =>
    have h2 : l2.any id = true := by
      rw [List.any_eq_true] at h1 ⊢
      rcases h1 with ⟨b, hb, rfl⟩
      rcases List.getElem_of_mem hb with ⟨i, hi1, hi1eq⟩
      have hi2 : i < l2.length := by omega
      have hle_i := hle i hi1 hi2
      rw [hi1eq] at hle_i
      refine ⟨l2[i], List.getElem_mem hi2, ?_⟩
      cases h2i : l2[i] with
      | true => rfl
      | false => rw [h2i] at hle_i; exact hle_i rfl
    simp [h2]

theorem substNot_mono (n : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    {x1 x2 : Fin n → Bool} (hx : ∀ k, x1 k ≤ x2 k) {z1 z2 : Bool} (hz : z1 ≤ z2) (v : Nat) :
    wireVal n (substNot C z1) x1 v ≤ wireVal n (substNot C z2) x2 v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h1 : v < n
    · rw [wireVal_input n _ x1 v h1, wireVal_input n _ x2 v h1]
      exact hx ⟨v, h1⟩
    · by_cases h2 : v = n
      · subst h2
        rw [wireVal_const_false, wireVal_const_false]
      · by_cases h3 : v = n + 1
        · subst h3
          rw [wireVal_const_true, wireVal_const_true]
        · by_cases h4 : v < n + 2 + C.size
          · set j := v - (n + 2)
            have hj : j < C.size := by omega
            have hv : v = n + 2 + j := by omega
            rw [hv]
            have hj1 : j < (substNot C z1).size := by rw [substNot_size]; exact hj
            have hj2 : j < (substNot C z2).size := by rw [substNot_size]; exact hj
            rw [wireVal_gate n (substNot C z1) (substNot_readsBack n C hR z1) x1 j hj1,
                wireVal_gate n (substNot C z2) (substNot_readsBack n C hR z2) x2 j hj2,
                substNot_gateAt C z1 j hj, substNot_gateAt C z2 j hj]
            by_cases hnot : isNotOp (gateAt C j).op = true
            · simp only [hnot, ↓reduceIte, constGate]
              cases z1 <;> cases z2 <;> simp [GateOp.eval]
              exact hz
            · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
              have hft := (fanInTwo_gateAt C hF j hj).1
              have hle_map : ∀ i (hi1 : i < ((gateAt C j).inputs.map (wireVal n (substNot C z1) x1)).length)
                  (hi2 : i < ((gateAt C j).inputs.map (wireVal n (substNot C z2) x2)).length),
                  ((gateAt C j).inputs.map (wireVal n (substNot C z1) x1))[i] ≤
                  ((gateAt C j).inputs.map (wireVal n (substNot C z2) x2))[i] := by
                intro i hi1 hi2
                simp only [List.getElem_map]
                have hil : i < (gateAt C j).inputs.length := by simpa using hi1
                have hmem : (gateAt C j).inputs[i] ∈ (gateAt C j).inputs := List.getElem_mem hil
                have hlt : (gateAt C j).inputs[i] < v := by
                  have := hR j hj _ hmem
                  omega
                exact ih _ hlt
              rcases hft with hop | hop | hop
              · rw [hop]
                simp only [GateOp.eval]
                exact list_all_mono (by simp) hle_map
              · rw [hop]
                simp only [GateOp.eval]
                exact list_any_mono (by simp) hle_map
              · exfalso
                exact hnot ((isNotOp_eq_true _).mpr hop)
          · have hge1 : n + 2 + (substNot C z1).size ≤ v := by rw [substNot_size]; omega
            have hge2 : n + 2 + (substNot C z2).size ≤ v := by rw [substNot_size]; omega
            rw [wireVal_out_of_range n _ x1 v hge1, wireVal_out_of_range n _ x2 v hge2]

theorem substNot_eq_below (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C) (q : Nat)
    (hno : ∀ j < q, j < C.size → (gateAt C j).op ≠ GateOp.not) (z : Bool) (x : Fin n → Bool)
    (v : Nat) (hv : v < n + 2 + q) :
    wireVal n (substNot C z) x v = wireVal n C x v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h1 : v < n
    · rw [wireVal_input n _ x v h1, wireVal_input n _ x v h1]
    · by_cases h2 : v = n
      · subst h2
        rw [wireVal_const_false, wireVal_const_false]
      · by_cases h3 : v = n + 1
        · subst h3
          rw [wireVal_const_true, wireVal_const_true]
        · by_cases h4 : v < n + 2 + C.size
          · set j := v - (n + 2)
            have hj : j < C.size := by omega
            have hjq : j < q := by omega
            have hveq : v = n + 2 + j := by omega
            rw [hveq]
            have hjz : j < (substNot C z).size := by rw [substNot_size]; exact hj
            rw [wireVal_gate n (substNot C z) (substNot_readsBack n C hR z) x j hjz,
                wireVal_gate n C hR x j hj, substNot_gateAt C z j hj]
            have hnot : isNotOp (gateAt C j).op = false := by
              apply Bool.eq_false_iff.mpr
              intro h
              exact hno j hjq hj ((isNotOp_eq_true _).mp h)
            simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            congr 1
            apply List.map_congr_left
            intro a ha
            have halt : a < n + 2 + j := hR j hj a ha
            exact ih a (by omega) (by omega)
          · have hge1 : n + 2 + (substNot C z).size ≤ v := by rw [substNot_size]; omega
            rw [wireVal_out_of_range n _ x v hge1, wireVal_out_of_range n _ x v (by omega)]

theorem substNot_eq_of_zero_not (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (h0 : notCount C = 0) (z : Bool) (x : Fin n → Bool) (v : Nat) :
    wireVal n (substNot C z) x v = wireVal n C x v := by
  have hno : ∀ j < C.size, (gateAt C j).op ≠ GateOp.not := by
    intro j hj hop
    have hmem : j ∈ notsOf C := by
      simp only [notsOf, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj, (isNotOp_eq_true _).mpr hop⟩
    have hpos : 0 < (notsOf C).card := Finset.card_pos.mpr ⟨j, hmem⟩
    rw [notsOf_card_eq_notCount C, h0] at hpos
    omega
  by_cases hv : v < n + 2 + C.size
  · exact substNot_eq_below n C hR C.size (fun j _ hj => hno j hj) z x v hv
  · have hge1 : n + 2 + (substNot C z).size ≤ v := by rw [substNot_size]; omega
    rw [wireVal_out_of_range n _ x v hge1, wireVal_out_of_range n _ x v (by omega)]

theorem substNot_eq_of_one_not (n : Nat) (C : Circuit) (hR : ReadsBack (n + 2) C)
    (q : Nat) (hq : q < C.size) (hqnot : (gateAt C q).op = GateOp.not)
    (huniq : ∀ j < C.size, (gateAt C j).op = GateOp.not → j = q)
    (x : Fin n → Bool) (z : Bool)
    (hz : z = !(((gateAt C q).inputs.map (wireVal n C x)).headD false)) (v : Nat) :
    wireVal n (substNot C z) x v = wireVal n C x v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h1 : v < n
    · rw [wireVal_input n _ x v h1, wireVal_input n _ x v h1]
    · by_cases h2 : v = n
      · subst h2
        rw [wireVal_const_false, wireVal_const_false]
      · by_cases h3 : v = n + 1
        · subst h3
          rw [wireVal_const_true, wireVal_const_true]
        · by_cases h4 : v < n + 2 + C.size
          · set j := v - (n + 2)
            have hj : j < C.size := by omega
            have hveq : v = n + 2 + j := by omega
            rw [hveq]
            have hjz : j < (substNot C z).size := by rw [substNot_size]; exact hj
            rw [wireVal_gate n (substNot C z) (substNot_readsBack n C hR z) x j hjz,
                wireVal_gate n C hR x j hj, substNot_gateAt C z j hj]
            by_cases hjq : j = q
            · subst hjq
              have hnot : isNotOp (gateAt C j).op = true := (isNotOp_eq_true _).mpr hqnot
              rw [hnot]
              cases hzval : z with
              | true =>
                rw [hzval] at hz
                simp only [↓reduceIte, constGate, hqnot, GateOp.eval]
                exact hz
              | false =>
                rw [hzval] at hz
                simp only [↓reduceIte, constGate, Bool.false_eq_true, hqnot, GateOp.eval]
                exact hz
            · have hnot : isNotOp (gateAt C j).op = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                exact hjq (huniq j hj ((isNotOp_eq_true _).mp h))
              simp only [hnot, Bool.false_eq_true, ↓reduceIte]
              congr 1
              apply List.map_congr_left
              intro a ha
              have halt : a < n + 2 + j := hR j hj a ha
              exact ih a (by omega)
          · have hge1 : n + 2 + (substNot C z).size ≤ v := by rw [substNot_size]; omega
            rw [wireVal_out_of_range n _ x v hge1, wireVal_out_of_range n _ x v (by omega)]

theorem mono_and2_step (n : Nat) (D : Circuit)
    (hM : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hR : ReadsBack (n + 2) D) :
    ∀ k ≤ D.size, ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true) →
      (W.biUnion (fun w => Finset.univ.filter (fun i : Fin n =>
        wireVal n D (fun j => decide (j ≠ i)) w = false))).card ≤
        W.card + ((and2Of D).filter (fun j => j < k)).card := by
  classical
  set Z : Nat → Finset (Fin n) := fun w =>
    Finset.univ.filter (fun i : Fin n => wireVal n D (fun j => decide (j ≠ i)) w = false)
  intro k
  induction k with
  | zero =>
    intro _ W hW
    have hcard_le : ∀ w ∈ W, (Z w).card ≤ 1 := by
      intro w hw
      have h1 := (hW w hw).1
      have h2 := (hW w hw).2
      by_cases hlt : w < n
      · have hZeq : Z w = {⟨w, hlt⟩} := by
          ext i
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [wireVal_input n D _ w hlt]
          by_cases hwi : i = ⟨w, hlt⟩
          · subst hwi; simp
          · simp [hwi, Ne.symm hwi]
        rw [hZeq]
        simp
      · by_cases hwn : w = n
        · subst hwn
          rw [wireVal_const_false] at h2
          cases h2
        · have hwn1 : w = n + 1 := by omega
          subst hwn1
          have hZeq : Z (n + 1) = ∅ := by
            ext i
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rw [wireVal_const_true]
            simp
          rw [hZeq]
          simp
    have hsum : (W.biUnion Z).card ≤ ∑ w ∈ W, (Z w).card := Finset.card_biUnion_le
    have hle : ∑ w ∈ W, (Z w).card ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hcard_le
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  | succ k ih =>
    intro hk W hW
    have hklt : k < D.size := by omega
    set v0 := n + 2 + k
    have hfilt_sub : (and2Of D).filter (fun j => j < k) ⊆ (and2Of D).filter (fun j => j < k + 1) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, by omega⟩
    have hfilt_le : ((and2Of D).filter (fun j => j < k)).card ≤
        ((and2Of D).filter (fun j => j < k + 1)).card := Finset.card_le_card hfilt_sub
    by_cases hv0 : v0 ∈ W
    · set W0 := W.erase v0
      have hW0card : W0.card + 1 = W.card := Finset.card_erase_add_one hv0
      have hW0 : ∀ w ∈ W0, w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hne, hwW⟩
        have hw' := hW w hwW
        exact ⟨by omega, hw'.2⟩
      have hv0_true : wireVal n D (fun _ => true) v0 = true := (hW v0 hv0).2
      have hgk_mem : D.gates[k] ∈ D.gates := List.getElem_mem hklt
      have hgk := hM D.gates[k] hgk_mem
      rw [← gateAt_eq_getElem D k hklt] at hgk
      have hlen_le : (gateAt D k).inputs.length ≤ 2 := hgk.2
      cases hins : (gateAt D k).inputs with
      | nil =>
        have hZ0 : Z v0 = ∅ := by
          ext i
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [wireVal_gate n D hR _ k hklt]
          rw [wireVal_gate n D hR _ k hklt] at hv0_true
          rw [hins] at hv0_true ⊢
          simp only [List.map_nil] at hv0_true ⊢
          rw [hv0_true]
          simp
        have hsub : W.biUnion Z ⊆ W0.biUnion Z := by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
          by_cases hw : w = v0
          · subst hw
            rw [hZ0] at hiw
            exact False.elim (Finset.notMem_empty i hiw)
          · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, hwW⟩, hiw⟩
        have hih := ih (by omega) W0 hW0
        have hc := Finset.card_le_card hsub
        omega
      | cons a tl =>
        cases tl with
        | nil =>
          have ha_lt : a < n + 2 + k := hR k hklt a (by simp [hins])
          have hval_eq : ∀ x : Fin n → Bool, wireVal n D x v0 = wireVal n D x a := by
            intro x
            rw [wireVal_gate n D hR x k hklt, hins]
            rcases hgk.1 with hop | hop <;> simp [hop, GateOp.eval]
          have ha_true : wireVal n D (fun _ => true) a = true := by
            rw [← hval_eq]; exact hv0_true
          have hZeq : Z v0 = Z a := by
            ext i
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
          set W' := insert a W0
          have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw0
            · exact ⟨ha_lt, ha_true⟩
            · exact hW0 w hw0
          have hsub : W.biUnion Z ⊆ W'.biUnion Z := by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
            by_cases hw : w = v0
            · subst hw
              rw [hZeq] at hiw
              exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a W0, hiw⟩
            · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩), hiw⟩
          have hih := ih (by omega) W' hW'
          have hW'le : W'.card ≤ W0.card + 1 := Finset.card_insert_le _ _
          have hc := Finset.card_le_card hsub
          omega
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have ha_lt : a < n + 2 + k := hR k hklt a (by simp [hins])
            have hb_lt : b < n + 2 + k := hR k hklt b (by simp [hins])
            rcases hgk.1 with hop | hop
            · have hval : ∀ x : Fin n → Bool,
                  wireVal n D x v0 = (wireVal n D x a && wireVal n D x b) := by
                intro x
                rw [wireVal_gate n D hR x k hklt, hop, hins]
                simp [GateOp.eval]
              have ha_true : wireVal n D (fun _ => true) a = true := by
                have := hval (fun _ => true)
                rw [hv0_true] at this
                cases h1 : wireVal n D (fun _ => true) a <;> simp [h1] at this
                rfl
              have hb_true : wireVal n D (fun _ => true) b = true := by
                have := hval (fun _ => true)
                rw [hv0_true] at this
                cases h2 : wireVal n D (fun _ => true) b <;> simp [h2] at this
                rfl
              have hZsub : Z v0 ⊆ Z a ∪ Z b := by
                intro i hi
                simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                rw [hval] at hi
                cases h1 : wireVal n D (fun j => decide (j ≠ i)) a <;>
                  cases h2 : wireVal n D (fun j => decide (j ≠ i)) b <;> simp_all
              set W' := insert a (insert b W0)
              have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true := by
                intro w hw
                simp only [W', Finset.mem_insert] at hw
                rcases hw with rfl | rfl | hw0
                · exact ⟨ha_lt, ha_true⟩
                · exact ⟨hb_lt, hb_true⟩
                · exact hW0 w hw0
              have hsub : W.biUnion Z ⊆ W'.biUnion Z := by
                intro i hi
                rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
                by_cases hw : w = v0
                · subst hw
                  rcases Finset.mem_union.mp (hZsub hiw) with hia | hib
                  · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self _ _, hia⟩
                  · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hib⟩
                · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩)), hiw⟩
              have hk_and : k ∈ and2Of D := by
                simp only [and2Of, Finset.mem_filter, Finset.mem_range]
                exact ⟨hklt, (isAndOp_eq_true _).mpr hop, by simp [operandsOf, hop, hins]⟩
              have hfilt_eq : (and2Of D).filter (fun j => j < k + 1) =
                  insert k ((and2Of D).filter (fun j => j < k)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hj, hlt⟩
                  by_cases hjk : j = k
                  · exact Or.inl hjk
                  · exact Or.inr ⟨hj, by omega⟩
                · rintro (rfl | ⟨hj, hlt⟩)
                  · exact ⟨hk_and, by omega⟩
                  · exact ⟨hj, by omega⟩
              have hk_not : k ∉ (and2Of D).filter (fun j => j < k) := by simp
              have hfilt_succ : ((and2Of D).filter (fun j => j < k + 1)).card =
                  ((and2Of D).filter (fun j => j < k)).card + 1 := by
                rw [hfilt_eq, Finset.card_insert_of_notMem hk_not]
              have hih := ih (by omega) W' hW'
              have hW'le1 : W'.card ≤ (insert b W0).card + 1 := Finset.card_insert_le _ _
              have hW'le2 : (insert b W0).card ≤ W0.card + 1 := Finset.card_insert_le _ _
              have hc := Finset.card_le_card hsub
              omega
            · have hval : ∀ x : Fin n → Bool,
                  wireVal n D x v0 = (wireVal n D x a || wireVal n D x b) := by
                intro x
                rw [wireVal_gate n D hR x k hklt, hop, hins]
                simp [GateOp.eval]
              have hab_true : wireVal n D (fun _ => true) a = true ∨
                  wireVal n D (fun _ => true) b = true := by
                have := hval (fun _ => true)
                rw [hv0_true] at this
                cases h1 : wireVal n D (fun _ => true) a <;>
                  cases h2 : wireVal n D (fun _ => true) b <;>
                  simp [h1, h2] at this ⊢
              have hchoose : ∃ c : Nat, c < n + 2 + k ∧ wireVal n D (fun _ => true) c = true ∧ Z v0 ⊆ Z c := by
                rcases hab_true with ha_true | hb_true
                · refine ⟨a, ha_lt, ha_true, ?_⟩
                  intro i hi
                  simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  rw [hval] at hi
                  cases h1 : wireVal n D (fun j => decide (j ≠ i)) a <;> simp_all
                · refine ⟨b, hb_lt, hb_true, ?_⟩
                  intro i hi
                  simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  rw [hval] at hi
                  cases h2 : wireVal n D (fun j => decide (j ≠ i)) b <;> simp_all
              rcases hchoose with ⟨c, hc_lt, hc_true, hZsub⟩
              set W' := insert c W0
              have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true := by
                intro w hw
                rcases Finset.mem_insert.mp hw with rfl | hw0
                · exact ⟨hc_lt, hc_true⟩
                · exact hW0 w hw0
              have hsub : W.biUnion Z ⊆ W'.biUnion Z := by
                intro i hi
                rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
                by_cases hw : w = v0
                · subst hw
                  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_insert_self c W0, hZsub hiw⟩
                · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩), hiw⟩
              have hih := ih (by omega) W' hW'
              have hW'le : W'.card ≤ W0.card + 1 := Finset.card_insert_le _ _
              have hc := Finset.card_le_card hsub
              omega
          | cons c tl3 =>
            simp [hins] at hlen_le
    · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ wireVal n D (fun _ => true) w = true := by
        intro w hw
        have hne : w ≠ v0 := fun heq => hv0 (heq ▸ hw)
        have hw' := hW w hw
        exact ⟨by omega, hw'.2⟩
      have hih := ih (by omega) W hW'
      omega

theorem mono_or2_step (n m : Nat) (owner : Fin n → Fin m) (D : Circuit)
    (hM : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hR : ReadsBack (n + 2) D) :
    ∀ k ≤ D.size, ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false) →
      (W.biUnion (fun w => Finset.univ.filter (fun i : Fin m =>
        wireVal n D (fun j => decide (owner j = i)) w = true))).card ≤
        W.card + ((or2Of D).filter (fun j => j < k)).card := by
  classical
  set A : Nat → Finset (Fin m) := fun w =>
    Finset.univ.filter (fun i : Fin m => wireVal n D (fun j => decide (owner j = i)) w = true)
  intro k
  induction k with
  | zero =>
    intro _ W hW
    have hcard_le : ∀ w ∈ W, (A w).card ≤ 1 := by
      intro w hw
      have h1 := (hW w hw).1
      have h2 := (hW w hw).2
      by_cases hlt : w < n
      · have hAeq : A w = {owner ⟨w, hlt⟩} := by
          ext i
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [wireVal_input n D _ w hlt]
          by_cases hwi : owner ⟨w, hlt⟩ = i
          · simp [hwi]
          · simp [hwi, Ne.symm hwi]
        rw [hAeq]
        simp
      · by_cases hwn : w = n
        · rw [hwn]
          have hAeq : A n = ∅ := by
            ext i
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rw [wireVal_const_false]
            simp
          rw [hAeq]
          simp
        · have hwn1 : w = n + 1 := by omega
          rw [hwn1] at h2
          rw [wireVal_const_true] at h2
          cases h2
    have hsum : (W.biUnion A).card ≤ ∑ w ∈ W, (A w).card := Finset.card_biUnion_le
    have hle : ∑ w ∈ W, (A w).card ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hcard_le
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  | succ k ih =>
    intro hk W hW
    have hklt : k < D.size := by omega
    set v0 := n + 2 + k
    have hfilt_sub : (or2Of D).filter (fun j => j < k) ⊆ (or2Of D).filter (fun j => j < k + 1) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, by omega⟩
    have hfilt_le : ((or2Of D).filter (fun j => j < k)).card ≤
        ((or2Of D).filter (fun j => j < k + 1)).card := Finset.card_le_card hfilt_sub
    by_cases hv0 : v0 ∈ W
    · set W0 := W.erase v0
      have hW0card : W0.card + 1 = W.card := Finset.card_erase_add_one hv0
      have hW0 : ∀ w ∈ W0, w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hne, hwW⟩
        have hw' := hW w hwW
        exact ⟨by omega, hw'.2⟩
      have hv0_false : wireVal n D (fun _ => false) v0 = false := (hW v0 hv0).2
      have hgk_mem : D.gates[k] ∈ D.gates := List.getElem_mem hklt
      have hgk := hM D.gates[k] hgk_mem
      rw [← gateAt_eq_getElem D k hklt] at hgk
      have hlen_le : (gateAt D k).inputs.length ≤ 2 := hgk.2
      cases hins : (gateAt D k).inputs with
      | nil =>
        have hA0 : A v0 = ∅ := by
          ext i
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [wireVal_gate n D hR _ k hklt]
          rw [wireVal_gate n D hR _ k hklt] at hv0_false
          rw [hins] at hv0_false ⊢
          simp only [List.map_nil] at hv0_false ⊢
          rw [hv0_false]
          simp
        have hsub : W.biUnion A ⊆ W0.biUnion A := by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
          by_cases hw : w = v0
          · subst hw
            rw [hA0] at hiw
            exact False.elim (Finset.notMem_empty i hiw)
          · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, hwW⟩, hiw⟩
        have hih := ih (by omega) W0 hW0
        have hc := Finset.card_le_card hsub
        omega
      | cons a tl =>
        cases tl with
        | nil =>
          have ha_lt : a < n + 2 + k := hR k hklt a (by simp [hins])
          have hval_eq : ∀ x : Fin n → Bool, wireVal n D x v0 = wireVal n D x a := by
            intro x
            rw [wireVal_gate n D hR x k hklt, hins]
            rcases hgk.1 with hop | hop <;> simp [hop, GateOp.eval]
          have ha_false : wireVal n D (fun _ => false) a = false := by
            rw [← hval_eq]; exact hv0_false
          have hAeq : A v0 = A a := by
            ext i
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
          set W' := insert a W0
          have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw0
            · exact ⟨ha_lt, ha_false⟩
            · exact hW0 w hw0
          have hsub : W.biUnion A ⊆ W'.biUnion A := by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
            by_cases hw : w = v0
            · subst hw
              rw [hAeq] at hiw
              exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a W0, hiw⟩
            · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩), hiw⟩
          have hih := ih (by omega) W' hW'
          have hW'le : W'.card ≤ W0.card + 1 := Finset.card_insert_le _ _
          have hc := Finset.card_le_card hsub
          omega
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have ha_lt : a < n + 2 + k := hR k hklt a (by simp [hins])
            have hb_lt : b < n + 2 + k := hR k hklt b (by simp [hins])
            rcases hgk.1 with hop | hop
            · have hval : ∀ x : Fin n → Bool,
                  wireVal n D x v0 = (wireVal n D x a && wireVal n D x b) := by
                intro x
                rw [wireVal_gate n D hR x k hklt, hop, hins]
                simp [GateOp.eval]
              have hab_false : wireVal n D (fun _ => false) a = false ∨
                  wireVal n D (fun _ => false) b = false := by
                have := hval (fun _ => false)
                rw [hv0_false] at this
                cases h1 : wireVal n D (fun _ => false) a <;>
                  cases h2 : wireVal n D (fun _ => false) b <;>
                  simp [h1, h2] at this ⊢
              have hchoose : ∃ c : Nat, c < n + 2 + k ∧ wireVal n D (fun _ => false) c = false ∧ A v0 ⊆ A c := by
                rcases hab_false with ha_false | hb_false
                · refine ⟨a, ha_lt, ha_false, ?_⟩
                  intro i hi
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  rw [hval] at hi
                  cases h1 : wireVal n D (fun j => decide (owner j = i)) a <;> simp_all
                · refine ⟨b, hb_lt, hb_false, ?_⟩
                  intro i hi
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  rw [hval] at hi
                  cases h2 : wireVal n D (fun j => decide (owner j = i)) b <;> simp_all
              rcases hchoose with ⟨c, hc_lt, hc_false, hAsub⟩
              set W' := insert c W0
              have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false := by
                intro w hw
                rcases Finset.mem_insert.mp hw with rfl | hw0
                · exact ⟨hc_lt, hc_false⟩
                · exact hW0 w hw0
              have hsub : W.biUnion A ⊆ W'.biUnion A := by
                intro i hi
                rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
                by_cases hw : w = v0
                · subst hw
                  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_insert_self c W0, hAsub hiw⟩
                · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩), hiw⟩
              have hih := ih (by omega) W' hW'
              have hW'le : W'.card ≤ W0.card + 1 := Finset.card_insert_le _ _
              have hc := Finset.card_le_card hsub
              omega
            · have hval : ∀ x : Fin n → Bool,
                  wireVal n D x v0 = (wireVal n D x a || wireVal n D x b) := by
                intro x
                rw [wireVal_gate n D hR x k hklt, hop, hins]
                simp [GateOp.eval]
              have ha_false : wireVal n D (fun _ => false) a = false := by
                have := hval (fun _ => false)
                rw [hv0_false] at this
                cases h1 : wireVal n D (fun _ => false) a <;> simp [h1] at this
                rfl
              have hb_false : wireVal n D (fun _ => false) b = false := by
                have := hval (fun _ => false)
                rw [hv0_false] at this
                cases h2 : wireVal n D (fun _ => false) b <;> simp [h2] at this
                rfl
              have hAsub : A v0 ⊆ A a ∪ A b := by
                intro i hi
                simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                rw [hval] at hi
                cases h1 : wireVal n D (fun j => decide (owner j = i)) a <;>
                  cases h2 : wireVal n D (fun j => decide (owner j = i)) b <;> simp_all
              set W' := insert a (insert b W0)
              have hW' : ∀ w ∈ W', w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false := by
                intro w hw
                simp only [W', Finset.mem_insert] at hw
                rcases hw with rfl | rfl | hw0
                · exact ⟨ha_lt, ha_false⟩
                · exact ⟨hb_lt, hb_false⟩
                · exact hW0 w hw0
              have hsub : W.biUnion A ⊆ W'.biUnion A := by
                intro i hi
                rcases Finset.mem_biUnion.mp hi with ⟨w, hwW, hiw⟩
                by_cases hw : w = v0
                · subst hw
                  rcases Finset.mem_union.mp (hAsub hiw) with hia | hib
                  · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self _ _, hia⟩
                  · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hib⟩
                · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw, hwW⟩)), hiw⟩
              have hk_or : k ∈ or2Of D := by
                simp only [or2Of, Finset.mem_filter, Finset.mem_range]
                exact ⟨hklt, (isOrOp_eq_true _).mpr hop, by simp [operandsOf, hop, hins]⟩
              have hfilt_eq : (or2Of D).filter (fun j => j < k + 1) =
                  insert k ((or2Of D).filter (fun j => j < k)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hj, hlt⟩
                  by_cases hjk : j = k
                  · exact Or.inl hjk
                  · exact Or.inr ⟨hj, by omega⟩
                · rintro (rfl | ⟨hj, hlt⟩)
                  · exact ⟨hk_or, by omega⟩
                  · exact ⟨hj, by omega⟩
              have hk_not : k ∉ (or2Of D).filter (fun j => j < k) := by simp
              have hfilt_succ : ((or2Of D).filter (fun j => j < k + 1)).card =
                  ((or2Of D).filter (fun j => j < k)).card + 1 := by
                rw [hfilt_eq, Finset.card_insert_of_notMem hk_not]
              have hih := ih (by omega) W' hW'
              have hW'le1 : W'.card ≤ (insert b W0).card + 1 := Finset.card_insert_le _ _
              have hW'le2 : (insert b W0).card ≤ W0.card + 1 := Finset.card_insert_le _ _
              have hc := Finset.card_le_card hsub
              omega
          | cons c tl3 =>
            simp [hins] at hlen_le
    · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ wireVal n D (fun _ => false) w = false := by
        intro w hw
        have hne : w ≠ v0 := fun heq => hv0 (heq ▸ hw)
        have hw' := hW w hw
        exact ⟨by omega, hw'.2⟩
      have hih := ih (by omega) W hW'
      omega

theorem mono_and2_lower (n : Nat) (D : Circuit)
    (hM : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hR : ReadsBack (n + 2) D) (f : Fin (n + 2 + D.size))
    (h1 : wireVal n D (fun _ => true) f.val = true)
    (h0 : ∀ i : Fin n, wireVal n D (fun j => decide (j ≠ i)) f.val = false) :
    n - 1 ≤ (and2Of D).card := by
  have hstep := mono_and2_step n D hM hR D.size (le_refl _) {f.val} (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨f.isLt, h1⟩)
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at hstep
  have huniv : Finset.univ.filter (fun i : Fin n => wireVal n D (fun j => decide (j ≠ i)) f.val = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0 i]
  have hfilt : (and2Of D).filter (fun j => j < D.size) = and2Of D := by
    ext j
    simp only [Finset.mem_filter, and2Of, Finset.mem_range]
    tauto
  rw [huniv, hfilt] at hstep
  simp only [Finset.card_univ, Fintype.card_fin] at hstep
  omega

theorem mono_or2_lower (n m : Nat) (owner : Fin n → Fin m) (D : Circuit)
    (hM : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hR : ReadsBack (n + 2) D) (g : Fin (n + 2 + D.size))
    (h0 : wireVal n D (fun _ => false) g.val = false)
    (h1 : ∀ i : Fin m, wireVal n D (fun j => decide (owner j = i)) g.val = true) :
    m - 1 ≤ (or2Of D).card := by
  have hstep := mono_or2_step n m owner D hM hR D.size (le_refl _) {g.val} (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨g.isLt, h0⟩)
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at hstep
  have huniv : Finset.univ.filter (fun i : Fin m => wireVal n D (fun j => decide (owner j = i)) g.val = true) = Finset.univ := by
    ext i
    simp [h1 i]
  have hfilt : (or2Of D).filter (fun j => j < D.size) = or2Of D := by
    ext j
    simp only [Finset.mem_filter, or2Of, Finset.mem_range]
    tauto
  rw [huniv, hfilt] at hstep
  simp only [Finset.card_univ, Fintype.card_fin] at hstep
  omega

theorem one_layer_bound (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Fin (n + 2 + C.size))
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f.val = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g.val = Gfun n m owner x)
    (hle1 : notCount C ≤ 1) :
    n + m - 2 + notCount C ≤ C.size := by
  have hmn : m ≤ n := m_le_n_of_surj n m owner hsurj
  have hsum := and2_or2_notCount_le_size C
  by_cases h0 : notCount C = 0
  · set D := substNot C false
    have hM := substNot_mono_basis C hF false
    have hRD := substNot_readsBack n C hR false
    let hf' : Fin (n + 2 + D.size) := ⟨f.val, by rw [substNot_size]; exact f.isLt⟩
    let hg' : Fin (n + 2 + D.size) := ⟨g.val, by rw [substNot_size]; exact g.isLt⟩
    have hand : n - 1 ≤ (and2Of C).card := by
      rw [← substNot_and2_eq C false]
      apply mono_and2_lower n D hM hRD hf'
      · change wireVal n D (fun _ => true) f.val = true
        rw [substNot_eq_of_zero_not n C hR h0 false, hcf, Ffun_ones]
      · intro i
        change wireVal n D (fun j => decide (j ≠ i)) f.val = false
        rw [substNot_eq_of_zero_not n C hR h0 false, hcf, Ffun_hole]
    have hor : m - 1 ≤ (or2Of C).card := by
      rw [← substNot_or2_eq C false]
      apply mono_or2_lower n m owner D hM hRD hg'
      · change wireVal n D (fun _ => false) g.val = false
        rw [substNot_eq_of_zero_not n C hR h0 false, hcg, Gfun_zeros n m owner hsurj]
      · intro i
        change wireVal n D (fun j => decide (owner j = i)) g.val = true
        rw [substNot_eq_of_zero_not n C hR h0 false, hcg, Gfun_block]
    omega
  · have h1 : notCount C = 1 := by omega
    have hcard1 : (notsOf C).card = 1 := by rw [notsOf_card_eq_notCount C, h1]
    rcases Finset.card_eq_one.mp hcard1 with ⟨q, hqeq⟩
    have hqmem : q ∈ notsOf C := by rw [hqeq]; exact Finset.mem_singleton_self q
    simp only [notsOf, Finset.mem_filter, Finset.mem_range] at hqmem
    have hqlt : q < C.size := hqmem.1
    have hqnot : (gateAt C q).op = GateOp.not := (isNotOp_eq_true _).mp hqmem.2
    have huniq : ∀ j < C.size, (gateAt C j).op = GateOp.not → j = q := by
      intro j hj hop
      have hjmem : j ∈ notsOf C := by
        simp only [notsOf, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, (isNotOp_eq_true _).mpr hop⟩
      rw [hqeq, Finset.mem_singleton] at hjmem
      exact hjmem
    have hno_below : ∀ j < q, j < C.size → (gateAt C j).op ≠ GateOp.not := by
      intro j hjq hj hop
      have := huniq j hj hop
      omega
    set r : (Fin n → Bool) → Bool := fun x => ((gateAt C q).inputs.map (wireVal n C x)).headD false
    have hr_mono : ∀ {x1 x2 : Fin n → Bool}, (∀ k, x1 k ≤ x2 k) → r x1 ≤ r x2 := by
      intro x1 x2 hx
      dsimp only [r]
      cases hins : (gateAt C q).inputs with
      | nil => simp
      | cons a tl =>
        simp only [List.map_cons, List.headD_cons]
        have halt : a < n + 2 + q := hR q hqlt a (by simp [hins])
        rw [← substNot_eq_below n C hR q hno_below false x1 a halt,
            ← substNot_eq_below n C hR q hno_below false x2 a halt]
        exact substNot_mono n C hF hR hx (le_refl false) a
    set zf := !(r (fun _ => true))
    set Df := substNot C zf
    have hMf := substNot_mono_basis C hF zf
    have hRDf := substNot_readsBack n C hR zf
    let hf' : Fin (n + 2 + Df.size) := ⟨f.val, by rw [substNot_size]; exact f.isLt⟩
    have hand : n - 1 ≤ (and2Of C).card := by
      rw [← substNot_and2_eq C zf]
      apply mono_and2_lower n Df hMf hRDf hf'
      · change wireVal n Df (fun _ => true) f.val = true
        rw [substNot_eq_of_one_not n C hR q hqlt hqnot huniq (fun _ => true) zf rfl f.val,
            hcf, Ffun_ones]
      · intro i
        change wireVal n Df (fun j => decide (j ≠ i)) f.val = false
        have hle_r : r (fun j => decide (j ≠ i)) ≤ r (fun _ => true) :=
          hr_mono (fun k => by simp)
        have hle_z : zf ≤ !(r (fun j => decide (j ≠ i))) := by
          dsimp only [zf]
          cases h1 : r (fun j => decide (j ≠ i)) <;> cases h2 : r (fun _ => true) <;> simp_all
        have hmono_val := substNot_mono n C hF hR (fun k => le_refl (decide (k ≠ i))) hle_z f.val
        have heq_rhs : wireVal n (substNot C (!(r (fun j => decide (j ≠ i)))))
            (fun j => decide (j ≠ i)) f.val = false := by
          rw [substNot_eq_of_one_not n C hR q hqlt hqnot huniq _ _ rfl f.val, hcf, Ffun_hole]
        rw [heq_rhs] at hmono_val
        cases hval : wireVal n Df (fun j => decide (j ≠ i)) f.val with
        | false => rfl
        | true => rw [hval] at hmono_val; exact (hmono_val rfl).symm
    set zg := !(r (fun _ => false))
    set Dg := substNot C zg
    have hMg := substNot_mono_basis C hF zg
    have hRDg := substNot_readsBack n C hR zg
    let hg' : Fin (n + 2 + Dg.size) := ⟨g.val, by rw [substNot_size]; exact g.isLt⟩
    have hor : m - 1 ≤ (or2Of C).card := by
      rw [← substNot_or2_eq C zg]
      apply mono_or2_lower n m owner Dg hMg hRDg hg'
      · change wireVal n Dg (fun _ => false) g.val = false
        rw [substNot_eq_of_one_not n C hR q hqlt hqnot huniq (fun _ => false) zg rfl g.val,
            hcg, Gfun_zeros n m owner hsurj]
      · intro i
        change wireVal n Dg (fun j => decide (owner j = i)) g.val = true
        have hle_r : r (fun _ => false) ≤ r (fun j => decide (owner j = i)) :=
          hr_mono (fun k => by simp)
        have hle_z : (!(r (fun j => decide (owner j = i)))) ≤ zg := by
          dsimp only [zg]
          cases h1 : r (fun _ => false) <;> cases h2 : r (fun j => decide (owner j = i)) <;>
            simp [h1, h2] at hle_r ⊢
          exact hle_r
        have hmono_val := substNot_mono n C hF hR (fun k => le_refl (decide (owner k = i))) hle_z g.val
        have heq_lhs : wireVal n (substNot C (!(r (fun j => decide (owner j = i)))))
            (fun j => decide (owner j = i)) g.val = true := by
          rw [substNot_eq_of_one_not n C hR q hqlt hqnot huniq _ _ rfl g.val, hcg, Gfun_block]
        rw [heq_lhs] at hmono_val
        cases hval : wireVal n Dg (fun j => decide (owner j = i)) g.val with
        | true => rfl
        | false => rw [hval] at hmono_val; exact hmono_val rfl
    omega

theorem main_core (n m : Nat) (owner : Fin n → Fin m) (hm : 2 ≤ m)
    (hsurj : Function.Surjective owner) (C : Circuit) (f g : Fin (n + 2 + C.size))
    (hF : FanInTwo C) (hR : ReadsBack (n + 2) C)
    (hcf : ∀ x : Fin n → Bool, wireVal n C x f.val = Ffun n x)
    (hcg : ∀ x : Fin n → Bool, wireVal n C x g.val = Gfun n m owner x) :
    ((coneOf n C f.val).card ≤ n - 1 →
      m - 1 ≤ (coneOf n C g.val \ coneOf n C f.val).card ∧ n + m - 2 + notCount C ≤ C.size) ∧
    ((coneOf n C g.val).card ≤ n - 1 →
      m - 1 ≤ (coneOf n C f.val \ coneOf n C g.val).card ∧ n + m - 2 + notCount C ≤ C.size) ∧
    (3 ≤ m → n + 1 ≤ (coneOf n C f.val ∪ coneOf n C g.val).card) ∧
    min (n + m - 2) (n + 3) ≤ C.size ∧
    (C.size ≤ n + m - 2 → 0 < notCount C →
      n ≤ (coneOf n C f.val).card ∧ n ≤ (coneOf n C g.val).card ∧
      n + 1 ≤ (coneOf n C f.val ∪ coneOf n C g.val).card ∧ 2 ≤ notCount C ∧ 5 ≤ m) := by
  have hmn : m ≤ n := m_le_n_of_surj n m owner hsurj
  have hc1 : (coneOf n C f.val).card ≤ n - 1 →
      m - 1 ≤ (coneOf n C g.val \ coneOf n C f.val).card ∧ n + m - 2 + notCount C ≤ C.size :=
    bound_of_left_tight n m owner hm hsurj C f.val g.val hF hR hcf hcg
  have hc2 : (coneOf n C g.val).card ≤ n - 1 →
      m - 1 ≤ (coneOf n C f.val \ coneOf n C g.val).card ∧ n + m - 2 + notCount C ≤ C.size :=
    bound_of_right_tight n m owner hm hsurj C f.val g.val hF hR hcf hcg
  have hunion_bin : (coneOf n C f.val ∪ coneOf n C g.val).card + notCount C ≤ C.size := by
    have hsub : coneOf n C f.val ∪ coneOf n C g.val ⊆ binaryOf C := by
      intro j hj
      simp only [Finset.mem_union, coneOf, Finset.mem_filter] at hj
      rcases hj with h | h <;> exact h.1
    have h1 : (coneOf n C f.val ∪ coneOf n C g.val).card ≤ (binaryOf C).card :=
      Finset.card_le_card hsub
    have h2 := binary_add_notCount_le_size C
    omega
  have hc3 : 3 ≤ m → n + 1 ≤ (coneOf n C f.val ∪ coneOf n C g.val).card := by
    intro hm3
    by_cases hl : (coneOf n C f.val).card ≤ n - 1
    · have h1 := (hc1 hl).1
      have hge := cone_ge_n_sub_one n C f.val hF hR (vars_full_f n C f.val hF hR hcf)
      have hu : (coneOf n C f.val ∪ coneOf n C g.val).card =
          (coneOf n C f.val).card + (coneOf n C g.val \ coneOf n C f.val).card := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      omega
    · by_cases hr : (coneOf n C g.val).card ≤ n - 1
      · have h2 := (hc2 hr).1
        have hge := cone_ge_n_sub_one n C g.val hF hR (vars_full_g n m owner hsurj C g.val hF hR hcg)
        have hu : (coneOf n C g.val ∪ coneOf n C f.val).card =
            (coneOf n C g.val).card + (coneOf n C f.val \ coneOf n C g.val).card := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        rw [Finset.union_comm] at hu
        omega
      · exact union_ge_n_add_one_of_both_ge_n n m owner hm hsurj C f.val g.val hF hR hcf hcg
          (by omega) (by omega)
  have hc4 : min (n + m - 2) (n + 3) ≤ C.size := by
    by_cases hh : notCount C ≤ 1
    · have hb := one_layer_bound n m owner hm hsurj C f g hF hR hcf hcg hh
      exact le_trans (min_le_left _ _) (by omega)
    · by_cases hl : (coneOf n C f.val).card ≤ n - 1
      · have hb := (hc1 hl).2
        exact le_trans (min_le_left _ _) (by omega)
      · by_cases hr : (coneOf n C g.val).card ≤ n - 1
        · have hb := (hc2 hr).2
          exact le_trans (min_le_left _ _) (by omega)
        · have hu := union_ge_n_add_one_of_both_ge_n n m owner hm hsurj C f.val g.val hF hR hcf hcg
            (by omega) (by omega)
          exact le_trans (min_le_right _ _) (by omega)
  have hc5 : C.size ≤ n + m - 2 → 0 < notCount C →
      n ≤ (coneOf n C f.val).card ∧ n ≤ (coneOf n C g.val).card ∧
      n + 1 ≤ (coneOf n C f.val ∪ coneOf n C g.val).card ∧ 2 ≤ notCount C ∧ 5 ≤ m := by
    intro hsize hpos
    have hnl : n ≤ (coneOf n C f.val).card := by
      by_contra hlt
      have hb := (hc1 (by omega)).2
      omega
    have hnr : n ≤ (coneOf n C g.val).card := by
      by_contra hlt
      have hb := (hc2 (by omega)).2
      omega
    have hun := union_ge_n_add_one_of_both_ge_n n m owner hm hsurj C f.val g.val hF hR hcf hcg hnl hnr
    have hh2 : 2 ≤ notCount C := by
      by_contra hlt
      have hb := one_layer_bound n m owner hm hsurj C f g hF hR hcf hcg (by omega)
      omega
    refine ⟨hnl, hnr, hun, hh2, ?_⟩
    omega
  exact ⟨hc1, hc2, hc3, hc4, hc5⟩

theorem finset_sdiff_eq_sdiff (d1 d2 : DecidableEq Nat) (A B : Finset Nat) :
    @sdiff (Finset Nat) (@Finset.instSDiff Nat d1) A B =
    @sdiff (Finset Nat) (@Finset.instSDiff Nat d2) A B := by
  ext x
  simp

theorem finset_union_eq_union (d1 d2 : DecidableEq Nat) (A B : Finset Nat) :
    @max (Finset Nat) (@Finset.instMax Nat d1) A B =
    @max (Finset Nat) (@Finset.instMax Nat d2) A B := by
  ext x
  simp

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ (n m : Nat) (owner : Fin n → Fin m), 2 ≤ m → Function.Surjective owner →
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (f g : Fin (n+2+C.size)),
        PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
        (∀ x : Fin n → Bool,
          let values := C.wires (List.ofFn x ++ [false, true])
          values.getD f.val false = (List.ofFn x).all id ∧
          values.getD g.val false = decide (∃ i : Fin m, ∀ j, owner j = i → x j = true)) →
        let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
        let operands := fun j : Nat =>
          if (gate j).op = .not then (gate j).inputs.take 1 else (gate j).inputs
        let edge := fun a b : Nat => ∃ j < C.size, b = n+2+j ∧ a ∈ operands j
        let ancestor := fun a b : Nat => Relation.ReflTransGen edge a b
        let binary := (Finset.range C.size).filter (fun j => (operands j).length = 2)
        let cone := fun v : Nat => binary.filter (fun j => ancestor (n+2+j) v)
        let left := cone f.val
        let right := cone g.val
        let h := PEqualNP.NotBracket.notCount C
        (left.card ≤ n-1 → m-1 ≤ (right \ left).card ∧ n+m-2+h ≤ C.size) ∧
        (right.card ≤ n-1 → m-1 ≤ (left \ right).card ∧ n+m-2+h ≤ C.size) ∧
        (3 ≤ m → n+1 ≤ (left ∪ right).card) ∧ min (n+m-2) (n+3) ≤ C.size ∧
        (C.size ≤ n+m-2 → 0 < h →
          n ≤ left.card ∧ n ≤ right.card ∧ n+1 ≤ (left ∪ right).card ∧ 2 ≤ h ∧ 5 ≤ m) := by
  intro n m owner hm hsurj C f g hF hR hcomp
  have hedge_eq : (fun a b : Nat => ∃ j < C.size, b = n + 2 + j ∧
      a ∈ @ite _ ((gateAt C j).op = GateOp.not) (Classical.propDecidable _)
        ((gateAt C j).inputs.take 1) (gateAt C j).inputs) =
      edgeOf n C := by
    funext a b
    exact propext ⟨fun ⟨j, hj, hb, ha⟩ => ⟨j, hj, hb, by rwa [← operandsOf_eq_ite C j _]⟩,
      fun ⟨j, hj, hb, ha⟩ => ⟨j, hj, hb, by rwa [operandsOf_eq_ite C j _]⟩⟩
  have hcone_eq : ∀ v : Nat,
      @Finset.filter Nat
        (fun j => Relation.ReflTransGen (fun a b => ∃ j < C.size, b = n + 2 + j ∧
          a ∈ @ite _ ((gateAt C j).op = GateOp.not) (Classical.propDecidable _)
            ((gateAt C j).inputs.take 1) (gateAt C j).inputs) (n + 2 + j) v)
        (fun _ => Classical.propDecidable _)
        (@Finset.filter Nat
          (fun j => (@ite _ ((gateAt C j).op = GateOp.not) (Classical.propDecidable _)
            ((gateAt C j).inputs.take 1) (gateAt C j).inputs).length = 2)
          (fun _ => Classical.propDecidable _)
          (Finset.range C.size)) = coneOf n C v := by
    intro v
    ext j
    simp only [coneOf, binaryOf]
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [operandsOf_eq_ite C j _, hedge_eq]
    rfl
  have hcf : ∀ x : Fin n → Bool, wireVal n C x f.val = Ffun n x := fun x => (hcomp x).1
  have hcg : ∀ x : Fin n → Bool, wireVal n C x g.val = Gfun n m owner x := fun x => (hcomp x).2
  have hres := main_core n m owner hm hsurj C f g hF hR hcf hcg
  dsimp only
  rw [hcone_eq f.val, hcone_eq g.val]
  rw [finset_sdiff_eq_sdiff _ instDecidableEqNat (coneOf n C g.val) (coneOf n C f.val)]
  rw [finset_sdiff_eq_sdiff _ instDecidableEqNat (coneOf n C f.val) (coneOf n C g.val)]
  rw [finset_union_eq_union _ instDecidableEqNat (coneOf n C f.val) (coneOf n C g.val)]
  exact hres

end PEqualNP.Outside.L_lib_1575_aux

theorem PEqualNP.Outside.L_lib_1575 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (owner : Fin n → Fin m), 2 ≤ m → Function.Surjective owner →
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (f g : Fin (n+2+C.size)),
    PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
    (∀ x : Fin n → Bool,
      let values := C.wires (List.ofFn x ++ [false, true])
      values.getD f.val false = (List.ofFn x).all id ∧
      values.getD g.val false = decide (∃ i : Fin m, ∀ j, owner j = i → x j = true)) →
    let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
    let operands := fun j : Nat =>
      if (gate j).op = .not then (gate j).inputs.take 1 else (gate j).inputs
    let edge := fun a b : Nat => ∃ j < C.size, b = n+2+j ∧ a ∈ operands j
    let ancestor := fun a b : Nat => Relation.ReflTransGen edge a b
    let binary := (Finset.range C.size).filter (fun j => (operands j).length = 2)
    let cone := fun v : Nat => binary.filter (fun j => ancestor (n+2+j) v)
    let left := cone f.val
    let right := cone g.val
    let h := PEqualNP.NotBracket.notCount C
    (left.card ≤ n-1 → m-1 ≤ (right \ left).card ∧ n+m-2+h ≤ C.size) ∧
    (right.card ≤ n-1 → m-1 ≤ (left \ right).card ∧ n+m-2+h ≤ C.size) ∧
    (3 ≤ m → n+1 ≤ (left ∪ right).card) ∧ min (n+m-2) (n+3) ≤ C.size ∧
    (C.size ≤ n+m-2 → 0 < h →
      n ≤ left.card ∧ n ≤ right.card ∧ n+1 ≤ (left ∪ right).card ∧ 2 ≤ h ∧ 5 ≤ m) := by
  exact PEqualNP.Outside.L_lib_1575_aux.main
