import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1734

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private def decSpec (r budget : Nat) : Prop :=
  ∃ C : Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : Nat, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def wiresAux (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWire x

private theorem wiresAux_length (gs : List Gate) (x : List Bool) :
    (wiresAux gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresAux]
  | cons g gs ih =>
    change (wiresAux gs (stepWire x g)).length = x.length + (gs.length + 1)
    rw [ih (stepWire x g), stepWire, List.length_append, List.length_singleton]
    omega

private theorem wiresAux_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresAux (gs1 ++ gs2) x = wiresAux gs2 (wiresAux gs1 x) := by
  simp [wiresAux, List.foldl_append]

private theorem getD_append_left_lt {α : Type} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem wiresAux_getD_prefix (gs : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length) :
    (wiresAux gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (wiresAux gs (stepWire x g)).getD w false = x.getD w false
    have hw' : w < (stepWire x g).length := by
      rw [stepWire, List.length_append, List.length_singleton]
      omega
    rw [ih (stepWire x g) hw', stepWire, getD_append_left_lt _ _ _ _ hw]

private theorem wires_getD_input (C : Circuit) (x : List Bool) (w : Nat) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false :=
  wiresAux_getD_prefix C.gates x w hw

private theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : Nat)
    (hj : j < C.gates.length) (hrb : ReadsBack x.length C) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2, h1]
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate]
  let pref := wiresAux (C.gates.take j) x
  have hplen : pref.length = x.length + j := by
    rw [wiresAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hwires : C.wires x = wiresAux (C.gates.drop (j + 1)) (stepWire pref C.gates[j]) := by
    change wiresAux C.gates x = _
    conv_lhs => rw [hsplit]
    rw [wiresAux_append]
    rfl
  have hlt : x.length + j < (stepWire pref C.gates[j]).length := by
    rw [stepWire, List.length_append, List.length_singleton, hplen]
    omega
  rw [hwires, wiresAux_getD_prefix _ _ _ hlt]
  have hstep : (stepWire pref C.gates[j]).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => pref.getD i false) := by
    rw [← hplen, stepWire, getD_append_eq]
  rw [hstep]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < x.length + j := by
    have := hrb j hj i
    rw [hgate] at this
    exact this hi
  have hi_pref : i < pref.length := by omega
  have hi_step : i < (stepWire pref C.gates[j]).length := by
    rw [stepWire, List.length_append, List.length_singleton]
    omega
  rw [wiresAux_getD_prefix _ _ _ hi_step, stepWire, getD_append_left_lt _ _ _ _ hi_pref]

private def strongDec (r budget : Nat) : Prop :=
  ∃ (gs : List Gate) (wire : Fin (2 ^ r) → Nat),
    gs.length ≤ budget ∧
    (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ReadsBack (2 * r) ⟨gs, 0⟩ ∧
    (∀ x, wire x < 2 * r + gs.length) ∧
    (∀ x : Fin (2 ^ r), ∀ i : Fin (2 * r),
      (wiresAux gs (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD (wire x) false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)))

private theorem strongDec_imp_dec {r b : Nat} (h : strongDec r b) : decSpec r b := by
  obtain ⟨gs, wire, hlen, hgates, _, _, heval⟩ := h
  exact ⟨⟨gs, 0⟩, hlen, hgates, fun x => ⟨wire x, heval x⟩⟩

private theorem or_all_false (gs : List Gate) (x : List Bool)
    (hor : ∀ g ∈ gs, g.op = GateOp.or)
    (hx : ∀ w, x.getD w false = false) :
    ∀ w, (wiresAux gs x).getD w false = false := by
  induction gs generalizing x with
  | nil => exact hx
  | cons g gs ih =>
    apply ih (stepWire x g) (fun g' hg' => hor g' (by simp [hg']))
    intro w
    dsimp only [stepWire]
    by_cases hw : w < x.length
    · rw [getD_append_left_lt _ _ _ _ hw, hx]
    · by_cases hweq : w = x.length
      · subst hweq
        rw [getD_append_eq, hor g (by simp)]
        simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq]
        rintro _ ⟨i, _, rfl⟩
        rw [hx i]; decide
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl

private def mapWire (oldIn newIn inOff gateOff : Nat) (w : Nat) : Nat :=
  if w < oldIn then inOff + w else gateOff + (w - oldIn)

private def mapGate (oldIn newIn inOff gateOff : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (mapWire oldIn newIn inOff gateOff)⟩

private theorem wiresAux_map (oldIn newIn inOff gateOff : Nat) (gs : List Gate)
    (x y : List Bool) (hx : x.length = oldIn) (hy : y.length = gateOff)
    (hin : inOff + oldIn ≤ gateOff)
    (hrb : ReadsBack oldIn ⟨gs, 0⟩)
    (hmatch : ∀ u < oldIn, y.getD (inOff + u) false = x.getD u false) :
    ∀ w < oldIn + gs.length,
      (wiresAux (gs.map (mapGate oldIn newIn inOff gateOff)) y).getD
        (mapWire oldIn newIn inOff gateOff w) false =
      (wiresAux gs x).getD w false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro w hw
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [List.map_nil, wiresAux, List.foldl_nil, mapWire, hw, ↓reduceIte]
    exact hmatch w hw
  | append_singleton gs g ih =>
    have hrb_pre : ReadsBack oldIn ⟨gs, 0⟩ := by
      intro j hj i hi
      have h := hrb j (by dsimp only; simp only [List.length_append, List.length_singleton]; dsimp only at hj; omega) i
      have hg : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp only [gateAt]
        exact getD_append_left_lt gs [g] j _ hj
      rw [hg] at h
      exact h hi
    have hih := ih hrb_pre
    intro w hw
    simp only [List.length_append, List.length_singleton] at hw
    rw [List.map_append, List.map_singleton, wiresAux_append, wiresAux_append]
    let py := wiresAux (gs.map (mapGate oldIn newIn inOff gateOff)) y
    let px := wiresAux gs x
    have hpy_len : py.length = gateOff + gs.length := by
      rw [wiresAux_length, hy, List.length_map]
    have hpx_len : px.length = oldIn + gs.length := by
      rw [wiresAux_length, hx]
    by_cases hlt : w < oldIn + gs.length
    · have hmw_lt : mapWire oldIn newIn inOff gateOff w < py.length := by
        dsimp only [mapWire]
        split_ifs <;> omega
      have hpw : w < px.length := by omega
      change (wiresAux [mapGate oldIn newIn inOff gateOff g] py).getD (mapWire oldIn newIn inOff gateOff w) false =
        (wiresAux [g] px).getD w false
      rw [wiresAux_getD_prefix _ py _ hmw_lt, wiresAux_getD_prefix _ px _ hpw]
      exact hih w hlt
    · have hweq : w = oldIn + gs.length := by omega
      subst hweq
      have hmw : mapWire oldIn newIn inOff gateOff (oldIn + gs.length) = gateOff + gs.length := by
        simp [mapWire]
      rw [hmw]
      change (stepWire py (mapGate oldIn newIn inOff gateOff g)).getD (gateOff + gs.length) false =
        (stepWire px g).getD (oldIn + gs.length) false
      rw [← hpy_len, ← hpx_len, stepWire, stepWire, getD_append_eq, getD_append_eq]
      dsimp only [mapGate]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      have hu_lt : u < oldIn + gs.length := by
        have h := hrb gs.length (by simp) u
        have hg : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
          simp only [gateAt]
          exact getD_append_eq gs g _
        rw [hg] at h
        exact h hu
      exact hih u hu_lt

private inductive BTree where
  | leaf : BTree
  | node : BTree → BTree → BTree

private def BTree.leaves : BTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

private def BTree.cost : BTree → Nat
  | .leaf => 0
  | .node l r => l.cost + r.cost + 2 ^ (l.leaves + r.leaves)

private theorem btree_leaves_pos (t : BTree) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node l r ihl ihr => simp only [BTree.leaves]; omega

private theorem testBit_mod_two_pow (x a i : Nat) (hi : i < a) :
    Nat.testBit (x % 2 ^ a) i = Nat.testBit x i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_div_two_pow (x a i : Nat) :
    Nat.testBit (x / 2 ^ a) i = Nat.testBit x (a + i) := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

private theorem strongDec_of_btree (t : BTree) : strongDec t.leaves t.cost := by
  induction t with
  | leaf =>
    refine ⟨[], fun x => x.val, by simp [BTree.cost], by simp,
      fun j hj => by simp at hj, fun x => by have hx : x.val < 2 ^ 1 := x.isLt; simp [BTree.leaves]; omega, ?_⟩
    intro x i
    fin_cases x <;> fin_cases i <;> rfl
  | node t1 t2 ih1 ih2 =>
    obtain ⟨gs1, w1, hlen1, hgates1, hrb1, hw1, hev1⟩ := ih1
    obtain ⟨gs2, w2, hlen2, hgates2, hrb2, hw2, hev2⟩ := ih2
    let r1 := t1.leaves
    let r2 := t2.leaves
    let r := r1 + r2
    have hr_eq : (BTree.node t1 t2).leaves = r := rfl
    let m1 := mapWire (2 * r1) (2 * r) 0 (2 * r)
    let m2 := mapWire (2 * r2) (2 * r) (2 * r1) (2 * r + gs1.length)
    let gs1' := gs1.map (mapGate (2 * r1) (2 * r) 0 (2 * r))
    let gs2' := gs2.map (mapGate (2 * r2) (2 * r) (2 * r1) (2 * r + gs1.length))
    let comb : List Gate := List.ofFn fun x : Fin (2 ^ r) =>
      let x1 : Fin (2 ^ r1) := ⟨x.val % 2 ^ r1, Nat.mod_lt _ (Nat.two_pow_pos r1)⟩
      let x2 : Fin (2 ^ r2) := ⟨x.val / 2 ^ r1,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.pow_add 2 r1 r2))⟩
      ⟨GateOp.or, [m1 (w1 x1), m2 (w2 x2)]⟩
    let gs := gs1' ++ gs2' ++ comb
    let wire : Fin (2 ^ (BTree.node t1 t2).leaves) → Nat := fun x => 2 * r + gs1.length + gs2.length + x.val
    have hgs1'_len : gs1'.length = gs1.length := List.length_map _
    have hgs2'_len : gs2'.length = gs2.length := List.length_map _
    have hcomb_len : comb.length = 2 ^ r := by simp [comb]
    have hgs_len : gs.length = gs1.length + gs2.length + 2 ^ r := by
      simp only [gs, List.length_append, hgs1'_len, hgs2'_len, hcomb_len]
    have hm1_lt : ∀ u < 2 * r1 + gs1.length, m1 u < 2 * r + gs1.length := by
      intro u hu; dsimp only [m1, mapWire, r]; split_ifs <;> omega
    have hm2_lt : ∀ u < 2 * r2 + gs2.length, m2 u < 2 * r + gs1.length + gs2.length := by
      intro u hu; dsimp only [m2, mapWire, r]; split_ifs <;> omega
    have hrb_gs : ReadsBack (2 * r) ⟨gs, 0⟩ := by
      intro j hj u hu
      simp only [gs, List.length_append, hgs1'_len, hgs2'_len, hcomb_len] at hj
      by_cases hj1 : j < gs1.length
      · have hget : gateAt ⟨gs, 0⟩ j = mapGate (2 * r1) (2 * r) 0 (2 * r) (gateAt ⟨gs1, 0⟩ j) := by
          simp only [gateAt, gs]
          rw [List.append_assoc, getD_append_left_lt _ _ _ _ (by rw [hgs1'_len]; exact hj1)]
          simp only [List.getD_eq_getElem?_getD, gs1', List.getElem?_map,
            List.getElem?_eq_getElem hj1, Option.map_some, Option.getD_some]
        rw [hget] at hu
        simp only [mapGate, List.mem_map] at hu
        obtain ⟨u0, hu0, rfl⟩ := hu
        have hu0_lt : u0 < 2 * r1 + j := hrb1 j hj1 u0 hu0
        dsimp only [mapWire, r]; split_ifs <;> omega
      · by_cases hj2 : j < gs1.length + gs2.length
        · have hj2' : j - gs1.length < gs2.length := by omega
          have hget : gateAt ⟨gs, 0⟩ j =
              mapGate (2 * r2) (2 * r) (2 * r1) (2 * r + gs1.length) (gateAt ⟨gs2, 0⟩ (j - gs1.length)) := by
            simp only [gateAt, gs]
            rw [getD_append_left_lt _ _ _ _ (by simp [hgs1'_len, hgs2'_len]; omega)]
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [hgs1'_len]; omega), hgs1'_len]
            simp only [gs2', List.getElem?_map, List.getElem?_eq_getElem hj2',
              Option.map_some, Option.getD_some]
          rw [hget] at hu
          simp only [mapGate, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hu0_lt : u0 < 2 * r2 + (j - gs1.length) := hrb2 (j - gs1.length) hj2' u0 hu0
          dsimp only [mapWire, r]; split_ifs <;> omega
        · have hj3 : j - (gs1.length + gs2.length) < 2 ^ r := by omega
          let x : Fin (2 ^ r) := ⟨j - (gs1.length + gs2.length), hj3⟩
          have hget : gateAt ⟨gs, 0⟩ j = comb[x.val]'(by rw [hcomb_len]; exact x.isLt) := by
            simp only [gateAt, gs, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp [hgs1'_len, hgs2'_len]; omega)]
            simp only [List.length_append, hgs1'_len, hgs2'_len]
            rw [List.getElem?_eq_getElem (by rw [hcomb_len]; exact hj3)]
            rfl
          rw [hget] at hu
          simp only [comb, List.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · have := hm1_lt _ (hw1 ⟨x.val % 2 ^ r1, Nat.mod_lt _ (Nat.two_pow_pos r1)⟩); omega
          · have := hm2_lt _ (hw2 ⟨x.val / 2 ^ r1,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.pow_add 2 r1 r2))⟩); omega
    refine ⟨gs, wire, ?_, ?_, hrb_gs, ?_, ?_⟩
    · change gs.length ≤ t1.cost + t2.cost + 2 ^ r
      rw [hgs_len]; omega
    · intro g hg
      simp only [gs, List.mem_append] at hg
      rcases hg with (hg1 | hg2) | hg3
      · simp only [gs1', List.mem_map] at hg1
        obtain ⟨g0, hg0, rfl⟩ := hg1
        obtain ⟨hop, hlen⟩ := hgates1 g0 hg0
        exact ⟨hop, by simp [mapGate, hlen]⟩
      · simp only [gs2', List.mem_map] at hg2
        obtain ⟨g0, hg0, rfl⟩ := hg2
        obtain ⟨hop, hlen⟩ := hgates2 g0 hg0
        exact ⟨hop, by simp [mapGate, hlen]⟩
      · simp only [comb, List.mem_ofFn] at hg3
        obtain ⟨x, rfl⟩ := hg3
        exact ⟨rfl, by simp⟩
    · intro x
      have hx : x.val < 2 ^ r := x.isLt
      change 2 * r + gs1.length + gs2.length + x.val < 2 * r + gs.length
      rw [hgs_len]; omega
    · intro x i
      let inp := List.ofFn (fun h : Fin (2 * (BTree.node t1 t2).leaves) => decide (h = i))
      have hinp_len : inp.length = 2 * r := by simp [inp, hr_eq]
      have hinp_get : ∀ u < 2 * r, inp.getD u false = decide (u = i.val) := by
        intro u hu
        have hu' : u < inp.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu']
        simp [inp, Fin.ext_iff]
      let x1 : Fin (2 ^ r1) := ⟨x.val % 2 ^ r1, Nat.mod_lt _ (Nat.two_pow_pos r1)⟩
      let x2 : Fin (2 ^ r2) := ⟨x.val / 2 ^ r1,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.pow_add 2 r1 r2))⟩
      have hCrb : ReadsBack inp.length ⟨gs, 0⟩ := by rw [hinp_len]; exact hrb_gs
      let jx := gs1.length + gs2.length + x.val
      have hxlt : x.val < 2 ^ r := x.isLt
      have hjx_lt : jx < gs.length := by rw [hgs_len]; dsimp only [jx]; omega
      have hwire_eq : inp.length + jx = wire x := by rw [hinp_len]; dsimp only [jx, wire]; omega
      have hgate_jx : gateAt ⟨gs, 0⟩ jx = ⟨GateOp.or, [m1 (w1 x1), m2 (w2 x2)]⟩ := by
        simp only [gateAt, gs, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [hgs1'_len, hgs2'_len, jx])]
        simp only [List.length_append, hgs1'_len, hgs2'_len, jx, Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem (by rw [hcomb_len]; exact hxlt)]
        simp [comb, x1, x2]
      have hgw := wires_getD_gate ⟨gs, 0⟩ inp jx hjx_lt hCrb
      rw [hwire_eq, hgate_jx] at hgw
      change ((⟨gs, 0⟩ : Circuit).wires inp).getD (wire x) false = _
      rw [hgw]
      simp only [List.map, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      let wA := wiresAux gs1' inp
      let wB := wiresAux gs2' wA
      have hwA_len : wA.length = 2 * r + gs1.length := by
        rw [wiresAux_length, hinp_len, hgs1'_len]
      have hwB_len : wB.length = 2 * r + gs1.length + gs2.length := by
        rw [wiresAux_length, hwA_len, hgs2'_len]
      have htot : (⟨gs, 0⟩ : Circuit).wires inp = wiresAux comb wB := by
        change wiresAux (gs1' ++ gs2' ++ comb) inp = _
        rw [wiresAux_append, wiresAux_append]
      have hv1 : ((⟨gs, 0⟩ : Circuit).wires inp).getD (m1 (w1 x1)) false = wA.getD (m1 (w1 x1)) false := by
        rw [htot, wiresAux_getD_prefix comb wB _ (by have := hm1_lt _ (hw1 x1); omega),
            wiresAux_getD_prefix gs2' wA _ (by have := hm1_lt _ (hw1 x1); omega)]
      have hv2 : ((⟨gs, 0⟩ : Circuit).wires inp).getD (m2 (w2 x2)) false = wB.getD (m2 (w2 x2)) false := by
        rw [htot, wiresAux_getD_prefix comb wB _ (by have := hm2_lt _ (hw2 x2); omega)]
      rw [hv1, hv2]
      by_cases hi1 : i.val < 2 * r1
      · let i1 : Fin (2 * r1) := ⟨i.val, hi1⟩
        let inp1 := List.ofFn (fun h : Fin (2 * r1) => decide (h = i1))
        have h1eq : wA.getD (m1 (w1 x1)) false = (wiresAux gs1 inp1).getD (w1 x1) false := by
          apply wiresAux_map (2 * r1) (2 * r) 0 (2 * r) gs1 inp1 inp (by simp [inp1]) hinp_len (by omega) hrb1
          · intro u hu
            rw [Nat.zero_add, hinp_get u (by omega)]
            have hu' : u < inp1.length := by simp [inp1, hu]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu']
            simp [inp1, i1, Fin.ext_iff]
          · exact hw1 x1
        have h2eq : wB.getD (m2 (w2 x2)) false = (wiresAux gs2 (List.replicate (2 * r2) false)).getD (w2 x2) false := by
          apply wiresAux_map (2 * r2) (2 * r) (2 * r1) (2 * r + gs1.length) gs2
            (List.replicate (2 * r2) false) wA (by simp) hwA_len (by omega) hrb2
          · intro u hu
            rw [wiresAux_getD_prefix gs1' inp _ (by omega), hinp_get (2 * r1 + u) (by omega)]
            have hne : ¬ (2 * r1 + u = i.val) := by omega
            simp [hne]
          · exact hw2 x2
        have h2f : (wiresAux gs2 (List.replicate (2 * r2) false)).getD (w2 x2) false = false :=
          or_all_false gs2 _ (fun g hg => (hgates2 g hg).1) (fun w => by
            simp only [List.getD_eq_getElem?_getD]
            by_cases hw : w < 2 * r2
            · rw [List.getElem?_eq_getElem (by simp [hw])]; simp
            · rw [List.getElem?_eq_none (by simp; omega)]; rfl) _
        rw [h1eq, h2eq, h2f, Bool.or_false, hev1 x1 i1]
        have htb : Nat.testBit x1.val (i1.val / 2) = Nat.testBit x.val (i.val / 2) :=
          testBit_mod_two_pow x.val r1 (i.val / 2) (by omega)
        rw [htb]
      · let i2 : Fin (2 * r2) := ⟨i.val - 2 * r1, by have := i.isLt; omega⟩
        let inp2 := List.ofFn (fun h : Fin (2 * r2) => decide (h = i2))
        have h1eq : wA.getD (m1 (w1 x1)) false = (wiresAux gs1 (List.replicate (2 * r1) false)).getD (w1 x1) false := by
          apply wiresAux_map (2 * r1) (2 * r) 0 (2 * r) gs1
            (List.replicate (2 * r1) false) inp (by simp) hinp_len (by omega) hrb1
          · intro u hu
            rw [Nat.zero_add, hinp_get u (by omega)]
            have hne : ¬ (u = i.val) := by omega
            simp [hne]
          · exact hw1 x1
        have h1f : (wiresAux gs1 (List.replicate (2 * r1) false)).getD (w1 x1) false = false :=
          or_all_false gs1 _ (fun g hg => (hgates1 g hg).1) (fun w => by
            simp only [List.getD_eq_getElem?_getD]
            by_cases hw : w < 2 * r1
            · rw [List.getElem?_eq_getElem (by simp [hw])]; simp
            · rw [List.getElem?_eq_none (by simp; omega)]; rfl) _
        have h2eq : wB.getD (m2 (w2 x2)) false = (wiresAux gs2 inp2).getD (w2 x2) false := by
          apply wiresAux_map (2 * r2) (2 * r) (2 * r1) (2 * r + gs1.length) gs2 inp2 wA
            (by simp [inp2]) hwA_len (by omega) hrb2
          · intro u hu
            rw [wiresAux_getD_prefix gs1' inp _ (by omega), hinp_get (2 * r1 + u) (by omega)]
            have hu' : u < inp2.length := by simp [inp2, hu]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu']
            simp only [inp2, List.getElem_ofFn, Option.getD_some, Fin.ext_iff, i2]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          · exact hw2 x2
        rw [h1eq, h1f, Bool.false_or, h2eq, hev2 x2 i2]
        have hdiv : r1 + i2.val / 2 = i.val / 2 := by dsimp only [i2]; omega
        have hmod : i2.val % 2 = i.val % 2 := by dsimp only [i2]; omega
        have htb : Nat.testBit x2.val (i2.val / 2) = Nat.testBit x.val (i.val / 2) := by
          dsimp only [x2]
          rw [testBit_div_two_pow, hdiv]
        rw [htb, hmod]

private theorem card_filter_bits (k : Nat) (P : Fin k → Option Bool) :
    (Finset.univ.filter fun x : Fin (2 ^ k) =>
      ∀ c : Fin k, ∀ b : Bool, P c = some b → Nat.testBit x.val c.val = b).card =
    2 ^ (k - (Finset.univ.filter fun c : Fin k => (P c).isSome).card) := by
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun x : Fin 1 =>
        ∀ c : Fin 0, ∀ b : Bool, P c = some b → Nat.testBit x.val c.val = b) = Finset.univ := by
      ext x; simp
    simp [h1]
  | succ k ih =>
    let P' : Fin k → Option Bool := fun c => P c.succ
    let S := Finset.univ.filter fun x : Fin (2 ^ (k + 1)) =>
      ∀ c : Fin (k + 1), ∀ b : Bool, P c = some b → Nat.testBit x.val c.val = b
    let S' := Finset.univ.filter fun y : Fin (2 ^ k) =>
      ∀ c : Fin k, ∀ b : Bool, P' c = some b → Nat.testBit y.val c.val = b
    let ev : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun y =>
      ⟨2 * y.val, by have := y.isLt; rw [Nat.pow_succ]; omega⟩
    let od : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun y =>
      ⟨2 * y.val + 1, by have := y.isLt; rw [Nat.pow_succ]; omega⟩
    have hev_inj : Function.Injective ev := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [ev] at this; omega)
    have hod_inj : Function.Injective od := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [od] at this; omega)
    have hdisj : Disjoint (S'.image ev) (S'.image od) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image] at hz1 hz2
      obtain ⟨a, _, ha⟩ := hz1
      obtain ⟨b, _, hb⟩ := hz2
      have := congrArg Fin.val (ha.trans hb.symm)
      dsimp [ev, od] at this
      omega
    have htb_ev : ∀ (y : Fin (2 ^ k)) (c : Fin (k + 1)),
        Nat.testBit (ev y).val c.val =
          if h0 : c.val = 0 then false else Nat.testBit y.val (c.val - 1) := by
      intro y c
      dsimp only [ev]
      cases hc : c.val with
      | zero => simp [Nat.testBit_zero]
      | succ c' =>
        rw [Nat.testBit_succ]
        have hdiv : 2 * y.val / 2 = y.val := by omega
        simp [hdiv]
    have htb_od : ∀ (y : Fin (2 ^ k)) (c : Fin (k + 1)),
        Nat.testBit (od y).val c.val =
          if h0 : c.val = 0 then true else Nat.testBit y.val (c.val - 1) := by
      intro y c
      dsimp only [od]
      cases hc : c.val with
      | zero => simp [Nat.testBit_zero]
      | succ c' =>
        have : 2 * y.val + 1 = 2 * y.val + 1 := rfl
        rw [Nat.testBit_succ]
        have hdiv : (2 * y.val + 1) / 2 = y.val := by omega
        simp [hdiv]
    have hPcard : (Finset.univ.filter fun c : Fin (k + 1) => (P c).isSome).card =
        (if (P 0).isSome then 1 else 0) +
        (Finset.univ.filter fun c : Fin k => (P' c).isSome).card := by
      let A := Finset.univ.filter fun c : Fin (k + 1) => (P c).isSome
      let B := (Finset.univ.filter fun c : Fin k => (P' c).isSome).image Fin.succ
      have hBcard : B.card = (Finset.univ.filter fun c : Fin k => (P' c).isSome).card :=
        Finset.card_image_of_injective _ (Fin.succ_injective k)
      have h0notB : (0 : Fin (k + 1)) ∉ B := by
        simp [B]
      by_cases h0 : (P 0).isSome
      · have hAeq : A = insert 0 B := by
          ext c
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          cases c using Fin.cases with
          | zero => simp [h0]
          | succ c' => simp [P']
        change A.card = _
        rw [hAeq, Finset.card_insert_of_notMem h0notB, hBcard, if_pos h0]
        omega
      · have hAeq : A = B := by
          ext c
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases c using Fin.cases with
          | zero => simp [h0]
          | succ c' => simp [P']
        change A.card = _
        rw [hAeq, hBcard, if_neg h0, Nat.zero_add]
    have hP'le : (Finset.univ.filter fun c : Fin k => (P' c).isSome).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    have hmem_ev : ∀ y : Fin (2 ^ k), ev y ∈ S ↔ (∀ b, P 0 = some b → false = b) ∧ y ∈ S' := by
      intro y
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun b hb => ?_, fun c b hb => ?_⟩
        · have := h 0 b hb; rwa [htb_ev] at this
        · have := h c.succ b hb; rw [htb_ev] at this; simpa using this
      · rintro ⟨h0, h'⟩ c b hb
        cases c using Fin.cases with
        | zero => rw [htb_ev]; simpa using h0 b hb
        | succ c' => rw [htb_ev]; simpa using h' c' b hb
    have hmem_od : ∀ y : Fin (2 ^ k), od y ∈ S ↔ (∀ b, P 0 = some b → true = b) ∧ y ∈ S' := by
      intro y
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun b hb => ?_, fun c b hb => ?_⟩
        · have := h 0 b hb; rwa [htb_od] at this
        · have := h c.succ b hb; rw [htb_od] at this; simpa using this
      · rintro ⟨h0, h'⟩ c b hb
        cases c using Fin.cases with
        | zero => rw [htb_od]; simpa using h0 b hb
        | succ c' => rw [htb_od]; simpa using h' c' b hb
    have hcover : ∀ x : Fin (2 ^ (k + 1)),
        (∃ y : Fin (2 ^ k), ev y = x) ∨ (∃ y : Fin (2 ^ k), od y = x) := by
      intro x
      let y : Fin (2 ^ k) := ⟨x.val / 2, by have hx := lt_of_lt_of_eq x.isLt (Nat.pow_succ 2 k); omega⟩
      by_cases hp : x.val % 2 = 0
      · left; exact ⟨y, Fin.ext (by dsimp [ev, y]; omega)⟩
      · right; exact ⟨y, Fin.ext (by dsimp [od, y]; omega)⟩
    cases hP0 : P 0 with
    | none =>
      have hSeq : S = S'.image ev ∪ S'.image od := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          rcases hcover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
          · left; exact ⟨y, ((hmem_ev y).mp hx).2, rfl⟩
          · right; exact ⟨y, ((hmem_od y).mp hx).2, rfl⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact (hmem_ev y).mpr ⟨fun _ hb => by rw [hP0] at hb; exact absurd hb (by simp), hy⟩
          · exact (hmem_od y).mpr ⟨fun _ hb => by rw [hP0] at hb; exact absurd hb (by simp), hy⟩
      change S.card = _
      rw [hSeq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hev_inj,
          Finset.card_image_of_injective _ hod_inj,
          ih P', hPcard, hP0]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hexp : k + 1 - (Finset.univ.filter fun c : Fin k => (P' c).isSome).card =
          (k - (Finset.univ.filter fun c : Fin k => (P' c).isSome).card) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega
    | some b0 =>
      cases b0 with
      | false =>
        have hSeq : S = S'.image ev := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · intro hx
            rcases hcover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
            · exact ⟨y, ((hmem_ev y).mp hx).2, rfl⟩
            · have := ((hmem_od y).mp hx).1 false hP0
              exact Bool.noConfusion this
          · rintro ⟨y, hy, rfl⟩
            exact (hmem_ev y).mpr ⟨fun b hb => by rw [hP0] at hb; cases hb; rfl, hy⟩
        change S.card = _
        rw [hSeq, Finset.card_image_of_injective _ hev_inj, ih P', hPcard, hP0]
        simp only [Option.isSome_some, ↓reduceIte]
        congr 1; omega
      | true =>
        have hSeq : S = S'.image od := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · intro hx
            rcases hcover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
            · have := ((hmem_ev y).mp hx).1 true hP0
              exact Bool.noConfusion this
            · exact ⟨y, ((hmem_od y).mp hx).2, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            exact (hmem_od y).mpr ⟨fun b hb => by rw [hP0] at hb; cases hb; rfl, hy⟩
        change S.card = _
        rw [hSeq, Finset.card_image_of_injective _ hod_inj, ih P', hPcard, hP0]
        simp only [Option.isSome_some, ↓reduceIte]
        congr 1; omega

private def wordOf (k : Nat) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun l : Fin (2 * k) =>
    Nat.testBit x.val (l.val / 2) = decide (l.val % 2 = 1)

private theorem card_extensions {k : Nat} (S : Finset (Fin (2 * k)))
    (hcons : ∃ x : Fin (2 ^ k), S ⊆ wordOf k x) :
    S.card ≤ k ∧
    (Finset.univ.filter fun x : Fin (2 ^ k) => S ⊆ wordOf k x).card = 2 ^ (k - S.card) := by
  classical
  obtain ⟨x0, hx0⟩ := hcons
  let coord : Fin (2 * k) → Fin k := fun l => ⟨l.val / 2, by have := l.isLt; omega⟩
  have hinj : Set.InjOn coord (S : Set (Fin (2 * k))) := by
    intro a ha b hb heq
    have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val heq
    have ha' := hx0 ha
    have hb' := hx0 hb
    simp only [wordOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
    have hmod : decide (a.val % 2 = 1) = decide (b.val % 2 = 1) := by
      rw [← ha', ← hb', hdiv]
    have hmod' : a.val % 2 = b.val % 2 := by
      have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
      have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at hmod ⊢
    exact Fin.ext (by omega)
  have hS_le : S.card ≤ k := by
    calc S.card = (S.image coord).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by rw [Finset.card_univ, Fintype.card_fin]
  let P : Fin k → Option Bool := fun c =>
    if h : ∃ l ∈ S, coord l = c then some (decide (h.choose.val % 2 = 1)) else none
  have hPcard : (Finset.univ.filter fun c : Fin k => (P c).isSome).card = S.card := by
    have heq : (Finset.univ.filter fun c : Fin k => (P c).isSome) = S.image coord := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
      split_ifs with h <;> simp [h]
    rw [heq, Finset.card_image_of_injOn hinj]
  have hfeq : (Finset.univ.filter fun x : Fin (2 ^ k) => S ⊆ wordOf k x) =
      (Finset.univ.filter fun x : Fin (2 ^ k) =>
        ∀ c : Fin k, ∀ b : Bool, P c = some b → Nat.testBit x.val c.val = b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx c b hb
      dsimp only [P] at hb
      split_ifs at hb with h
      injection hb with hb'
      subst hb'
      have hlS := h.choose_spec.1
      have hlc : h.choose.val / 2 = c.val := congrArg Fin.val h.choose_spec.2
      have hmem := hx hlS
      simp only [wordOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rwa [← hlc]
    · intro hx l hl
      simp only [wordOf, Finset.mem_filter, Finset.mem_univ, true_and]
      have hex : ∃ l' ∈ S, coord l' = coord l := ⟨l, hl, rfl⟩
      have huniq : hex.choose = l := hinj hex.choose_spec.1 hl hex.choose_spec.2
      have hP : P (coord l) = some (decide (l.val % 2 = 1)) := by
        simp only [P, hex, ↓reduceDIte, huniq]
      exact hx (coord l) (decide (l.val % 2 = 1)) hP
  refine ⟨hS_le, ?_⟩
  rw [hfeq, card_filter_bits k P, hPcard]

private inductive LTree (L : Type) (s : Nat) where
  | leaf (l : L) : LTree L s
  | node (g : Fin s) (A : Finset L) (left right : LTree L s) : LTree L s

private def LTree.shape {L : Type} {s : Nat} : LTree L s → BTree
  | .leaf _ => .leaf
  | .node _ _ l r => .node l.shape r.shape

private def LTree.gateList {L : Type} {s : Nat} : LTree L s → List (Fin s)
  | .leaf _ => []
  | .node g _ l r => g :: (l.gateList ++ r.gateList)

private def LTree.setsOf {L : Type} {s : Nat} (g0 : Fin s) : LTree L s → List (Finset L)
  | .leaf _ => []
  | .node g A l r => (if g = g0 then [A] else []) ++ l.setsOf g0 ++ r.setsOf g0

private def LTree.nodes {L : Type} {s : Nat} : LTree L s → List (Fin s × Finset L)
  | .leaf _ => []
  | .node g A l r => (g, A) :: (l.nodes ++ r.nodes)

private def LTree.valid {L : Type} [DecidableEq L] {s : Nat} (supp : Fin s → Finset L) :
    LTree L s → Finset L → Prop
  | .leaf l, S => S = {l}
  | .node g A l r, S =>
    A = S ∧ S ⊆ supp g ∧
    (∀ g' ∈ l.gateList, g'.val < g.val) ∧
    (∀ g' ∈ r.gateList, g'.val < g.val) ∧
    ∃ S1 S2 : Finset L, S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧
      l.valid supp S1 ∧ r.valid supp S2

private theorem ltree_leaves_eq {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) :
    t.shape.leaves = S.card := by
  induction t generalizing S with
  | leaf l =>
    simp only [LTree.valid] at hv
    subst hv
    simp [LTree.shape, BTree.leaves]
  | node g A l r ihl ihr =>
    obtain ⟨_, _, _, _, S1, S2, _, _, hdisj, hun, hvl, hvr⟩ := hv
    simp only [LTree.shape, BTree.leaves]
    rw [ihl hvl, ihr hvr, ← hun, Finset.card_union_of_disjoint hdisj]

private theorem ltree_nodes_len {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) :
    t.nodes.length + 1 = S.card := by
  induction t generalizing S with
  | leaf l =>
    simp only [LTree.valid] at hv
    subst hv
    simp [LTree.nodes]
  | node g A l r ihl ihr =>
    obtain ⟨_, _, _, _, S1, S2, _, _, hdisj, hun, hvl, hvr⟩ := hv
    have hl := ihl hvl
    have hr := ihr hvr
    simp only [LTree.nodes, List.length_cons, List.length_append]
    rw [← hun, Finset.card_union_of_disjoint hdisj]
    omega

private theorem ltree_mem_nodes_sub {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) :
    ∀ p ∈ t.nodes, 2 ≤ p.2.card ∧ p.2 ⊆ S ∧ p.2 ⊆ supp p.1 ∧ p.1 ∈ t.gateList := by
  induction t generalizing S with
  | leaf l => intro p hp; simp [LTree.nodes] at hp
  | node g A l r ihl ihr =>
    obtain ⟨rfl, hsub, _, _, S1, S2, hne1, hne2, hdisj, hun, hvl, hvr⟩ := hv
    intro p hp
    simp only [LTree.nodes, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hpl | hpr
    · refine ⟨?_, Finset.Subset.rfl, hsub, by simp [LTree.gateList]⟩
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      have h1 := Finset.Nonempty.card_pos hne1
      have h2 := Finset.Nonempty.card_pos hne2
      omega
    · obtain ⟨hc, hs1, hsup, hgl⟩ := ihl hvl p hpl
      exact ⟨hc, hs1.trans (hun ▸ Finset.subset_union_left), hsup, by simp [LTree.gateList, hgl]⟩
    · obtain ⟨hc, hs2, hsup, hgr⟩ := ihr hvr p hpr
      exact ⟨hc, hs2.trans (hun ▸ Finset.subset_union_right), hsup, by simp [LTree.gateList, hgr]⟩

private theorem ltree_setsOf_mem_iff {L : Type} {s : Nat} (g0 : Fin s) (t : LTree L s) (B : Finset L) :
    B ∈ t.setsOf g0 ↔ (g0, B) ∈ t.nodes := by
  induction t with
  | leaf l => simp [LTree.setsOf, LTree.nodes]
  | node g A l r ihl ihr =>
    simp only [LTree.setsOf, LTree.nodes, List.mem_append, List.mem_cons, Prod.mk.injEq]
    by_cases h : g = g0
    · subst h; simp [ihl, ihr, or_assoc]
    · simp [h, Ne.symm h, ihl, ihr]

private theorem ltree_setsOf_nonempty_iff {L : Type} {s : Nat} (g0 : Fin s) (t : LTree L s) :
    t.setsOf g0 ≠ [] ↔ g0 ∈ t.gateList := by
  induction t with
  | leaf l => simp [LTree.setsOf, LTree.gateList]
  | node g A l r ihl ihr =>
    simp only [LTree.setsOf, LTree.gateList, List.mem_cons, List.mem_append]
    by_cases h : g = g0
    · subst h; simp
    · simp only [h, ↓reduceIte, List.nil_append, ne_eq, List.append_eq_nil_iff, not_and_or,
        Ne.symm h, false_or, ← ihl, ← ihr]

private theorem ltree_cost_eq_sum_nodes {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) :
    t.shape.cost = (t.nodes.map fun p => 2 ^ p.2.card).sum := by
  induction t generalizing S with
  | leaf l => simp [LTree.shape, BTree.cost, LTree.nodes]
  | node g A l r ihl ihr =>
    obtain ⟨rfl, _, _, _, S1, S2, _, _, hdisj, hun, hvl, hvr⟩ := hv
    simp only [LTree.shape, BTree.cost, LTree.nodes, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    rw [ihl hvl, ihr hvr, ltree_leaves_eq hvl, ltree_leaves_eq hvr,
        ← Finset.card_union_of_disjoint hdisj, hun]
    omega

private theorem ltree_sum_nodes_eq_sum_gates {L : Type} {s : Nat} (t : LTree L s) :
    (t.nodes.map fun p => 2 ^ p.2.card).sum =
      ∑ g : Fin s, ((t.setsOf g).map fun B => 2 ^ B.card).sum := by
  induction t with
  | leaf l => simp [LTree.nodes, LTree.setsOf]
  | node g A l r ihl ihr =>
    simp only [LTree.nodes, LTree.setsOf, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, ihl, ihr]
    have hsplit : ∀ g0 : Fin s,
        (((if g = g0 then [A] else []).map fun B => 2 ^ B.card).sum +
         ((l.setsOf g0).map fun B => 2 ^ B.card).sum +
         ((r.setsOf g0).map fun B => 2 ^ B.card).sum) =
        (if g0 = g then 2 ^ A.card else 0) +
        ((l.setsOf g0).map fun B => 2 ^ B.card).sum +
        ((r.setsOf g0).map fun B => 2 ^ B.card).sum := by
      intro g0
      by_cases h : g = g0
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

private theorem ltree_setsOf_disjoint {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) (g0 : Fin s) :
    (t.setsOf g0).Pairwise Disjoint := by
  induction t generalizing S with
  | leaf l => simp [LTree.setsOf]
  | node g A l r ihl ihr =>
    obtain ⟨rfl, _, hltl, hltr, S1, S2, _, _, hdisj, _, hvl, hvr⟩ := hv
    dsimp only [LTree.setsOf]
    by_cases h : g = g0
    · subst h
      have hl0 : l.setsOf g = [] := by
        by_contra hne
        have hmem := (ltree_setsOf_nonempty_iff g l).mp hne
        have := hltl g hmem
        omega
      have hr0 : r.setsOf g = [] := by
        by_contra hne
        have hmem := (ltree_setsOf_nonempty_iff g r).mp hne
        have := hltr g hmem
        omega
      simp [hl0, hr0]
    · simp only [h, ↓reduceIte, List.nil_append]
      rw [List.pairwise_append]
      refine ⟨ihl hvl, ihr hvr, ?_⟩
      intro B1 hB1 B2 hB2
      have h1 := (ltree_mem_nodes_sub hvl (g0, B1) ((ltree_setsOf_mem_iff g0 l B1).mp hB1)).2.1
      have h2 := (ltree_mem_nodes_sub hvr (g0, B2) ((ltree_setsOf_mem_iff g0 r B2).mp hB2)).2.1
      exact Disjoint.mono h1 h2 hdisj

private theorem sum_pow_two_disjoint {L : Type} [DecidableEq L]
    (bs : List (Finset L)) (U : Finset L)
    (hge2 : ∀ B ∈ bs, 2 ≤ B.card)
    (hsub : ∀ B ∈ bs, B ⊆ U)
    (hpw : bs.Pairwise Disjoint) :
    (bs.map fun B => 2 ^ B.card).sum ≤ 2 ^ U.card ∧
    (bs ≠ [] → (bs.map fun B => 2 ^ B.card).sum = 2 ^ U.card → bs = [U]) := by
  have haux : ∀ (ls : List (Finset L)),
      (∀ B ∈ ls, 2 ≤ B.card) → ls.Pairwise Disjoint →
      (ls.map fun B => 2 ^ B.card).sum ≤ 2 ^ (ls.map Finset.card).sum ∧
      (2 ≤ ls.length → (ls.map fun B => 2 ^ B.card).sum < 2 ^ (ls.map Finset.card).sum) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨by simp, fun h => by simp at h⟩
    | cons B bs ih =>
      intro h2 hp
      cases bs with
      | nil =>
        exact ⟨by simp, fun h => by simp at h⟩
      | cons B2 rest =>
        have h2' : ∀ X ∈ B2 :: rest, 2 ≤ X.card := fun X hX => h2 X (by simp [hX])
        have hp' : (B2 :: rest).Pairwise Disjoint := (List.pairwise_cons.mp hp).2
        have hsub_ih := ih h2' hp'
        have ha : 2 ≤ B.card := h2 B (by simp)
        have hb : 2 ≤ ((B2 :: rest).map Finset.card).sum := by
          have := h2 B2 (by simp)
          simp only [List.map_cons, List.sum_cons]
          omega
        have hlt_pow : 2 ^ B.card + 2 ^ ((B2 :: rest).map Finset.card).sum <
            2 ^ (B.card + ((B2 :: rest).map Finset.card).sum) := by
          have h1 : 2 ^ (B.card + ((B2 :: rest).map Finset.card).sum) =
              2 ^ B.card * 2 ^ ((B2 :: rest).map Finset.card).sum := Nat.pow_add _ _ _
          have hpa : 4 ≤ 2 ^ B.card := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ B.card := Nat.pow_le_pow_right (by omega) ha
          have hpb : 4 ≤ 2 ^ ((B2 :: rest).map Finset.card).sum := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ ((B2 :: rest).map Finset.card).sum := Nat.pow_le_pow_right (by omega) hb
          rw [h1]
          nlinarith
        simp only [List.map_cons, List.sum_cons] at hsub_ih hlt_pow ⊢
        exact ⟨by omega, fun _ => by omega⟩
  have hsum_le_U : ∀ (ls : List (Finset L)),
      (∀ B ∈ ls, B ⊆ U) → ls.Pairwise Disjoint →
      (ls.map Finset.card).sum ≤ U.card := by
    intro ls hsu hp
    have hdisj_union : (ls.foldr (· ∪ ·) (∅ : Finset L)).card = (ls.map Finset.card).sum ∧
        ls.foldr (· ∪ ·) (∅ : Finset L) ⊆ U := by
      induction ls with
      | nil => simp
      | cons B rest ih =>
        obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
        have hih := ih (fun X hX => hsu X (by simp [hX])) hp2
        have hdisj : Disjoint B (rest.foldr (· ∪ ·) (∅ : Finset L)) := by
          rw [Finset.disjoint_left]
          intro x hxB hxR
          have hex : ∃ C ∈ rest, x ∈ C := by
            clear hp1 hp2 hih hsu hp ih
            induction rest with
            | nil => simp at hxR
            | cons C rs ihr =>
              simp only [List.foldr_cons, Finset.mem_union] at hxR
              rcases hxR with hxC | hxrs
              · exact ⟨C, by simp, hxC⟩
              · obtain ⟨D, hD, hxD⟩ := ihr hxrs
                exact ⟨D, by simp [hD], hxD⟩
          obtain ⟨C, hC, hxC⟩ := hex
          exact Finset.disjoint_left.mp (hp1 C hC) hxB hxC
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hih.1],
               Finset.union_subset (hsu B (by simp)) hih.2⟩
    rw [← hdisj_union.1]
    exact Finset.card_le_card hdisj_union.2
  have h1 := haux bs hge2 hpw
  have h2 := hsum_le_U bs hsub hpw
  have h3 : 2 ^ (bs.map Finset.card).sum ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) h2
  refine ⟨le_trans h1.1 h3, ?_⟩
  intro hne heq
  cases bs with
  | nil => exact absurd rfl hne
  | cons B rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at heq
      have hceq : B.card = U.card := Nat.pow_right_injective (by omega : 2 ≤ 2) heq
      have hBeq : B = U := Finset.eq_of_subset_of_card_le (hsub B (by simp)) (by omega)
      rw [hBeq]
    | cons B2 rest2 =>
      have hlt := h1.2 (by simp)
      omega

private theorem ltree_laminar {L : Type} [DecidableEq L] {s : Nat}
    {supp : Fin s → Finset L} {t : LTree L s} {S : Finset L} (hv : t.valid supp S) :
    ∀ p ∈ t.nodes, ∀ q ∈ t.nodes, p.1 ≠ q.1 →
      p.2 ≠ q.2 ∧ (Disjoint p.2 q.2 ∨ p.2 ⊆ q.2 ∨ q.2 ⊆ p.2) := by
  induction t generalizing S with
  | leaf l => intro p hp; simp [LTree.nodes] at hp
  | node g A l r ihl ihr =>
    obtain ⟨rfl, _, _, _, S1, S2, hne1, hne2, hdisj, hun, hvl, hvr⟩ := hv
    have hS1_lt : S1.card < A.card := by
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      have := Finset.Nonempty.card_pos hne2; omega
    have hS2_lt : S2.card < A.card := by
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      have := Finset.Nonempty.card_pos hne1; omega
    intro p hp q hq hne
    simp only [LTree.nodes, List.mem_cons, List.mem_append] at hp hq
    rcases hp with rfl | hpl | hpr
    · rcases hq with rfl | hql | hqr
      · exact absurd rfl hne
      · have hsub := (ltree_mem_nodes_sub hvl q hql).2.1
        have hle := Finset.card_le_card hsub
        exact ⟨fun h => by dsimp only at h; rw [← h] at hle; omega,
          Or.inr (Or.inr (hsub.trans (hun ▸ Finset.subset_union_left)))⟩
      · have hsub := (ltree_mem_nodes_sub hvr q hqr).2.1
        have hle := Finset.card_le_card hsub
        exact ⟨fun h => by dsimp only at h; rw [← h] at hle; omega,
          Or.inr (Or.inr (hsub.trans (hun ▸ Finset.subset_union_right)))⟩
    · rcases hq with rfl | hql | hqr
      · have hsub := (ltree_mem_nodes_sub hvl p hpl).2.1
        have hle := Finset.card_le_card hsub
        exact ⟨fun h => by dsimp only at h; rw [h] at hle; omega,
          Or.inr (Or.inl (hsub.trans (hun ▸ Finset.subset_union_left)))⟩
      · exact ihl hvl p hpl q hql hne
      · have hp' := ltree_mem_nodes_sub hvl p hpl
        have hq' := ltree_mem_nodes_sub hvr q hqr
        have hd : Disjoint p.2 q.2 := Disjoint.mono hp'.2.1 hq'.2.1 hdisj
        have hpne : p.2 ≠ q.2 := by
          intro heq
          rw [← heq] at hd
          have h0 := disjoint_self.mp hd
          rw [h0] at hp'
          simp at hp'
        exact ⟨hpne, Or.inl hd⟩
    · rcases hq with rfl | hql | hqr
      · have hsub := (ltree_mem_nodes_sub hvr p hpr).2.1
        have hle := Finset.card_le_card hsub
        exact ⟨fun h => by dsimp only at h; rw [h] at hle; omega,
          Or.inr (Or.inl (hsub.trans (hun ▸ Finset.subset_union_right)))⟩
      · have hp' := ltree_mem_nodes_sub hvr p hpr
        have hq' := ltree_mem_nodes_sub hvl q hql
        have hd : Disjoint p.2 q.2 := Disjoint.mono hp'.2.1 hq'.2.1 hdisj.symm
        have hpne : p.2 ≠ q.2 := by
          intro heq
          rw [← heq] at hd
          have h0 := disjoint_self.mp hd
          rw [h0] at hp'
          simp at hp'
        exact ⟨hpne, Or.inl hd⟩
      · exact ihr hvr p hpr q hqr hne

private theorem ltree_nodup_gates_len {L : Type} {s : Nat} (t : LTree L s)
    (huniq : ∀ g : Fin s, (t.setsOf g).length ≤ 1) :
    t.gateList.Nodup ∧ t.gateList.length = t.nodes.length := by
  induction t with
  | leaf l => simp [LTree.gateList, LTree.nodes]
  | node g A l r ihl ihr =>
    have hlu : ∀ g0, (l.setsOf g0).length ≤ 1 := by
      intro g0
      have := huniq g0
      simp only [LTree.setsOf, List.length_append] at this
      omega
    have hru : ∀ g0, (r.setsOf g0).length ≤ 1 := by
      intro g0
      have := huniq g0
      simp only [LTree.setsOf, List.length_append] at this
      omega
    obtain ⟨hlnd, hllen⟩ := ihl hlu
    obtain ⟨hrnd, hrlen⟩ := ihr hru
    have hg_not_l : g ∉ l.gateList := by
      intro hm
      have hne := (ltree_setsOf_nonempty_iff g l).mpr hm
      have hpos : 0 < (l.setsOf g).length := List.length_pos_of_ne_nil hne
      have hu := huniq g
      simp only [LTree.setsOf, ↓reduceIte, List.length_append, List.length_singleton] at hu
      omega
    have hg_not_r : g ∉ r.gateList := by
      intro hm
      have hne := (ltree_setsOf_nonempty_iff g r).mpr hm
      have hpos : 0 < (r.setsOf g).length := List.length_pos_of_ne_nil hne
      have hu := huniq g
      simp only [LTree.setsOf, ↓reduceIte, List.length_append, List.length_singleton] at hu
      omega
    have hdisj_lr : ∀ x ∈ l.gateList, x ∉ r.gateList := by
      intro x hxl hxr
      have h1 : 0 < (l.setsOf x).length := List.length_pos_of_ne_nil ((ltree_setsOf_nonempty_iff x l).mpr hxl)
      have h2 : 0 < (r.setsOf x).length := List.length_pos_of_ne_nil ((ltree_setsOf_nonempty_iff x r).mpr hxr)
      have hu := huniq x
      simp only [LTree.setsOf, List.length_append] at hu
      omega
    refine ⟨?_, ?_⟩
    · simp only [LTree.gateList, List.nodup_cons, List.mem_append, not_or]
      exact ⟨⟨hg_not_l, hg_not_r⟩, List.nodup_append.mpr ⟨hlnd, hrnd, fun a ha b hb heq => hdisj_lr a ha (heq ▸ hb)⟩⟩
    · simp only [LTree.gateList, LTree.nodes, List.length_cons, List.length_append, hllen, hrlen]

private def suppWire {k : Nat} (C : Circuit) (w : Nat) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun l : Fin (2 * k) =>
    (C.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD w false = true

private theorem suppWire_input {k : Nat} (C : Circuit) (w : Nat) (hw : w < 2 * k) :
    suppWire (k := k) C w = {⟨w, hw⟩} := by
  ext l
  simp only [suppWire, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hlen : (List.ofFn (fun h : Fin (2 * k) => decide (h = l))).length = 2 * k := by simp
  rw [wires_getD_input C _ w (by omega)]
  have hw' : w < (List.ofFn (fun h : Fin (2 * k) => decide (h = l))).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw']
  simp [Fin.ext_iff, eq_comm]

private theorem suppWire_gate {k : Nat} (C : Circuit) (hrb : ReadsBack (2 * k) C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.gates.length) :
    ∃ w1 w2, w1 < 2 * k + j ∧ w2 < 2 * k + j ∧
      suppWire (k := k) C (2 * k + j) = suppWire (k := k) C w1 ∪ suppWire (k := k) C w2 := by
  have hgmem : gateAt C j ∈ C.gates := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  obtain ⟨hop, hlen2⟩ := hor (gateAt C j) hgmem
  cases hins : (gateAt C j).inputs with
  | nil => simp [hins] at hlen2
  | cons w1 rest =>
    cases rest with
    | nil => simp [hins] at hlen2
    | cons w2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hins] at hlen2
      | nil =>
        have hw1 : w1 < 2 * k + j := hrb j hj w1 (by simp [hins])
        have hw2 : w2 < 2 * k + j := hrb j hj w2 (by simp [hins])
        refine ⟨w1, w2, hw1, hw2, ?_⟩
        ext l
        simp only [suppWire, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        let x := List.ofFn (fun h : Fin (2 * k) => decide (h = l))
        have hxlen : x.length = 2 * k := by simp [x]
        have hrb' : ReadsBack x.length C := by rw [hxlen]; exact hrb
        have hwg := wires_getD_gate C x j hj hrb'
        rw [hxlen, hop, hins] at hwg
        simp only [List.map, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false] at hwg
        rw [hwg, Bool.or_eq_true]

private theorem extract_ltree {k : Nat} (C : Circuit) (hrb : ReadsBack (2 * k) C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ w < 2 * k + C.size, ∀ A : Finset (Fin (2 * k)), A.Nonempty → A ⊆ suppWire (k := k) C w →
      ∃ t : LTree (Fin (2 * k)) C.size,
        t.valid (fun j : Fin C.size => suppWire (k := k) C (2 * k + j.val)) A ∧
        (∀ g ∈ t.gateList, 2 * k + g.val ≤ w) ∧
        (∀ g ∈ t.gateList, suppWire (k := k) C (2 * k + g.val) ⊆ suppWire (k := k) C w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw A hAne hAsub
    by_cases h1 : A.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      exact ⟨LTree.leaf a, ha, by simp [LTree.gateList], by simp [LTree.gateList]⟩
    · have hge2 : 2 ≤ A.card := by have := Finset.Nonempty.card_pos hAne; omega
      have hw_ge : 2 * k ≤ w := by
        by_contra hlt
        push Not at hlt
        have hs := suppWire_input (k := k) C w hlt
        rw [hs] at hAsub
        have := Finset.card_le_card hAsub
        simp at this
        omega
      let j := w - 2 * k
      have hj : j < C.gates.length := by
        have : C.size = C.gates.length := rfl
        omega
      have hw_eq : 2 * k + j = w := by omega
      obtain ⟨w1, w2, hw1, hw2, hunion⟩ := suppWire_gate (k := k) C hrb hor j hj
      rw [hw_eq] at hunion
      have hsub1 : suppWire (k := k) C w1 ⊆ suppWire (k := k) C w := hunion ▸ Finset.subset_union_left
      have hsub2 : suppWire (k := k) C w2 ⊆ suppWire (k := k) C w := hunion ▸ Finset.subset_union_right
      let A1 := A ∩ suppWire (k := k) C w1
      let A2 := A \ A1
      have hA2_sub : A2 ⊆ suppWire (k := k) C w2 := by
        intro x hx
        simp only [A2, A1, Finset.mem_sdiff, Finset.mem_inter] at hx
        have hxU : x ∈ suppWire (k := k) C w1 ∪ suppWire (k := k) C w2 := hunion ▸ hAsub hx.1
        rcases Finset.mem_union.mp hxU with h1 | h2
        · exact absurd ⟨hx.1, h1⟩ hx.2
        · exact h2
      by_cases hA1e : A1 = ∅
      · have hA2_eq : A2 = A := by simp [A2, hA1e]
        rw [hA2_eq] at hA2_sub
        obtain ⟨t, htv, htg, hts⟩ := ih w2 (by omega) (by omega) A hAne hA2_sub
        exact ⟨t, htv, fun g hg => by have := htg g hg; omega,
          fun g hg => (hts g hg).trans hsub2⟩
      · by_cases hA2e : A2 = ∅
        · have hA1_eq : A1 = A := by
            ext x
            simp only [A1, Finset.mem_inter, and_iff_left_iff_imp]
            intro hx
            by_contra hnot
            have : x ∈ A2 := by simp [A2, A1, hx, hnot]
            rw [hA2e] at this
            exact absurd this (Finset.notMem_empty _)
          have hA1_sub : A ⊆ suppWire (k := k) C w1 := hA1_eq ▸ Finset.inter_subset_right
          obtain ⟨t, htv, htg, hts⟩ := ih w1 (by omega) (by omega) A hAne hA1_sub
          exact ⟨t, htv, fun g hg => by have := htg g hg; omega,
            fun g hg => (hts g hg).trans hsub1⟩
        · have hA1ne : A1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA1e
          have hA2ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA2e
          obtain ⟨t1, ht1v, ht1g, ht1s⟩ := ih w1 (by omega) (by omega) A1 hA1ne Finset.inter_subset_right
          obtain ⟨t2, ht2v, ht2g, ht2s⟩ := ih w2 (by omega) (by omega) A2 hA2ne hA2_sub
          let gf : Fin C.size := ⟨j, hj⟩
          refine ⟨LTree.node gf A t1 t2, ?_, ?_, ?_⟩
          · refine ⟨rfl, by simpa [gf, hw_eq] using hAsub, ?_, ?_, A1, A2, hA1ne, hA2ne,
              Finset.disjoint_sdiff, ?_, ht1v, ht2v⟩
            · intro g' hg'
              have := ht1g g' hg'
              dsimp only [gf]
              omega
            · intro g' hg'
              have := ht2g g' hg'
              dsimp only [gf]
              omega
            · exact Finset.union_sdiff_of_subset Finset.inter_subset_left
          · intro g hg
            simp only [LTree.gateList, List.mem_cons, List.mem_append] at hg
            rcases hg with rfl | hg1 | hg2
            · dsimp only [gf]; omega
            · have := ht1g g hg1; omega
            · have := ht2g g hg2; omega
          · intro g hg
            simp only [LTree.gateList, List.mem_cons, List.mem_append] at hg
            rcases hg with rfl | hg1 | hg2
            · dsimp only [gf]; rw [hw_eq]
            · exact (ht1s g hg1).trans hsub1
            · exact (ht2s g hg2).trans hsub2

private theorem main_proof (F : Nat → Nat)
    (hF : ∀ r, 0 < r → decSpec r (F r) ∧ ∀ s, decSpec r s → F r ≤ s)
    (k : Nat) (bank : Finset (Finset (Fin (2 * k)))) (C : Circuit)
    (hbank : ∀ T ∈ bank, 2 ≤ T.card ∧ ∃ x, T ⊆ wordOf k x)
    (hdisjBank : ∀ x T, T ∈ bank → T ⊆ wordOf k x → ∀ U ∈ bank, U ⊆ wordOf k x → T = U)
    (hrb : ReadsBack (2 * k) C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hbankWire : ∀ T ∈ bank, ∃ j : Fin C.size, suppWire (k := k) C (2 * k + j.val) = T)
    (heqTot : 2 ^ k * C.size = bank.sum (fun T => 2 ^ (k - T.card) * F T.card)) :
    (∀ j : Fin C.size, ∃ x : Fin (2 ^ k), suppWire (k := k) C (2 * k + j.val) ⊆ wordOf k x) ∧
    ∀ x : Fin (2 ^ k),
      let active := Finset.univ.filter (fun j : Fin C.size => suppWire (k := k) C (2 * k + j.val) ⊆ wordOf k x)
      ((∀ T ∈ bank, ¬ T ⊆ wordOf k x) → active = ∅) ∧
      ∀ T ∈ bank, T ⊆ wordOf k x →
        active.card + 1 = T.card ∧
        active.sum (fun j => 2 ^ (suppWire (k := k) C (2 * k + j.val)).card) = F T.card ∧
        (∀ j ∈ active, 2 ≤ (suppWire (k := k) C (2 * k + j.val)).card ∧
          suppWire (k := k) C (2 * k + j.val) ⊆ T) ∧
        ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
          suppWire (k := k) C (2 * k + i.val) ≠ suppWire (k := k) C (2 * k + j.val) ∧
          (Disjoint (suppWire (k := k) C (2 * k + i.val)) (suppWire (k := k) C (2 * k + j.val)) ∨
           suppWire (k := k) C (2 * k + i.val) ⊆ suppWire (k := k) C (2 * k + j.val) ∨
           suppWire (k := k) C (2 * k + j.val) ⊆ suppWire (k := k) C (2 * k + i.val)) := by
  classical
  let supp : Fin C.size → Finset (Fin (2 * k)) := fun j => suppWire (k := k) C (2 * k + j.val)
  let act : Fin (2 ^ k) → Finset (Fin C.size) := fun x =>
    Finset.univ.filter fun j : Fin C.size => supp j ⊆ wordOf k x
  let extOf : Finset (Fin (2 * k)) → Finset (Fin (2 ^ k)) := fun S =>
    Finset.univ.filter fun x : Fin (2 ^ k) => S ⊆ wordOf k x
  have hgate_le : ∀ j : Fin C.size,
      (extOf (supp j)).card * 2 ^ (supp j).card ≤ 2 ^ k ∧
      ((extOf (supp j)).card * 2 ^ (supp j).card = 2 ^ k → ∃ x, supp j ⊆ wordOf k x) := by
    intro j
    by_cases hcons : ∃ x : Fin (2 ^ k), supp j ⊆ wordOf k x
    · obtain ⟨hle, hcard⟩ := card_extensions (supp j) hcons
      have hprod : 2 ^ (k - (supp j).card) * 2 ^ (supp j).card = 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hle]
      rw [hcard, hprod]
      exact ⟨le_rfl, fun _ => hcons⟩
    · have hemp : extOf (supp j) = ∅ := by
        ext x
        simp only [extOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hx
        exact hcons ⟨x, hx⟩
      rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact ⟨Nat.zero_le _, fun h0 => by have := Nat.two_pow_pos k; omega⟩
  have htree_ex : ∀ T ∈ bank, ∃ t : LTree (Fin (2 * k)) C.size,
      t.valid supp T ∧ ∀ g ∈ t.gateList, supp g ⊆ T := by
    intro T hT
    obtain ⟨hge2, _⟩ := hbank T hT
    obtain ⟨j, hj⟩ := hbankWire T hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, htv, _, hts⟩ := extract_ltree C hrb hor (2 * k + j.val) (by omega) T hTne (by rw [hj])
    exact ⟨t, htv, fun g hg => by have := hts g hg; rwa [hj] at this⟩
  have htree_bound : ∀ (T : Finset (Fin (2 * k))) (t : LTree (Fin (2 * k)) C.size),
      T ∈ bank → t.valid supp T → (∀ g ∈ t.gateList, supp g ⊆ T) →
      ∀ x : Fin (2 ^ k), T ⊆ wordOf k x →
        F T.card ≤ t.shape.cost ∧
        t.shape.cost ≤ (act x).sum (fun g => 2 ^ (supp g).card) ∧
        (t.shape.cost = (act x).sum (fun g => 2 ^ (supp g).card) →
          (∀ g, g ∈ act x ↔ g ∈ t.gateList) ∧
          (∀ g ∈ act x, t.setsOf g = [supp g])) := by
    intro T t hT htv htsub x hxT
    have hTpos : 0 < T.card := by have := (hbank T hT).1; omega
    have hF_le : F T.card ≤ t.shape.cost := by
      have hl : t.shape.leaves = T.card := ltree_leaves_eq htv
      rw [← hl]
      exact (hF t.shape.leaves (btree_leaves_pos t.shape)).2 t.shape.cost
        (strongDec_imp_dec (strongDec_of_btree t.shape))
    have hsub_act : ∀ g ∈ t.gateList, g ∈ act x := by
      intro g hg
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (htsub g hg).trans hxT
    have hper_g : ∀ g : Fin C.size,
        ((t.setsOf g).map fun B => 2 ^ B.card).sum ≤ (if g ∈ act x then 2 ^ (supp g).card else 0) ∧
        (((t.setsOf g).map fun B => 2 ^ B.card).sum = (if g ∈ act x then 2 ^ (supp g).card else 0) →
          (g ∈ act x ↔ g ∈ t.gateList) ∧ (g ∈ act x → t.setsOf g = [supp g])) := by
      intro g
      by_cases hgl : g ∈ t.gateList
      · have hgact : g ∈ act x := hsub_act g hgl
        have hne : t.setsOf g ≠ [] := (ltree_setsOf_nonempty_iff g t).mpr hgl
        have hge2 : ∀ B ∈ t.setsOf g, 2 ≤ B.card := fun B hB =>
          (ltree_mem_nodes_sub htv (g, B) ((ltree_setsOf_mem_iff g t B).mp hB)).1
        have hsubB : ∀ B ∈ t.setsOf g, B ⊆ supp g := fun B hB =>
          (ltree_mem_nodes_sub htv (g, B) ((ltree_setsOf_mem_iff g t B).mp hB)).2.2.1
        have hpw := ltree_setsOf_disjoint htv g
        obtain ⟨hle, heq_imp⟩ := sum_pow_two_disjoint (t.setsOf g) (supp g) hge2 hsubB hpw
        simp only [hgact, ↓reduceIte]
        exact ⟨hle, fun heq => ⟨by simp [hgl], fun _ => heq_imp hne heq⟩⟩
      · have hemp : t.setsOf g = [] := by
          by_contra hne
          exact hgl ((ltree_setsOf_nonempty_iff g t).mp hne)
        simp only [hemp, List.map_nil, List.sum_nil]
        by_cases hgact : g ∈ act x
        · simp only [hgact, ↓reduceIte]
          have hpos : 0 < 2 ^ (supp g).card := Nat.two_pow_pos _
          exact ⟨Nat.zero_le _, fun h0 => by omega⟩
        · simp only [hgact, ↓reduceIte]
          exact ⟨le_rfl, fun _ => ⟨by simp [hgl], fun h => False.elim h⟩⟩
    have hcost_eq : t.shape.cost = ∑ g : Fin C.size, ((t.setsOf g).map fun B => 2 ^ B.card).sum := by
      rw [ltree_cost_eq_sum_nodes htv, ltree_sum_nodes_eq_sum_gates]
    have hact_eq : (act x).sum (fun g => 2 ^ (supp g).card) =
        ∑ g : Fin C.size, (if g ∈ act x then 2 ^ (supp g).card else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      simp [act]
    have hle_sum : t.shape.cost ≤ (act x).sum (fun g => 2 ^ (supp g).card) := by
      rw [hcost_eq, hact_eq]
      exact Finset.sum_le_sum fun g _ => (hper_g g).1
    refine ⟨hF_le, hle_sum, ?_⟩
    intro heq_sum
    rw [hcost_eq, hact_eq] at heq_sum
    have hall_eq : ∀ g ∈ (Finset.univ : Finset (Fin C.size)),
        ((t.setsOf g).map fun B => 2 ^ B.card).sum =
          (if g ∈ act x then 2 ^ (supp g).card else 0) := by
      intro g hg
      by_contra hne
      have hlt : ((t.setsOf g).map fun B => 2 ^ B.card).sum <
          (if g ∈ act x then 2 ^ (supp g).card else 0) :=
        Nat.lt_of_le_of_ne (hper_g g).1 hne
      have hsum_lt : ∑ g' ∈ (Finset.univ : Finset (Fin C.size)), ((t.setsOf g').map fun B => 2 ^ B.card).sum <
          ∑ g' ∈ (Finset.univ : Finset (Fin C.size)), (if g' ∈ act x then 2 ^ (supp g').card else 0) :=
        Finset.sum_lt_sum (fun g' _ => (hper_g g').1) ⟨g, hg, hlt⟩
      omega
    exact ⟨fun g => ((hper_g g).2 (hall_eq g (Finset.mem_univ g))).1,
      fun g hg => ((hper_g g).2 (hall_eq g (Finset.mem_univ g))).2 hg⟩
  let covered : Finset (Fin (2 ^ k)) := bank.biUnion extOf
  have hcov_disj : Set.PairwiseDisjoint (bank : Set (Finset (Fin (2 * k)))) extOf := by
    intro T hT U hU hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxT hxU
    simp only [extOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxT hxU
    exact hne (hdisjBank x T hT hxT U hU hxU)
  let xVal : Fin (2 ^ k) → Nat := fun x => (act x).sum fun g => 2 ^ (supp g).card
  let xLB : Fin (2 ^ k) → Nat := fun x =>
    if h : ∃ T ∈ bank, T ⊆ wordOf k x then F h.choose.card else 0
  have hxLB_le : ∀ x : Fin (2 ^ k), xLB x ≤ xVal x := by
    intro x
    dsimp only [xLB, xVal]
    split_ifs with h
    · obtain ⟨hT, hxT⟩ := h.choose_spec
      obtain ⟨t, htv, htsub⟩ := htree_ex h.choose hT
      obtain ⟨h1, h2, _⟩ := htree_bound h.choose t hT htv htsub x hxT
      exact le_trans h1 h2
    · exact Nat.zero_le _
  have hsum_xLB : ∑ x : Fin (2 ^ k), xLB x = bank.sum fun T => 2 ^ (k - T.card) * F T.card := by
    have hfilt : ∑ x : Fin (2 ^ k), xLB x = ∑ x ∈ covered, xLB x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxnot
      dsimp only [xLB]
      have hno : ¬ ∃ T ∈ bank, T ⊆ wordOf k x := by
        rintro ⟨T, hT, hxT⟩
        apply hxnot
        exact Finset.mem_biUnion.mpr ⟨T, hT, by simp [extOf, hxT]⟩
      simp [hno]
    rw [hfilt, Finset.sum_biUnion hcov_disj]
    apply Finset.sum_congr rfl
    intro T hT
    have hconst : ∀ x ∈ extOf T, xLB x = F T.card := by
      intro x hx
      simp only [extOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hex : ∃ U ∈ bank, U ⊆ wordOf k x := ⟨T, hT, hx⟩
      have hUeq : hex.choose = T := hdisjBank x hex.choose hex.choose_spec.1 hex.choose_spec.2 T hT hx
      simp only [xLB, hex, ↓reduceDIte, hUeq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
        (card_extensions T (hbank T hT).2).2]
  have hswap : ∑ x : Fin (2 ^ k), xVal x =
      ∑ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card := by
    calc ∑ x : Fin (2 ^ k), xVal x
        = ∑ x : Fin (2 ^ k), ∑ j : Fin C.size,
            if supp j ⊆ wordOf k x then 2 ^ (supp j).card else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [xVal, act, Finset.sum_filter]
      _ = ∑ j : Fin C.size, ∑ x : Fin (2 ^ k),
            if supp j ⊆ wordOf k x then 2 ^ (supp j).card else 0 := Finset.sum_comm
      _ = ∑ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hupper : ∑ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card ≤ 2 ^ k * C.size := by
    calc ∑ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card
        ≤ ∑ _j : Fin C.size, 2 ^ k := Finset.sum_le_sum fun j _ => (hgate_le j).1
      _ = C.size * 2 ^ k := by simp
      _ = 2 ^ k * C.size := Nat.mul_comm _ _
  have hlower : bank.sum (fun T => 2 ^ (k - T.card) * F T.card) ≤ ∑ x : Fin (2 ^ k), xVal x := by
    rw [← hsum_xLB]
    exact Finset.sum_le_sum fun x _ => hxLB_le x
  have heq_upper : ∑ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card = 2 ^ k * C.size := by
    omega
  have heq_lower : ∑ x : Fin (2 ^ k), xLB x = ∑ x : Fin (2 ^ k), xVal x := by
    omega
  have hall_gate_eq : ∀ j : Fin C.size, (extOf (supp j)).card * 2 ^ (supp j).card = 2 ^ k := by
    intro j
    by_contra hne
    have hlt : (extOf (supp j)).card * 2 ^ (supp j).card < 2 ^ k :=
      Nat.lt_of_le_of_ne (hgate_le j).1 hne
    have hsum_lt : ∑ j' ∈ (Finset.univ : Finset (Fin C.size)),
        (extOf (supp j')).card * 2 ^ (supp j').card <
        ∑ _j' ∈ (Finset.univ : Finset (Fin C.size)), 2 ^ k :=
      Finset.sum_lt_sum (fun j' _ => (hgate_le j').1) ⟨j, Finset.mem_univ j, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    have : C.size * 2 ^ k = 2 ^ k * C.size := Nat.mul_comm _ _
    omega
  have hall_x_eq : ∀ x : Fin (2 ^ k), xLB x = xVal x := by
    intro x
    by_contra hne
    have hlt : xLB x < xVal x := Nat.lt_of_le_of_ne (hxLB_le x) hne
    have hsum_lt : ∑ x' ∈ (Finset.univ : Finset (Fin (2 ^ k))), xLB x' <
        ∑ x' ∈ (Finset.univ : Finset (Fin (2 ^ k))), xVal x' :=
      Finset.sum_lt_sum (fun x' _ => hxLB_le x') ⟨x, Finset.mem_univ x, hlt⟩
    omega
  refine ⟨fun j => (hgate_le j).2 (hall_gate_eq j), ?_⟩
  intro x
  constructor
  · intro hno
    have h0 : xLB x = 0 := by
      dsimp only [xLB]
      have hnex : ¬ ∃ T ∈ bank, T ⊆ wordOf k x := by
        rintro ⟨T, hT, hxT⟩; exact hno T hT hxT
      simp [hnex]
    have hxv : xVal x = 0 := by rw [← hall_x_eq x, h0]
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hle : 2 ^ (supp g).card ≤ xVal x :=
      Finset.single_le_sum (f := fun j => 2 ^ (supp j).card) (fun _ _ => Nat.zero_le _) hg
    have hpos : 0 < 2 ^ (supp g).card := Nat.two_pow_pos _
    omega
  · intro T hT hxT
    have hex : ∃ U ∈ bank, U ⊆ wordOf k x := ⟨T, hT, hxT⟩
    have hUeq : hex.choose = T := hdisjBank x hex.choose hex.choose_spec.1 hex.choose_spec.2 T hT hxT
    have hxLB_eq : xLB x = F T.card := by simp only [xLB, hex, ↓reduceDIte, hUeq]
    have hxVal_eq : xVal x = F T.card := by rw [← hall_x_eq x, hxLB_eq]
    obtain ⟨t, htv, htsub⟩ := htree_ex T hT
    obtain ⟨h1, h2, h3⟩ := htree_bound T t hT htv htsub x hxT
    have hcost_eq_val : t.shape.cost = xVal x := by
      change t.shape.cost = (act x).sum fun g => 2 ^ (supp g).card
      have hxVal_def : (act x).sum (fun g => 2 ^ (supp g).card) = F T.card := hxVal_eq
      omega
    obtain ⟨hiff, hsets⟩ := h3 hcost_eq_val
    have huniq : ∀ g : Fin C.size, (t.setsOf g).length ≤ 1 := by
      intro g
      by_cases hg : g ∈ act x
      · rw [hsets g hg]; simp
      · have hngl : g ∉ t.gateList := fun hm => hg ((hiff g).mpr hm)
        have hemp : t.setsOf g = [] := by
          by_contra hne; exact hngl ((ltree_setsOf_nonempty_iff g t).mp hne)
        rw [hemp]; simp
    obtain ⟨hnd, hglen⟩ := ltree_nodup_gates_len t huniq
    have hact_eq_toFinset : act x = t.gateList.toFinset := by
      ext g
      simp only [List.mem_toFinset]
      exact hiff g
    have hact_card : (act x).card + 1 = T.card := by
      rw [hact_eq_toFinset, List.toFinset_card_of_nodup hnd, hglen]
      exact ltree_nodes_len htv
    have hmem_node : ∀ g ∈ act x, (g, supp g) ∈ t.nodes := by
      intro g hg
      have hsg := hsets g hg
      have hm : supp g ∈ t.setsOf g := by rw [hsg]; simp
      exact (ltree_setsOf_mem_iff g t (supp g)).mp hm
    refine ⟨hact_card, hxVal_eq, ?_, ?_⟩
    · intro g hg
      have hn := ltree_mem_nodes_sub htv (g, supp g) (hmem_node g hg)
      exact ⟨hn.1, hn.2.1⟩
    · intro i hi j hj hne
      exact ltree_laminar htv (i, supp i) (hmem_node i hi) (j, supp j) (hmem_node j hj) hne

end PEqualNP.Outside.L_lib_1734

theorem PEqualNP.Outside.L_lib_1734 :
(
let dec := fun (r budget : ℕ) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
∀ F : Nat → Nat, (∀ r, 0 < r → dec r (F r) ∧ ∀ s, dec r s → F r ≤ s) →
  ∀ k : Nat, let L := Fin (2*k)
  let word := fun (x : Fin (2^k)) => Finset.univ.filter (fun l : L =>
    Nat.testBit x.val (l.val / 2) = decide (l.val % 2 = 1))
  ∀ (bank : Finset (Finset L)) (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ T ∈ bank, 2 ≤ T.card ∧ ∃ x, T ⊆ word x) →
  (∀ x T, T ∈ bank → T ⊆ word x → ∀ U ∈ bank, U ⊆ word x → T = U) →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) C →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) →
  let supp := fun (j : Fin C.size) => Finset.univ.filter (fun l : L =>
    (C.wires (List.ofFn (fun h : L => decide (h = l)))).getD (2*k+j.val) false = true)
  (∀ T ∈ bank, ∃ j, supp j = T) →
  2^k * C.size = bank.sum (fun T => 2^(k-T.card) * F T.card) →
  (∀ j, ∃ x, supp j ⊆ word x) ∧
  ∀ x : Fin (2^k), let active := Finset.univ.filter (fun j : Fin C.size => supp j ⊆ word x)
  ((∀ T ∈ bank, ¬ T ⊆ word x) → active = ∅) ∧
  ∀ T ∈ bank, T ⊆ word x →
    active.card + 1 = T.card ∧ active.sum (fun j => 2^(supp j).card) = F T.card ∧
    (∀ j ∈ active, 2 ≤ (supp j).card ∧ supp j ⊆ T) ∧
    ∀ i ∈ active, ∀ j ∈ active, i ≠ j → supp i ≠ supp j ∧
      (Disjoint (supp i) (supp j) ∨ supp i ⊆ supp j ∨ supp j ⊆ supp i)) := by
  dsimp only
  intro F hF k bank C hbank hdisj hrb hor hbw heq
  exact PEqualNP.Outside.L_lib_1734.main_proof F hF k bank C hbank hdisj hrb hor hbw heq
