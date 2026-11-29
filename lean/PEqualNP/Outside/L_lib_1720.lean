import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1720_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

noncomputable section
open Classical

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

lemma foldl_step_len_prefix (gs : List Gate) :
    ∀ w : List Bool,
      (gs.foldl stepWires w).length = w.length + gs.length ∧
      ∀ i < w.length, (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs with
  | nil =>
    intro w
    exact ⟨by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    intro w
    dsimp only [List.foldl]
    have hlen1 : (stepWires w g).length = w.length + 1 := by simp [stepWires]
    have hpref1 : ∀ i < w.length, (stepWires w g).getD i false = w.getD i false := by
      intro i hi
      simp only [stepWires, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi]
    rcases ih (stepWires w g) with ⟨hl, hp⟩
    refine ⟨by simp only [List.length_cons, hl, hlen1]; omega, fun i hi => ?_⟩
    rw [hp i (by omega), hpref1 i hi]

lemma wires_getD_input (C : Circuit) (inp : List Bool) (i : Nat) (hi : i < inp.length) :
    (C.wires inp).getD i false = inp.getD i false :=
  (foldl_step_len_prefix C.gates inp).2 i hi

lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : Nat) (hj : j < C.gates.length)
    (hread : ∀ i ∈ (gateAt C j).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires inp).getD i false)) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j]'hj :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2, h1]
  have hgj : gateAt C j = C.gates[j]'hj := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hcw : C.wires inp = C.gates.foldl stepWires inp := rfl
  rw [hcw, hsplit, List.foldl_append]
  set w0 := (C.gates.take j).foldl stepWires inp
  have hw0_len : w0.length = inp.length + j := by
    have h1 : w0.length = inp.length + (C.gates.take j).length :=
      (foldl_step_len_prefix (C.gates.take j) inp).1
    have h2 : (C.gates.take j).length = j := List.length_take_of_le (le_of_lt hj)
    omega
  have hstep : (C.gates[j]'hj :: C.gates.drop (j + 1)).foldl stepWires w0 =
      (C.gates.drop (j + 1)).foldl stepWires (stepWires w0 (C.gates[j]'hj)) := rfl
  rw [hstep]
  have hlen1 : (stepWires w0 (C.gates[j]'hj)).length = w0.length + 1 := by simp [stepWires]
  have hget_last : (stepWires w0 (C.gates[j]'hj)).getD w0.length false =
      (C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map (fun i => w0.getD i false)) := by
    simp only [stepWires, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (le_refl _)]
    simp
  rw [← hw0_len, (foldl_step_len_prefix (C.gates.drop (j + 1)) (stepWires w0 (C.gates[j]'hj))).2
    w0.length (by omega), hget_last, hgj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < w0.length := by rw [hw0_len]; exact hread i (hgj ▸ hi)
  have hpref1 : (stepWires w0 (C.gates[j]'hj)).getD i false = w0.getD i false := by
    simp only [stepWires, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi_lt]
  have hpref2 := (foldl_step_len_prefix (C.gates.drop (j + 1)) (stepWires w0 (C.gates[j]'hj))).2 i
    (by omega)
  rw [hpref2, hpref1]

lemma foldl_or_all_false (gs : List Gate) (hor : ∀ g ∈ gs, g.op = GateOp.or) :
    ∀ w : List Bool, (∀ i, w.getD i false = false) →
      ∀ i, (gs.foldl stepWires w).getD i false = false := by
  induction gs with
  | nil => intro w hw i; exact hw i
  | cons g gs ih =>
    intro w hw i
    have hg : g.op = GateOp.or := hor g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.or := fun g' hg' => hor g' (List.mem_cons_of_mem _ hg')
    have hev : g.op.eval (g.inputs.map (fun j => w.getD j false)) = false := by
      rw [hg]
      simp only [GateOp.eval]
      cases h : (g.inputs.map (fun j => w.getD j false)).any id
      · rfl
      · exfalso
        simp only [List.any_eq_true, List.mem_map, id_eq] at h
        rcases h with ⟨b, ⟨j, _, hjb⟩, rfl⟩
        rw [hw j] at hjb
        exact Bool.false_ne_true hjb
    apply ih hgs (stepWires w g)
    intro j
    by_cases hlt : j < w.length
    · simp only [stepWires, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using hw j
    · by_cases heq : j = w.length
      · subst heq
        rw [List.getD_eq_getElem?_getD]
        dsimp only [stepWires]
        rw [List.getElem?_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hev
      · simp only [stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl

def shiftMap (m off gStart u : Nat) : Nat :=
  if u < m then off + u else gStart + (u - m)

def shiftGates (m off gStart : Nat) : Nat → List Gate → List Gate
  | _, [] => []
  | idx, g :: gs =>
    let g' : Gate := ⟨GateOp.or, (g.inputs.filter (fun u => decide (u < m + idx))).map (shiftMap m off gStart)⟩
    g' :: shiftGates m off gStart (idx + 1) gs

lemma shiftGates_len (m off gStart : Nat) :
    ∀ (idx : Nat) (gs : List Gate), (shiftGates m off gStart idx gs).length = gs.length
  | _, [] => rfl
  | idx, _ :: gs => by simp [shiftGates, shiftGates_len m off gStart (idx + 1) gs]

lemma shiftGates_or (m off gStart : Nat) :
    ∀ (idx : Nat) (gs : List Gate),
      (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
      ∀ g ∈ shiftGates m off gStart idx gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2
  | _, [], _, _, hg => by simp [shiftGates] at hg
  | idx, g :: gs, hgs, g', hg' => by
    simp only [shiftGates, List.mem_cons] at hg'
    rcases hg' with rfl | hrest
    · refine ⟨rfl, ?_⟩
      simp only [List.length_map]
      exact le_trans (List.length_filter_le _ _) (hgs g (by simp)).2
    · exact shiftGates_or m off gStart (idx + 1) gs
        (fun h hh => hgs h (List.mem_cons_of_mem _ hh)) g' hrest

lemma foldl_shiftGates_eval (m off gStart : Nat) (hoff : off + m ≤ gStart) :
    ∀ (idx : Nat) (gs : List Gate),
      (∀ g ∈ gs, g.op = GateOp.or) →
      ∀ (w W : List Bool),
        w.length = m + idx → W.length = gStart + idx →
        (∀ u < m + idx, W.getD (shiftMap m off gStart u) false = w.getD u false) →
        ∀ u < m + idx + gs.length,
          ((shiftGates m off gStart idx gs).foldl stepWires W).getD (shiftMap m off gStart u) false =
            (gs.foldl stepWires w).getD u false := by
  intro idx gs
  induction gs generalizing idx with
  | nil =>
    intro _ w W _ _ hmatch u hu
    simp only [List.length_nil, Nat.add_zero] at hu
    exact hmatch u hu
  | cons g gs ih =>
    intro hgs w W hwl hWl hmatch u hu
    dsimp only [shiftGates, List.foldl]
    have hg_or : g.op = GateOp.or := hgs g (by simp)
    have hgs_or : ∀ g' ∈ gs, g'.op = GateOp.or := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    let g' : Gate :=
      ⟨GateOp.or, (g.inputs.filter (fun v => decide (v < m + idx))).map (shiftMap m off gStart)⟩
    have hev_eq :
        g'.op.eval (g'.inputs.map (fun j => W.getD j false)) =
          g.op.eval (g.inputs.map (fun j => w.getD j false)) := by
      rw [hg_or]
      simp only [g', GateOp.eval]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_map, List.mem_filter, id_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨v, ⟨hv_in, hv_lt⟩, rfl⟩, rfl⟩, htrue⟩
        rw [hmatch v hv_lt] at htrue
        exact ⟨true, ⟨v, hv_in, htrue⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv_in, htrue⟩, rfl⟩
        have hv_lt : v < m + idx := by
          by_contra hge
          have hnone : w[v]? = none := List.getElem?_eq_none (by omega)
          simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at htrue
          exact Bool.false_ne_true htrue
        refine ⟨true, ⟨shiftMap m off gStart v, ⟨v, ⟨hv_in, hv_lt⟩, rfl⟩, ?_⟩, rfl⟩
        rw [hmatch v hv_lt]
        exact htrue
    have hmatch' : ∀ v < m + (idx + 1),
        (stepWires W g').getD (shiftMap m off gStart v) false = (stepWires w g).getD v false := by
      intro v hv
      by_cases hvlt : v < m + idx
      · have hmap_lt : shiftMap m off gStart v < W.length := by
          dsimp only [shiftMap]
          split_ifs <;> omega
        simp only [stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left hmap_lt, List.getElem?_append_left (by omega : v < w.length)]
        simpa [List.getD_eq_getElem?_getD] using hmatch v hvlt
      · have hveq : v = m + idx := by omega
        subst hveq
        have hmap_eq : shiftMap m off gStart (m + idx) = W.length := by
          dsimp only [shiftMap]
          have hnot : ¬ (m + idx < m) := by omega
          simp only [hnot, ↓reduceIte]
          omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hmap_eq]
        dsimp only [stepWires]
        rw [List.getElem?_append_right (le_refl _), ← hwl, List.getElem?_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hev_eq
    have hu' : u < m + (idx + 1) + gs.length := by simp only [List.length_cons] at hu; omega
    exact ih (idx + 1) hgs_or (stepWires w g) (stepWires W g')
      (by simp [stepWires, hwl]; omega) (by simp [stepWires, hWl]; omega) hmatch' u hu'

def decPred (r budget : Nat) : Prop :=
  ∃ C : Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : Nat, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))

lemma dec_one_zero : decPred 1 0 := by
  refine ⟨⟨[], 0⟩, by simp [Circuit.size], by simp, fun x => ?_⟩
  refine ⟨if x.val = 0 then 0 else 1, fun i => ?_⟩
  fin_cases x <;> fin_cases i <;> decide

lemma dec_split (F : Nat → Nat) (hF0 : F 0 = 0)
    (hF : ∀ r, 0 < r → decPred r (F r) ∧ ∀ s, decPred r s → F r ≤ s) :
    ∀ a b : Nat, F (a + b) ≤ F a + F b + 2 ^ (a + b) := by
  intro a b
  by_cases ha : a = 0
  · subst ha; simp [hF0]
  · by_cases hb : b = 0
    · subst hb; simp [hF0]
    · have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      rcases (hF a ha_pos).1 with ⟨C1, hC1_sz, hC1_or, hC1_ev⟩
      rcases (hF b hb_pos).1 with ⟨C2, hC2_sz, hC2_or, hC2_ev⟩
      let w1 : Fin (2 ^ a) → Nat := fun x => Classical.choose (hC1_ev x)
      have hw1_ev : ∀ x i,
          (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i)))).getD (w1 x) false =
            (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) :=
        fun x => Classical.choose_spec (hC1_ev x)
      have hw1_lt : ∀ x : Fin (2 ^ a), w1 x < 2 * a + C1.gates.length := by
        intro x
        by_contra hge
        let i0 : Fin (2 * a) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
        have h1 := hw1_ev x i0
        have hlen : (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i0)))).length =
            2 * a + C1.gates.length := by
          change (C1.gates.foldl stepWires (List.ofFn (fun h : Fin (2 * a) => decide (h = i0)))).length = _
          rw [(foldl_step_len_prefix C1.gates _).1]
          simp
        have hnone : (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i0))))[w1 x]? = none :=
          List.getElem?_eq_none (by omega)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h1
        dsimp only [i0] at h1
        cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
      let w2 : Fin (2 ^ b) → Nat := fun x => Classical.choose (hC2_ev x)
      have hw2_ev : ∀ x i,
          (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i)))).getD (w2 x) false =
            (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) :=
        fun x => Classical.choose_spec (hC2_ev x)
      have hw2_lt : ∀ x : Fin (2 ^ b), w2 x < 2 * b + C2.gates.length := by
        intro x
        by_contra hge
        let i0 : Fin (2 * b) := ⟨if x.val.testBit 0 then 1 else 0, by split_ifs <;> omega⟩
        have h1 := hw2_ev x i0
        have hlen : (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i0)))).length =
            2 * b + C2.gates.length := by
          change (C2.gates.foldl stepWires (List.ofFn (fun h : Fin (2 * b) => decide (h = i0)))).length = _
          rw [(foldl_step_len_prefix C2.gates _).1]
          simp
        have hnone : (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i0))))[w2 x]? = none :=
          List.getElem?_eq_none (by omega)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h1
        dsimp only [i0] at h1
        cases hx0 : x.val.testBit 0 <;> simp [hx0] at h1
      let r := a + b
      let s1 := C1.gates.length
      let s2 := C2.gates.length
      let gs1 := shiftGates (2 * a) 0 (2 * r) 0 C1.gates
      let gs2 := shiftGates (2 * b) (2 * a) (2 * r + s1) 0 C2.gates
      let topGate : Fin (2 ^ r) → Gate := fun x =>
        let x1 : Fin (2 ^ a) := ⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩
        let x2 : Fin (2 ^ b) := ⟨x.val / 2 ^ a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr (by
          rw [mul_comm, ← pow_add]; exact x.isLt)⟩
        ⟨GateOp.or, [shiftMap (2 * a) 0 (2 * r) (w1 x1),
                     shiftMap (2 * b) (2 * a) (2 * r + s1) (w2 x2)]⟩
      let gsTop := (List.finRange (2 ^ r)).map topGate
      let C : Circuit := ⟨gs1 ++ gs2 ++ gsTop, 0⟩
      have hgs1_len : gs1.length = s1 := shiftGates_len (2 * a) 0 (2 * r) 0 C1.gates
      have hgs2_len : gs2.length = s2 := shiftGates_len (2 * b) (2 * a) (2 * r + s1) 0 C2.gates
      have htop_len : gsTop.length = 2 ^ r := by simp [gsTop]
      have hC_sz : C.size ≤ F a + F b + 2 ^ r := by
        simp only [C, Circuit.size, List.length_append, hgs1_len, hgs2_len, htop_len]
        have hs1 : s1 ≤ F a := hC1_sz
        have hs2 : s2 ≤ F b := hC2_sz
        omega
      have hC_or : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
        intro g hg
        simp only [C, List.mem_append] at hg
        rcases hg with (h1 | h2) | h3
        · exact shiftGates_or (2 * a) 0 (2 * r) 0 C1.gates hC1_or g h1
        · exact shiftGates_or (2 * b) (2 * a) (2 * r + s1) 0 C2.gates hC2_or g h2
        · simp only [gsTop, List.mem_map] at h3
          rcases h3 with ⟨x, _, rfl⟩
          exact ⟨rfl, by simp [topGate]⟩
      apply (hF r (by omega)).2 (F a + F b + 2 ^ r)
      refine ⟨C, hC_sz, hC_or, fun x => ?_⟩
      refine ⟨2 * r + s1 + s2 + x.val, fun i => ?_⟩
      let inp : List Bool := List.ofFn (fun h : Fin (2 * r) => decide (h = i))
      have hinp_len : inp.length = 2 * r := by simp [inp]
      let x1 : Fin (2 ^ a) := ⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩
      let x2 : Fin (2 ^ b) := ⟨x.val / 2 ^ a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr (by
        rw [mul_comm, ← pow_add]; exact x.isLt)⟩
      let u1 := shiftMap (2 * a) 0 (2 * r) (w1 x1)
      let u2 := shiftMap (2 * b) (2 * a) (2 * r + s1) (w2 x2)
      have hu1_lt : u1 < 2 * r + s1 := by
        dsimp only [u1, shiftMap]
        have := hw1_lt x1
        split_ifs <;> omega
      have hu2_lt : u2 < 2 * r + s1 + s2 := by
        dsimp only [u2, shiftMap]
        have := hw2_lt x2
        split_ifs <;> omega
      have hidx_top : s1 + s2 + x.val < C.gates.length := by
        simp only [C, List.length_append, hgs1_len, hgs2_len, htop_len]
        have := x.isLt
        omega
      have hgate_top : gateAt C (s1 + s2 + x.val) = ⟨GateOp.or, [u1, u2]⟩ := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_top,
          Option.getD_some, C]
        have h1 : (gs1 ++ gs2 ++ gsTop)[s1 + s2 + x.val]'hidx_top = gsTop[x.val]'(by omega) := by
          rw [List.getElem_append_right (by simp [hgs1_len, hgs2_len])]
          congr 1
          simp only [List.length_append, hgs1_len, hgs2_len]
          omega
        rw [h1]
        simp only [gsTop, List.getElem_map, List.getElem_finRange, topGate, u1, u2, x1, x2]
        rfl
      have hread_top : ∀ v ∈ (gateAt C (s1 + s2 + x.val)).inputs, v < inp.length + (s1 + s2 + x.val) := by
        rw [hgate_top]
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> omega
      have htop_eval : (C.wires inp).getD (2 * r + s1 + s2 + x.val) false =
          ((C.wires inp).getD u1 false || (C.wires inp).getD u2 false) := by
        have hpos : 2 * r + s1 + s2 + x.val = inp.length + (s1 + s2 + x.val) := by omega
        rw [hpos, wires_getD_gate C inp (s1 + s2 + x.val) hidx_top hread_top, hgate_top]
        simp [GateOp.eval]
      rw [htop_eval]
      set W1 := gs1.foldl stepWires inp
      set W2 := gs2.foldl stepWires W1
      have hW1_len : W1.length = 2 * r + s1 := by
        have := (foldl_step_len_prefix gs1 inp).1
        rw [hinp_len, hgs1_len] at this
        exact this
      have hW2_len : W2.length = 2 * r + s1 + s2 := by
        have := (foldl_step_len_prefix gs2 W1).1
        rw [hW1_len, hgs2_len] at this
        exact this
      have hC_eq : C.wires inp = gsTop.foldl stepWires W2 := by
        change (gs1 ++ gs2 ++ gsTop).foldl stepWires inp = _
        rw [List.foldl_append, List.foldl_append]
      have hu1_W1 : (C.wires inp).getD u1 false = W1.getD u1 false := by
        rw [hC_eq, (foldl_step_len_prefix gsTop W2).2 u1 (by omega),
          (foldl_step_len_prefix gs2 W1).2 u1 (by omega)]
      have hu2_W2 : (C.wires inp).getD u2 false = W2.getD u2 false := by
        rw [hC_eq, (foldl_step_len_prefix gsTop W2).2 u2 (by omega)]
      rw [hu1_W1, hu2_W2]
      by_cases hi_low : i.val < 2 * a
      · let i1 : Fin (2 * a) := ⟨i.val, hi_low⟩
        have hW1_u1 : W1.getD u1 false =
            (C1.wires (List.ofFn (fun h : Fin (2 * a) => decide (h = i1)))).getD (w1 x1) false := by
          apply foldl_shiftGates_eval (2 * a) 0 (2 * r) (by omega) 0 C1.gates
            (fun g hg => (hC1_or g hg).1) (List.ofFn (fun h : Fin (2 * a) => decide (h = i1))) inp
            (by simp) (by omega) ?_ (w1 x1) (by simpa using hw1_lt x1)
          intro u hu
          have hu' : u < 2 * a := by omega
          have hmap : shiftMap (2 * a) 0 (2 * r) u = u := by simp [shiftMap, hu']
          rw [hmap]
          simp only [inp, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
            List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * a) => decide (h = i1))).length),
            List.getElem_ofFn, Option.getD_some]
          apply decide_eq_decide.mpr
          simp [Fin.ext_iff, i1]
        have hW2_u2 : W2.getD u2 false = false := by
          have h1 : W2.getD u2 false = (C2.wires (List.replicate (2 * b) false)).getD (w2 x2) false := by
            apply foldl_shiftGates_eval (2 * b) (2 * a) (2 * r + s1) (by omega) 0 C2.gates
              (fun g hg => (hC2_or g hg).1) (List.replicate (2 * b) false) W1
              (by simp) (by omega) ?_ (w2 x2) (by simpa using hw2_lt x2)
            intro u hu
            have hu' : u < 2 * b := by omega
            have hmap : shiftMap (2 * b) (2 * a) (2 * r + s1) u = 2 * a + u := by simp [shiftMap, hu']
            rw [hmap, (foldl_step_len_prefix gs1 inp).2 (2 * a + u) (by omega)]
            simp only [inp, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega : 2 * a + u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
              List.getElem?_eq_getElem (by simp; omega : u < (List.replicate (2 * b) false).length),
              List.getElem_ofFn, List.getElem_replicate, Option.getD_some]
            have hne : (⟨2 * a + u, by omega⟩ : Fin (2 * r)) ≠ i := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [h1]
          apply foldl_or_all_false C2.gates (fun g hg => (hC2_or g hg).1) (List.replicate (2 * b) false)
          intro j
          by_cases hj : j < 2 * b
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : j < (List.replicate (2 * b) false).length)]
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (List.replicate (2 * b) false).length ≤ j)]
        rw [hW1_u1, hW2_u2, Bool.or_false, hw1_ev x1 i1]
        have hbit : x1.val.testBit (i1.val / 2) = x.val.testBit (i.val / 2) := by
          dsimp only [x1, i1]
          rw [Nat.testBit_mod_two_pow]
          have : i.val / 2 < a := by omega
          simp [this]
        rw [hbit]
      · let i2 : Fin (2 * b) := ⟨i.val - 2 * a, by have := i.isLt; omega⟩
        have hW1_u1 : W1.getD u1 false = false := by
          have h1 : W1.getD u1 false = (C1.wires (List.replicate (2 * a) false)).getD (w1 x1) false := by
            apply foldl_shiftGates_eval (2 * a) 0 (2 * r) (by omega) 0 C1.gates
              (fun g hg => (hC1_or g hg).1) (List.replicate (2 * a) false) inp
              (by simp) (by omega) ?_ (w1 x1) (by simpa using hw1_lt x1)
            intro u hu
            have hu' : u < 2 * a := by omega
            have hmap : shiftMap (2 * a) 0 (2 * r) u = u := by simp [shiftMap, hu']
            rw [hmap]
            simp only [inp, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
              List.getElem?_eq_getElem (by simp; omega : u < (List.replicate (2 * a) false).length),
              List.getElem_ofFn, List.getElem_replicate, Option.getD_some]
            have hne : (⟨u, by omega⟩ : Fin (2 * r)) ≠ i := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [h1]
          apply foldl_or_all_false C1.gates (fun g hg => (hC1_or g hg).1) (List.replicate (2 * a) false)
          intro j
          by_cases hj : j < 2 * a
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : j < (List.replicate (2 * a) false).length)]
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (List.replicate (2 * a) false).length ≤ j)]
        have hW2_u2 : W2.getD u2 false =
            (C2.wires (List.ofFn (fun h : Fin (2 * b) => decide (h = i2)))).getD (w2 x2) false := by
          apply foldl_shiftGates_eval (2 * b) (2 * a) (2 * r + s1) (by omega) 0 C2.gates
            (fun g hg => (hC2_or g hg).1) (List.ofFn (fun h : Fin (2 * b) => decide (h = i2))) W1
            (by simp) (by omega) ?_ (w2 x2) (by simpa using hw2_lt x2)
          intro u hu
          have hu' : u < 2 * b := by omega
          have hmap : shiftMap (2 * b) (2 * a) (2 * r + s1) u = 2 * a + u := by simp [shiftMap, hu']
          rw [hmap, (foldl_step_len_prefix gs1 inp).2 (2 * a + u) (by omega)]
          simp only [inp, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega : 2 * a + u < (List.ofFn (fun h : Fin (2 * r) => decide (h = i))).length),
            List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * b) => decide (h = i2))).length),
            List.getElem_ofFn, Option.getD_some]
          apply decide_eq_decide.mpr
          simp only [Fin.ext_iff, i2]
          omega
        rw [hW1_u1, hW2_u2, Bool.false_or, hw2_ev x2 i2]
        have hbit : x2.val.testBit (i2.val / 2) = x.val.testBit (i.val / 2) := by
          dsimp only [x2, i2]
          rw [Nat.testBit_div_two_pow]
          congr 1
          omega
        have hmod : i2.val % 2 = i.val % 2 := by dsimp only [i2]; omega
        rw [hbit, hmod]

def wireSet (k : Nat) (D : Circuit) (u : Nat) : Finset (Fin (2 * k)) :=
  if h : u < 2 * k then {⟨u, h⟩}
  else
    let g := gateAt D (u - 2 * k)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    if _ha : a < u then
      if _hb : b < u then wireSet k D a ∪ wireSet k D b
      else ∅
    else ∅
termination_by u

lemma wireSet_input (k : Nat) (D : Circuit) {u : Nat} (hu : u < 2 * k) :
    wireSet k D u = {⟨u, hu⟩} := by
  rw [wireSet]
  simp [hu]

lemma wireSet_gate (k : Nat) (D : Circuit)
    (hrb : ReadsBack (2 * k) D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {u : Nat} (hge : 2 * k ≤ u) (hlt : u < 2 * k + D.gates.length) :
    let g := gateAt D (u - 2 * k)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    a < u ∧ b < u ∧ g.op = GateOp.or ∧ g.inputs = [a, b] ∧
    wireSet k D u = wireSet k D a ∪ wireSet k D b := by
  have hj : u - 2 * k < D.gates.length := by omega
  have hgj : gateAt D (u - 2 * k) = D.gates[u - 2 * k]'hj := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hg_mem : gateAt D (u - 2 * k) ∈ D.gates := by rw [hgj]; exact List.getElem_mem hj
  rcases hor _ hg_mem with ⟨hg_op, hg_len⟩
  rcases List.length_eq_two.mp hg_len with ⟨a0, b0, hlist⟩
  have ha_eq : (gateAt D (u - 2 * k)).inputs.getD 0 0 = a0 := by simp [hlist]
  have hb_eq : (gateAt D (u - 2 * k)).inputs.getD 1 0 = b0 := by simp [hlist]
  have ha_lt : a0 < u := by
    have h1 := hrb (u - 2 * k) hj a0 (by rw [hlist]; simp)
    omega
  have hb_lt : b0 < u := by
    have h1 := hrb (u - 2 * k) hj b0 (by rw [hlist]; simp)
    omega
  dsimp only
  rw [ha_eq, hb_eq]
  refine ⟨ha_lt, hb_lt, hg_op, hlist, ?_⟩
  rw [wireSet]
  have hnot : ¬ (u < 2 * k) := by omega
  simp only [hnot, ↓reduceDIte, ha_eq, hb_eq, ha_lt, hb_lt]

lemma eval_wireSet (k : Nat) (D : Circuit)
    (hrb : ReadsBack (2 * k) D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ u < 2 * k + D.gates.length, ∀ l : Fin (2 * k),
      (D.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD u false =
        decide (l ∈ wireSet k D u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu l
    let inp : List Bool := List.ofFn (fun h : Fin (2 * k) => decide (h = l))
    have hinp_len : inp.length = 2 * k := by simp [inp]
    by_cases hlt : u < 2 * k
    · rw [wires_getD_input D inp u (by omega), wireSet_input k D hlt]
      simp only [inp, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega : u < (List.ofFn (fun h : Fin (2 * k) => decide (h = l))).length),
        List.getElem_ofFn, Option.getD_some, Finset.mem_singleton]
      exact decide_eq_decide.mpr eq_comm
    · have hge : 2 * k ≤ u := by omega
      rcases wireSet_gate k D hrb hor hge hu with ⟨ha_lt, hb_lt, hg_op, hg_in, hws⟩
      set a := (gateAt D (u - 2 * k)).inputs.getD 0 0
      set b := (gateAt D (u - 2 * k)).inputs.getD 1 0
      have hj : u - 2 * k < D.gates.length := by omega
      have hread : ∀ v ∈ (gateAt D (u - 2 * k)).inputs, v < inp.length + (u - 2 * k) := by
        intro v hv
        have := hrb (u - 2 * k) hj v hv
        omega
      have hu_eq : u = inp.length + (u - 2 * k) := by omega
      rw [hu_eq, wires_getD_gate D inp (u - 2 * k) hj hread, hg_op, hg_in]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [ih a ha_lt (by omega) l, ih b hb_lt (by omega) l, ← hu_eq, hws, Bool.eq_iff_iff]
      simp [Finset.mem_union]

lemma two_pow_add_le_two_pow_sum {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  rw [pow_add]
  nlinarith

lemma tree_charge (F : Nat → Nat) (hF0 : F 0 = 0) (hF1 : F 1 = 0)
    (hFsplit : ∀ a b, F (a + b) ≤ F a + F b + 2 ^ (a + b))
    (k : Nat) (D : Circuit)
    (hrb : ReadsBack (2 * k) D)
    (hor : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ (u : Nat), u < 2 * k + D.gates.length →
      ∀ A : Finset (Fin (2 * k)), A ⊆ wireSet k D u →
        ∃ wt : Nat → Nat,
          F A.card ≤ (Finset.Ico (2 * k) (2 * k + D.gates.length)).sum wt ∧
          (∀ g, 0 < wt g → 2 * k ≤ g ∧ g ≤ u ∧ wireSet k D g ⊆ wireSet k D u) ∧
          ∀ g, wt g ≤ if (A ∩ wireSet k D g).card = 0 then 0 else 2 ^ (A ∩ wireSet k D g).card := by
  set G := Finset.Ico (2 * k) (2 * k + D.gates.length)
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu A hA
    by_cases hle1 : A.card ≤ 1
    · refine ⟨fun _ => 0, ?_, fun _ h => by dsimp only at h; omega, fun _ => by simp⟩
      have h01 : A.card = 0 ∨ A.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, hF0]; simp
      · rw [h1, hF1]; simp
    · have hge2 : 2 ≤ A.card := by omega
      have hge : 2 * k ≤ u := by
        by_contra hlt
        have hlt' : u < 2 * k := by omega
        have hws := wireSet_input k D hlt'
        rw [hws] at hA
        have hcard : A.card ≤ 1 := by
          calc A.card ≤ ({⟨u, hlt'⟩} : Finset (Fin (2 * k))).card := Finset.card_le_card hA
            _ = 1 := Finset.card_singleton _
        omega
      rcases wireSet_gate k D hrb hor hge hu with ⟨ha_lt, hb_lt, _, _, hws_eq⟩
      set a := (gateAt D (u - 2 * k)).inputs.getD 0 0
      set b := (gateAt D (u - 2 * k)).inputs.getD 1 0
      let A1 := A ∩ wireSet k D a
      let A2 := A \ A1
      have hA1_sub : A1 ⊆ wireSet k D a := Finset.inter_subset_right
      have hA2_sub : A2 ⊆ wireSet k D b := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnot1⟩
        have hxu : x ∈ wireSet k D a ∪ wireSet k D b := by rw [← hws_eq]; exact hA hxA
        rcases Finset.mem_union.mp hxu with hxa | hxb
        · exact absurd (Finset.mem_inter.mpr ⟨hxA, hxa⟩) hxnot1
        · exact hxb
      have hdisj : Disjoint A1 A2 := Finset.disjoint_sdiff
      have hunion : A1 ∪ A2 = A := by
        ext x
        simp only [A1, A2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hcard_add : A1.card + A2.card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      by_cases hA1_e : A1 = ∅
      · have hA2_eq : A2 = A := by rw [← hunion, hA1_e, Finset.empty_union]
        rw [hA2_eq] at hA2_sub
        rcases ih b hb_lt (by omega) A hA2_sub with ⟨wt2, hsum2, hsup2, hcap2⟩
        refine ⟨wt2, hsum2, fun g hg => ?_, hcap2⟩
        rcases hsup2 g hg with ⟨hg1, hg2, hg3⟩
        exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 hb_lt),
          Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_right)⟩
      · by_cases hA2_e : A2 = ∅
        · have hA1_eq : A1 = A := by rw [← hunion, hA2_e, Finset.union_empty]
          rw [hA1_eq] at hA1_sub
          rcases ih a ha_lt (by omega) A hA1_sub with ⟨wt1, hsum1, hsup1, hcap1⟩
          refine ⟨wt1, hsum1, fun g hg => ?_, hcap1⟩
          rcases hsup1 g hg with ⟨hg1, hg2, hg3⟩
          exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 ha_lt),
            Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_left)⟩
        · rcases ih a ha_lt (by omega) A1 hA1_sub with ⟨wt1, hsum1, hsup1, hcap1⟩
          rcases ih b hb_lt (by omega) A2 hA2_sub with ⟨wt2, hsum2, hsup2, hcap2⟩
          have hwt1_u : wt1 u = 0 := by
            by_contra hne
            have := (hsup1 u (by omega)).2.1
            omega
          have hwt2_u : wt2 u = 0 := by
            by_contra hne
            have := (hsup2 u (by omega)).2.1
            omega
          let wt : Nat → Nat := fun g => if g = u then 2 ^ A.card else wt1 g + wt2 g
          have hu_mem : u ∈ G := Finset.mem_Ico.mpr ⟨hge, hu⟩
          refine ⟨wt, ?_, ?_, ?_⟩
          · have hsum_wt : G.sum wt = 2 ^ A.card + G.sum wt1 + G.sum wt2 := by
              have h1 : ∀ g ∈ G, wt g = (if g = u then 2 ^ A.card else 0) + wt1 g + wt2 g := by
                intro g _
                dsimp only [wt]
                by_cases hgu : g = u
                · subst hgu; simp [hwt1_u, hwt2_u]
                · simp [hgu]
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
              simp [hu_mem]
            rw [hsum_wt, ← hcard_add]
            have hsp := hFsplit A1.card A2.card
            omega
          · intro g hg
            dsimp only [wt] at hg
            by_cases hgu : g = u
            · subst hgu
              exact ⟨hge, le_refl _, Finset.Subset.refl _⟩
            · simp only [hgu, ↓reduceIte] at hg
              by_cases h1 : 0 < wt1 g
              · rcases hsup1 g h1 with ⟨hg1, hg2, hg3⟩
                exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 ha_lt),
                  Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_left)⟩
              · have h2 : 0 < wt2 g := by omega
                rcases hsup2 g h2 with ⟨hg1, hg2, hg3⟩
                exact ⟨hg1, le_of_lt (lt_of_le_of_lt hg2 hb_lt),
                  Finset.Subset.trans hg3 (by rw [hws_eq]; exact Finset.subset_union_right)⟩
          · intro g
            dsimp only [wt]
            by_cases hgu : g = u
            · subst hgu
              have hinter : A ∩ wireSet k D g = A := Finset.inter_eq_left.mpr hA
              rw [hinter]
              have hne0 : A.card ≠ 0 := by omega
              simp [hne0]
            · simp only [hgu, ↓reduceIte]
              have hB_disj : Disjoint (A1 ∩ wireSet k D g) (A2 ∩ wireSet k D g) :=
                hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
              have hB_union : (A1 ∩ wireSet k D g) ∪ (A2 ∩ wireSet k D g) = A ∩ wireSet k D g := by
                rw [← Finset.union_inter_distrib_right, hunion]
              have hB_card : (A1 ∩ wireSet k D g).card + (A2 ∩ wireSet k D g).card =
                  (A ∩ wireSet k D g).card := by
                rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
              have hc1 := hcap1 g
              have hc2 := hcap2 g
              by_cases h1 : (A1 ∩ wireSet k D g).card = 0 <;> by_cases h2 : (A2 ∩ wireSet k D g).card = 0
              · have h0 : (A ∩ wireSet k D g).card = 0 := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [h0, ↓reduceIte]
                omega
              · have hne0 : (A ∩ wireSet k D g).card ≠ 0 := by omega
                have heq : (A2 ∩ wireSet k D g).card = (A ∩ wireSet k D g).card := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]
                rw [heq] at hc2
                omega
              · have hne0 : (A ∩ wireSet k D g).card ≠ 0 := by omega
                have heq : (A1 ∩ wireSet k D g).card = (A ∩ wireSet k D g).card := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]
                rw [heq] at hc1
                omega
              · have hne0 : (A ∩ wireSet k D g).card ≠ 0 := by omega
                simp only [h1, h2, ↓reduceIte] at hc1 hc2
                simp only [hne0, ↓reduceIte]
                have hpow := two_pow_add_le_two_pow_sum (by omega : 1 ≤ (A1 ∩ wireSet k D g).card)
                  (by omega : 1 ≤ (A2 ∩ wireSet k D g).card)
                rw [hB_card] at hpow
                omega

def compat {k : Nat} (S : Finset (Fin (2 * k))) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z => ∀ l ∈ S, z ⟨l.val / 2, by have := l.isLt; omega⟩ = decide (l.val % 2 = 1))

def consistent {k : Nat} (S : Finset (Fin (2 * k))) : Prop :=
  ∀ l1 ∈ S, ∀ l2 ∈ S, l1.val / 2 = l2.val / 2 → l1 = l2

def coords {k : Nat} (S : Finset (Fin (2 * k))) : Finset (Fin k) :=
  S.image (fun l => ⟨l.val / 2, by have := l.isLt; omega⟩)

lemma coords_card_of_consistent {k : Nat} {S : Finset (Fin (2 * k))} (hc : consistent S) :
    (coords S).card = S.card := by
  apply Finset.card_image_of_injOn
  intro l1 h1 l2 h2 heq
  apply hc l1 h1 l2 h2
  exact congrArg Fin.val heq

lemma card_compat_of_consistent {k : Nat} {S : Finset (Fin (2 * k))} (hc : consistent S) :
    (compat S).card = 2 ^ (k - S.card) ∧ S.card ≤ k := by
  have hcc : (coords S).card = S.card := coords_card_of_consistent hc
  have hle : S.card ≤ k := by
    rw [← hcc]
    calc (coords S).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hval_ex : ∀ j : Fin k, j ∈ coords S → ∃ l ∈ S, l.val / 2 = j.val := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨l, hlS, hlj⟩
    exact ⟨l, hlS, congrArg Fin.val hlj⟩
  let forced : Fin k → Bool := fun j =>
    if h : j ∈ coords S then decide ((Classical.choose (hval_ex j h)).val % 2 = 1) else false
  have hforced_eq : ∀ l ∈ S, forced ⟨l.val / 2, by have := l.isLt; omega⟩ = decide (l.val % 2 = 1) := by
    intro l hlS
    have hj : (⟨l.val / 2, by have := l.isLt; omega⟩ : Fin k) ∈ coords S :=
      Finset.mem_image.mpr ⟨l, hlS, rfl⟩
    simp only [forced, hj, ↓reduceDIte]
    have hspec := Classical.choose_spec (hval_ex _ hj)
    have hleq : Classical.choose (hval_ex _ hj) = l := hc _ hspec.1 l hlS hspec.2
    rw [hleq]
  let e : {z : Fin k → Bool // z ∈ compat S} ≃ ({j : Fin k // j ∉ coords S} → Bool) :=
    { toFun := fun z j => z.1 j.1
      invFun := fun f =>
        ⟨fun j => if hj : j ∈ coords S then forced j else f ⟨j, hj⟩, by
          simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and]
          intro l hlS
          have hj : (⟨l.val / 2, by have := l.isLt; omega⟩ : Fin k) ∈ coords S :=
            Finset.mem_image.mpr ⟨l, hlS, rfl⟩
          simp only [hj, ↓reduceDIte]
          exact hforced_eq l hlS⟩
      left_inv := by
        rintro ⟨z, hz⟩
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ coords S
        · simp only [hj, ↓reduceDIte]
          rcases hval_ex j hj with ⟨l, hlS, hlj⟩
          have hj_eq : j = ⟨l.val / 2, by have := l.isLt; omega⟩ := Fin.ext hlj.symm
          rw [hj_eq, hforced_eq l hlS]
          exact ((Finset.mem_filter.mp hz).2 l hlS).symm
        · simp [hj]
      right_inv := by
        intro f
        funext ⟨j, hj⟩
        simp [hj] }
  have hcard_sub : (compat S).card = Fintype.card {z : Fin k → Bool // z ∈ compat S} :=
    (Fintype.card_coe (compat S)).symm
  rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  have hfree : Fintype.card {j : Fin k // j ∉ coords S} = k - S.card := by
    have h1 : Fintype.card {j : Fin k // j ∉ coords S} = (Finset.univ \ coords S).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
          invFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_sdiff.mp hj).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcc]
  rw [hfree]
  exact ⟨rfl, hle⟩

def targetWord {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun l : Fin (2 * k) =>
    ∃ j ∈ keep b i, l.val = 2 * j.val + (if code i j then 1 else 0))

lemma targetWord_consistent {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    consistent (targetWord code keep b i) := by
  intro l1 h1 l2 h2 hdiv
  rcases (Finset.mem_filter.mp h1).2 with ⟨j1, _, hj1⟩
  rcases (Finset.mem_filter.mp h2).2 with ⟨j2, _, hj2⟩
  have hj_eq : j1 = j2 := by
    apply Fin.ext
    have h1d : l1.val / 2 = j1.val := by cases hc : code i j1 <;> simp [hc] at hj1 <;> omega
    have h2d : l2.val / 2 = j2.val := by cases hc : code i j2 <;> simp [hc] at hj2 <;> omega
    omega
  subst hj_eq
  exact Fin.ext (by omega)

lemma targetWord_coords {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    coords (targetWord code keep b i) = keep b i := by
  ext j
  simp only [coords, targetWord, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨j', hj', hlv⟩, hjeq⟩
    have hj_eq : j' = j := by
      have h1 : l.val / 2 = j'.val := by cases hc : code i j' <;> simp [hc] at hlv <;> omega
      have h2 : l.val / 2 = j.val := congrArg Fin.val hjeq
      exact Fin.ext (by omega)
    exact hj_eq ▸ hj'
  · intro hj
    let l : Fin (2 * k) := ⟨2 * j.val + (if code i j then 1 else 0), by
      have := j.isLt; cases code i j <;> dsimp <;> omega⟩
    refine ⟨l, ⟨j, hj, rfl⟩, ?_⟩
    apply Fin.ext
    dsimp only [l]
    cases code i j <;> dsimp <;> omega

lemma targetWord_card {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) :
    (targetWord code keep b i).card = (keep b i).card := by
  rw [← coords_card_of_consistent (targetWord_consistent code keep b i), targetWord_coords]

lemma mem_targetWord_of_mem {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (b : Bool) (i : Fin n) {j : Fin k} (hj : j ∈ keep b i) :
    (⟨2 * j.val + (if code i j then 1 else 0), by
      have := j.isLt; cases code i j <;> dsimp <;> omega⟩ : Fin (2 * k)) ∈ targetWord code keep b i := by
  simp only [targetWord, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hj, rfl⟩

lemma not_targetWord_subset_of_ne {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i1 i2 : Fin n} (hne : i1 ≠ i2) (b1 b2 : Bool) :
    ¬ (targetWord code keep b1 i1 ⊆ targetWord code keep b2 i2) := by
  intro hsub
  cases b1 with
  | false =>
    rcases hsep i1 i2 hne with ⟨j, hj1, _, hcode⟩
    have hl := hsub (mem_targetWord_of_mem code keep false i1 hj1)
    rcases (Finset.mem_filter.mp hl).2 with ⟨j', _, hval⟩
    dsimp only at hval
    have hj_eq : j = j' := by
      apply Fin.ext
      cases hc1 : code i1 j <;> cases hc2 : code i2 j' <;> simp [hc1, hc2] at hval <;> omega
    subst hj_eq
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hval hcode
  | true =>
    rcases hsep i2 i1 hne.symm with ⟨j, _, hj1, hcode⟩
    have hl := hsub (mem_targetWord_of_mem code keep true i1 hj1)
    rcases (Finset.mem_filter.mp hl).2 with ⟨j', _, hval⟩
    dsimp only at hval
    have hj_eq : j = j' := by
      apply Fin.ext
      cases hc1 : code i1 j <;> cases hc2 : code i2 j' <;> simp [hc1, hc2] at hval <;> omega
    subst hj_eq
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hval hcode

lemma main_aux (F : Nat → Nat) (hF0 : F 0 = 0)
    (hF : ∀ r, 0 < r → decPred r (F r) ∧ ∀ s, decPred r s → F r ≤ s)
    (k n d : Nat) (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (D : Circuit) (hD_sz : D.size ≤ d) (hD_rb : ReadsBack (2 * k) D)
    (hD_or : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hD_ev : ∀ (b : Bool) (i : Fin n), ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
      (D.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD w false =
        decide (l ∈ targetWord code keep b i)) :
    (Finset.univ.sum (fun i : Fin n =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0)))) ≤ 2 ^ k * d := by
  have hF1 : F 1 = 0 := Nat.eq_zero_of_le_zero ((hF 1 (by omega)).2 0 dec_one_zero)
  have hFsplit : ∀ a b, F (a + b) ≤ F a + F b + 2 ^ (a + b) := dec_split F hF0 hF
  let wOf : Bool → Fin n → Nat := fun b i => Classical.choose (hD_ev b i)
  have hw_lt : ∀ b i, wOf b i < 2 * k + D.gates.length :=
    fun b i => (Classical.choose_spec (hD_ev b i)).1
  have hw_ws : ∀ b i, wireSet k D (wOf b i) = targetWord code keep b i := by
    intro b i
    ext l
    have h1 := (Classical.choose_spec (hD_ev b i)).2 l
    have h2 := eval_wireSet k D hD_rb hD_or (wOf b i) (hw_lt b i) l
    exact decide_eq_decide.mp (h2.symm.trans h1)
  let G := Finset.Ico (2 * k) (2 * k + D.gates.length)
  have hG_card : G.card = D.size := by simp [G, Circuit.size, Nat.card_Ico]
  let isNest : Fin n → Prop := fun i => keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i
  let Pinc : Finset (Bool × Fin n) :=
    Finset.univ.filter (fun p => ¬ isNest p.2 ∧ 2 ≤ (keep p.1 p.2).card)
  have hPinc_not_sub : ∀ p ∈ Pinc, ∀ b2 i2, p ≠ (b2, i2) →
      ¬ (targetWord code keep p.1 p.2 ⊆ targetWord code keep b2 i2) := by
    intro ⟨b1, i1⟩ hp b2 i2 hne
    rcases (Finset.mem_filter.mp hp).2 with ⟨hnotN, _⟩
    by_cases hi : i1 = i2
    · subst hi
      have hbne : b1 ≠ b2 := fun hb => hne (by subst hb; rfl)
      intro hsub
      have hkeep_sub : keep b1 i1 ⊆ keep b2 i1 := by
        rw [← targetWord_coords code keep b1 i1, ← targetWord_coords code keep b2 i1]
        exact Finset.image_subset_image hsub
      cases b1 <;> cases b2
      · exact hbne rfl
      · exact hnotN (Or.inl hkeep_sub)
      · exact hnotN (Or.inr hkeep_sub)
      · exact hbne rfl
    · exact not_targetWord_subset_of_ne code keep hsep hi b1 b2
  have hPinc_gate : ∀ p ∈ Pinc, wOf p.1 p.2 ∈ G := by
    intro p hp
    have hge2 : 2 ≤ (keep p.1 p.2).card := (Finset.mem_filter.mp hp).2.2
    have hge : 2 * k ≤ wOf p.1 p.2 := by
      by_contra hlt
      have hlt' : wOf p.1 p.2 < 2 * k := by omega
      have h1 : (wireSet k D (wOf p.1 p.2)).card = 1 := by rw [wireSet_input k D hlt']; simp
      rw [hw_ws, targetWord_card] at h1
      omega
    exact Finset.mem_Ico.mpr ⟨hge, hw_lt p.1 p.2⟩
  have hPinc_inj : Set.InjOn (fun p : Bool × Fin n => wOf p.1 p.2) Pinc := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    by_contra hne
    have hws : targetWord code keep p1.1 p1.2 = targetWord code keep p2.1 p2.2 := by
      rw [← hw_ws, ← hw_ws, heq]
    exact hPinc_not_sub p1 hp1 p2.1 p2.2 hne (by rw [hws])
  let Ginc := Pinc.image (fun p => wOf p.1 p.2)
  have hGinc_sub : Ginc ⊆ G := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    exact hPinc_gate p hp
  have hGinc_card : Ginc.card = Pinc.card := Finset.card_image_of_injOn hPinc_inj
  let Gnest := G \ Ginc
  have hG_split : Ginc.card + Gnest.card = G.card := by
    rw [Finset.card_sdiff_of_subset hGinc_sub]
    have hle : Ginc.card ≤ G.card := Finset.card_le_card hGinc_sub
    omega
  let N := Finset.univ.filter isNest
  let Iinc := Finset.univ.filter (fun i : Fin n => ¬ isNest i)
  have hPinc_sum : Pinc.card = Iinc.sum (fun i =>
      (if 2 ≤ (keep false i).card then 1 else 0) + (if 2 ≤ (keep true i).card then 1 else 0)) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Pinc) (t := Iinc)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    have hnotN : ¬ isNest i := (Finset.mem_filter.mp hi).2
    have hfib : Pinc.filter (fun p => p.2 = i) =
        ((Finset.univ : Finset Bool).filter (fun b => 2 ≤ (keep b i).card)).image (fun b => (b, i)) := by
      ext ⟨b, i'⟩
      simp only [Pinc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨b', h2, rfl, rfl⟩; exact ⟨⟨hnotN, h2⟩, rfl⟩
    rw [hfib, Finset.card_image_of_injOn (fun b1 _ b2 _ h => congrArg Prod.fst h)]
    have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hbool]
    by_cases h0 : 2 ≤ (keep false i).card <;> by_cases h1 : 2 ≤ (keep true i).card <;>
      simp [h0, h1, Finset.filter_insert, Finset.filter_singleton]
  let bLong : Fin n → Bool := fun i => if keep false i ⊆ keep true i then true else false
  have hLong_sub : ∀ i ∈ N, keep false i ⊆ keep (bLong i) i ∧ keep true i ⊆ keep (bLong i) i ∧
      (keep (bLong i) i).card = max (keep false i).card (keep true i).card := by
    intro i hi
    have hN : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i := (Finset.mem_filter.mp hi).2
    by_cases hsub : keep false i ⊆ keep true i
    · have hbl : bLong i = true := if_pos hsub
      rw [hbl]
      have hle : (keep false i).card ≤ (keep true i).card := Finset.card_le_card hsub
      exact ⟨hsub, Finset.Subset.refl _, by omega⟩
    · have hsub2 : keep true i ⊆ keep false i := hN.resolve_left hsub
      have hbl : bLong i = false := if_neg hsub
      rw [hbl]
      have hle : (keep true i).card ≤ (keep false i).card := Finset.card_le_card hsub2
      exact ⟨Finset.Subset.refl _, hsub2, by omega⟩
  let cube : Fin n → Finset (Fin k → Bool) := fun i => compat (targetWord code keep (bLong i) i)
  have hcube_card : ∀ i ∈ N, (cube i).card =
      2 ^ (k - max (keep false i).card (keep true i).card) := by
    intro i hi
    have h1 := (card_compat_of_consistent (targetWord_consistent code keep (bLong i) i)).1
    rw [targetWord_card, (hLong_sub i hi).2.2] at h1
    exact h1
  have hcube_disj : ∀ i1 ∈ N, ∀ i2 ∈ N, i1 ≠ i2 → Disjoint (cube i1) (cube i2) := by
    intro i1 hi1 i2 hi2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases hsep i1 i2 hne with ⟨j, hj1, hj2, hcode⟩
    have hj1' : j ∈ keep (bLong i1) i1 := (hLong_sub i1 hi1).1 hj1
    have hj2' : j ∈ keep (bLong i2) i2 := (hLong_sub i2 hi2).2.1 hj2
    have hl1 := mem_targetWord_of_mem code keep (bLong i1) i1 hj1'
    have hl2 := mem_targetWord_of_mem code keep (bLong i2) i2 hj2'
    have hz1' := (Finset.mem_filter.mp hz1).2 _ hl1
    have hz2' := (Finset.mem_filter.mp hz2).2 _ hl2
    have hidx1 : (⟨(2 * j.val + if code i1 j then 1 else 0) / 2, by
        have := j.isLt; cases code i1 j <;> dsimp <;> omega⟩ : Fin k) = j := by
      apply Fin.ext; cases code i1 j <;> dsimp <;> omega
    have hidx2 : (⟨(2 * j.val + if code i2 j then 1 else 0) / 2, by
        have := j.isLt; cases code i2 j <;> dsimp <;> omega⟩ : Fin k) = j := by
      apply Fin.ext; cases code i2 j <;> dsimp <;> omega
    dsimp only at hz1' hz2'
    rw [hidx1] at hz1'
    rw [hidx2] at hz2'
    cases hc1 : code i1 j <;> cases hc2 : code i2 j <;> simp [hc1, hc2] at hz1' hz2' hcode
    · rw [hz1'] at hz2'; exact Bool.false_ne_true hz2'
    · rw [hz1'] at hz2'; exact Bool.false_ne_true hz2'.symm
  have hwt_ex : ∀ i : Fin n, ∃ wt : Nat → Nat,
      F (targetWord code keep (bLong i) i).card ≤ G.sum wt ∧
      (∀ g, 0 < wt g → 2 * k ≤ g ∧ g ≤ wOf (bLong i) i ∧
        wireSet k D g ⊆ targetWord code keep (bLong i) i) ∧
      ∀ g, wt g ≤ if (targetWord code keep (bLong i) i ∩ wireSet k D g).card = 0 then 0
        else 2 ^ (targetWord code keep (bLong i) i ∩ wireSet k D g).card := by
    intro i
    have hsub : targetWord code keep (bLong i) i ⊆ wireSet k D (wOf (bLong i) i) := by
      rw [hw_ws]
    rcases tree_charge F hF0 hF1 hFsplit k D hD_rb hD_or (wOf (bLong i) i) (hw_lt (bLong i) i)
      (targetWord code keep (bLong i) i) hsub with ⟨wt, h1, h2, h3⟩
    refine ⟨wt, h1, fun g hg => ?_, h3⟩
    rcases h2 g hg with ⟨ha, hb, hc⟩
    rw [hw_ws] at hc
    exact ⟨ha, hb, hc⟩
  let wtOf : Fin n → Nat → Nat := fun i => Classical.choose (hwt_ex i)
  have hwt_sum : ∀ i, F (targetWord code keep (bLong i) i).card ≤ G.sum (wtOf i) :=
    fun i => (Classical.choose_spec (hwt_ex i)).1
  have hwt_sup : ∀ i g, 0 < wtOf i g → 2 * k ≤ g ∧ g ≤ wOf (bLong i) i ∧
      wireSet k D g ⊆ targetWord code keep (bLong i) i :=
    fun i => (Classical.choose_spec (hwt_ex i)).2.1
  have hwt_cap : ∀ i g, wtOf i g ≤
      if (targetWord code keep (bLong i) i ∩ wireSet k D g).card = 0 then 0
      else 2 ^ (targetWord code keep (bLong i) i ∩ wireSet k D g).card :=
    fun i => (Classical.choose_spec (hwt_ex i)).2.2
  have hwt_zero_inc : ∀ i ∈ N, ∀ g ∈ Ginc, wtOf i g = 0 := by
    intro i hi g hg
    by_contra hne
    have hsub := (hwt_sup i g (by omega)).2.2
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    rw [hw_ws] at hsub
    have hne_p : p ≠ (bLong i, i) := by
      intro heq
      have hiN : isNest i := (Finset.mem_filter.mp hi).2
      have hnotN : ¬ isNest p.2 := (Finset.mem_filter.mp hp).2.1
      rw [heq] at hnotN
      exact hnotN hiN
    exact hPinc_not_sub p hp (bLong i) i hne_p hsub
  have hwt_sum_nest : ∀ i ∈ N, F (max (keep false i).card (keep true i).card) ≤ Gnest.sum (wtOf i) := by
    intro i hi
    have h1 := hwt_sum i
    rw [targetWord_card, (hLong_sub i hi).2.2] at h1
    have hG_eq : G.sum (wtOf i) = Gnest.sum (wtOf i) + Ginc.sum (wtOf i) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hGinc_sub]
    have hzero : Ginc.sum (wtOf i) = 0 := Finset.sum_eq_zero (fun g hg => hwt_zero_inc i hi g hg)
    omega
  have hgate_bound : ∀ g ∈ Gnest,
      N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) ≤ 2 ^ k := by
    intro g _
    let Ng := N.filter (fun i => 0 < wtOf i g)
    have hsum_eq : N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) =
        Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ N)
      intro i hi hnot
      have h0 : wtOf i g = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      simp [h0]
    rw [hsum_eq]
    by_cases hNg : Ng = ∅
    · rw [hNg]; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hNg with ⟨i0, hi0⟩
      have hsub0 : wireSet k D g ⊆ targetWord code keep (bLong i0) i0 :=
        (hwt_sup i0 g (Finset.mem_filter.mp hi0).2).2.2
      have hcons_g : consistent (wireSet k D g) := by
        intro l1 hl1 l2 hl2
        exact targetWord_consistent code keep (bLong i0) i0 l1 (hsub0 hl1) l2 (hsub0 hl2)
      rcases card_compat_of_consistent hcons_g with ⟨hcompat_card, hcard_le_k⟩
      have hstep1 : Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g) ≤
          Ng.sum (fun i => (cube i).card * 2 ^ (wireSet k D g).card) := by
        apply Finset.sum_le_sum
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiN, hpos⟩
        have hsub_i : wireSet k D g ⊆ targetWord code keep (bLong i) i := (hwt_sup i g hpos).2.2
        have hinter : targetWord code keep (bLong i) i ∩ wireSet k D g = wireSet k D g :=
          Finset.inter_eq_right.mpr hsub_i
        have hcap_i := hwt_cap i g
        rw [hinter] at hcap_i
        have hwt_le : wtOf i g ≤ 2 ^ (wireSet k D g).card := by
          split_ifs at hcap_i with hz
          · omega
          · exact hcap_i
        rw [← hcube_card i hiN]
        exact Nat.mul_le_mul_left _ hwt_le
      have hbi_sub : Ng.biUnion cube ⊆ compat (wireSet k D g) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hzi⟩
        have hsub_i : wireSet k D g ⊆ targetWord code keep (bLong i) i :=
          (hwt_sup i g (Finset.mem_filter.mp hi).2).2.2
        simp only [cube, compat, Finset.mem_filter, Finset.mem_univ, true_and] at hzi ⊢
        intro l hl
        exact hzi l (hsub_i hl)
      have hbi_card : (Ng.biUnion cube).card = Ng.sum (fun i => (cube i).card) := by
        apply Finset.card_biUnion
        intro i1 hi1 i2 hi2 hne
        exact hcube_disj i1 (Finset.mem_filter.mp hi1).1 i2 (Finset.mem_filter.mp hi2).1 hne
      calc Ng.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)
          ≤ Ng.sum (fun i => (cube i).card * 2 ^ (wireSet k D g).card) := hstep1
        _ = (Ng.sum (fun i => (cube i).card)) * 2 ^ (wireSet k D g).card := (Finset.sum_mul _ _ _).symm
        _ = (Ng.biUnion cube).card * 2 ^ (wireSet k D g).card := by rw [hbi_card]
        _ ≤ (compat (wireSet k D g)).card * 2 ^ (wireSet k D g).card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hbi_sub)
        _ = 2 ^ (k - (wireSet k D g).card) * 2 ^ (wireSet k D g).card := by rw [hcompat_card]
        _ = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hcard_le_k]
  have hnest_total : N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
      F (max (keep false i).card (keep true i).card)) ≤ 2 ^ k * Gnest.card := by
    calc N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
            F (max (keep false i).card (keep true i).card))
        ≤ N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
            Gnest.sum (wtOf i)) :=
          Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hwt_sum_nest i hi))
      _ = N.sum (fun i => Gnest.sum (fun g =>
            2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.mul_sum _ _ _
      _ = Gnest.sum (fun g => N.sum (fun i =>
            2 ^ (k - max (keep false i).card (keep true i).card) * wtOf i g)) := Finset.sum_comm
      _ ≤ Gnest.sum (fun _ => 2 ^ k) := Finset.sum_le_sum hgate_bound
      _ = Gnest.card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ k * Gnest.card := mul_comm _ _
  have hsplit_univ : (Finset.univ : Finset (Fin n)) = N ∪ Iinc := by
    ext i
    simp only [N, Iinc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact Classical.em (isNest i)
  have hdisj_NI : Disjoint N Iinc := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit_univ, Finset.sum_union hdisj_NI]
  have hsum_N : N.sum (fun i =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0))) =
      N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
        F (max (keep false i).card (keep true i).card)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hN : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i := (Finset.mem_filter.mp hi).2
    simp only [hN, ↓reduceIte]
  have hsum_I : Iinc.sum (fun i =>
      let R := keep false i
      let C := keep true i
      let r := max R.card C.card
      if R ⊆ C ∨ C ⊆ R then 2 ^ (k - r) * F r
      else 2 ^ k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0))) =
      2 ^ k * Ginc.card := by
    rw [hGinc_card, hPinc_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hnotN : ¬ (keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i) :=
      (Finset.mem_filter.mp hi).2
    simp only [hnotN, ↓reduceIte]
  rw [hsum_N, hsum_I]
  calc N.sum (fun i => 2 ^ (k - max (keep false i).card (keep true i).card) *
          F (max (keep false i).card (keep true i).card)) + 2 ^ k * Ginc.card
      ≤ 2 ^ k * Gnest.card + 2 ^ k * Ginc.card := Nat.add_le_add_right hnest_total _
    _ = 2 ^ k * (Ginc.card + Gnest.card) := by ring
    _ = 2 ^ k * D.size := by rw [hG_split, hG_card]
    _ ≤ 2 ^ k * d := Nat.mul_le_mul_left _ hD_sz

end

end PEqualNP.Outside.L_lib_1720_aux

theorem PEqualNP.Outside.L_lib_1720 :
let dec := fun (r budget : ℕ) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ (F : Nat → Nat), F 0 = 0 →
  (∀ r, 0 < r → dec r (F r) ∧ ∀ s, dec r s → F r ≤ s) →
  ∀ (k n d : Nat) (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)),
  (∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j) →
  decoder k d (Finset.univ.image (fun a : Bool × Fin n =>
    Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep a.1 a.2,
      l.val = 2*j.val + (if code a.2 j then 1 else 0)))) →
  (Finset.univ.sum (fun i : Fin n =>
    let R := keep false i
    let C := keep true i
    let r := max R.card C.card
    if R ⊆ C ∨ C ⊆ R then 2^(k-r) * F r
    else 2^k * ((if 2 ≤ R.card then 1 else 0) + (if 2 ≤ C.card then 1 else 0)))) ≤ 2^k * d := by
  intro dec decoder F hF0 hF k n d code keep hsep hdec
  rcases hdec with ⟨D, hD_sz, hD_rb, hD_or, hD_ev⟩
  have hF' : ∀ r, 0 < r → PEqualNP.Outside.L_lib_1720_aux.decPred r (F r) ∧
      ∀ s, PEqualNP.Outside.L_lib_1720_aux.decPred r s → F r ≤ s := hF
  have hD_ev' : ∀ (b : Bool) (i : Fin n), ∃ w < 2 * k + D.size, ∀ l : Fin (2 * k),
      (D.wires (List.ofFn (fun h : Fin (2 * k) => decide (h = l)))).getD w false =
        decide (l ∈ PEqualNP.Outside.L_lib_1720_aux.targetWord code keep b i) := by
    intro b i
    have hmem : PEqualNP.Outside.L_lib_1720_aux.targetWord code keep b i ∈
        Finset.univ.image (fun a : Bool × Fin n =>
          Finset.univ.filter (fun l : Fin (2 * k) => ∃ j ∈ keep a.1 a.2,
            l.val = 2 * j.val + (if code a.2 j then 1 else 0))) := by
      refine Finset.mem_image.mpr ⟨(b, i), Finset.mem_univ _, ?_⟩
      ext l
      simp [PEqualNP.Outside.L_lib_1720_aux.targetWord]
    rcases hD_ev _ hmem with ⟨w, hwlt, hwev⟩
    refine ⟨w, hwlt, fun l => ?_⟩
    exact (hwev l).trans (decide_eq_decide.mpr Iff.rfl)
  exact PEqualNP.Outside.L_lib_1720_aux.main_aux F hF0 hF' k n d code keep hsep D hD_sz hD_rb hD_or hD_ev'
