import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1932_aux

open scoped BigOperators Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def oneHot (m : Nat) (l : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = l))

lemma oneHot_length (m : Nat) (l : Fin m) : (oneHot m l).length = m := by
  simp [oneHot]

lemma oneHot_getD (m : Nat) (l : Fin m) (w : Nat) :
    (oneHot m l).getD w false = decide (w = l.val) := by
  unfold oneHot
  by_cases hw : w < m
  · simp [List.getD, hw, Fin.ext_iff]
  · have hne : w ≠ l.val := by omega
    simp [List.getD, hw, hne]

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def foldWires (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl stepWires x

lemma circuit_wires_eq_foldWires (C : Circuit) (x : List Bool) :
    C.wires x = foldWires x C.gates := rfl

lemma foldWires_length (x : List Bool) (gs : List Gate) :
    (foldWires x gs).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [foldWires]
  | cons g rest ih =>
    simp only [foldWires, List.foldl_cons] at ih ⊢
    rw [ih]; simp [stepWires]; omega

lemma foldWires_append (x : List Bool) (gs1 gs2 : List Gate) :
    foldWires x (gs1 ++ gs2) = foldWires (foldWires x gs1) gs2 := by
  simp [foldWires, List.foldl_append]

lemma foldWires_getD_prefix (x : List Bool) (gs : List Gate) (w : Nat) (hw : w < x.length) :
    (foldWires x gs).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [foldWires, List.foldl_cons] at ih ⊢
    have hw' : w < (stepWires x g).length := by simp [stepWires]; omega
    rw [ih (stepWires x g) hw']
    simp [stepWires, List.getD, hw, List.getElem?_append_left]

lemma foldWires_getD_gate (x : List Bool) (gs : List Gate) (j : Nat) (hj : j < gs.length) :
    (foldWires x gs).getD (x.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (foldWires x (gs.take j)).getD i false) := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by
    have h1 := (List.take_append_drop j gs).symm
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  conv_lhs => rw [hsplit]
  rw [foldWires_append]
  simp only [foldWires, List.foldl_cons]
  set pref := foldWires x (gs.take j)
  have hplen : pref.length = x.length + j := by
    simp [pref, foldWires_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : x.length + j < (stepWires pref gs[j]).length := by
    simp [stepWires, hplen]
  change (foldWires (stepWires pref gs[j]) (gs.drop (j + 1))).getD (x.length + j) false = _
  rw [foldWires_getD_prefix (stepWires pref gs[j]) (gs.drop (j + 1)) (x.length + j) hlt]
  simp only [stepWires, List.getD, List.getElem?_append_right (show pref.length ≤ x.length + j by omega),
    hplen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rfl

def IsBinOr (m : Nat) (gs : List Gate) : Prop :=
  ReadsBack m ⟨gs, 0⟩ ∧ ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2

lemma gateAt_eq_getElem (gs : List Gate) (j : Nat) (hj : j < gs.length) :
    gateAt ⟨gs, 0⟩ j = gs[j] := by
  simp [gateAt, List.getD, hj]

lemma binOr_inputs_pair (g : Gate) (h : g.inputs.length = 2) :
    g.inputs = [g.inputs.getD 0 0, g.inputs.getD 1 0] := by
  match hxs : g.inputs with
  | [a, b] => simp [List.getD]
  | [] => simp [hxs] at h
  | [_] => simp [hxs] at h
  | _ :: _ :: _ :: _ => simp [hxs] at h

lemma binOr_foldWires_getD_gate {m : Nat} {gs : List Gate} (hbin : IsBinOr m gs)
    (x : List Bool) (hx : x.length = m) (j : Nat) (hj : j < gs.length) :
    (foldWires x gs).getD (m + j) false =
      ((foldWires x gs).getD ((gs[j]).inputs.getD 0 0) false ||
       (foldWires x gs).getD ((gs[j]).inputs.getD 1 0) false) := by
  have hg := hbin.2 gs[j] (List.getElem_mem hj)
  have hpair := binOr_inputs_pair gs[j] hg.2
  have hu_mem : (gs[j]).inputs.getD 0 0 ∈ (gateAt ⟨gs, 0⟩ j).inputs := by
    rw [gateAt_eq_getElem gs j hj, hpair]; simp
  have hv_mem : (gs[j]).inputs.getD 1 0 ∈ (gateAt ⟨gs, 0⟩ j).inputs := by
    rw [gateAt_eq_getElem gs j hj, hpair]; simp
  have hu_lt : (gs[j]).inputs.getD 0 0 < m + j := hbin.1 j hj _ hu_mem
  have hv_lt : (gs[j]).inputs.getD 1 0 < m + j := hbin.1 j hj _ hv_mem
  have htake_len : (foldWires x (gs.take j)).length = m + j := by
    rw [foldWires_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpre : ∀ i < m + j, (foldWires x gs).getD i false = (foldWires x (gs.take j)).getD i false := by
    intro i hi
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [foldWires_append]
    exact foldWires_getD_prefix (foldWires x (gs.take j)) (gs.drop j) i (by omega)
  have hval := foldWires_getD_gate x gs j hj
  rw [hx] at hval
  conv_lhs => rw [hval, hg.1, hpair]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
    Bool.or_false]
  rw [hpre _ hu_lt, hpre _ hv_lt]

def supp (C : Circuit) (m : Nat) (w : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun l => (C.wires (oneHot m l)).getD w false = true)

lemma mem_supp_iff (C : Circuit) (m : Nat) (w : Nat) (l : Fin m) :
    l ∈ supp C m w ↔ (C.wires (oneHot m l)).getD w false = true := by
  simp [supp]

lemma supp_input (C : Circuit) (m : Nat) (w : Nat) (hw : w < m) :
    supp C m w = {⟨w, hw⟩} := by
  ext l
  rw [mem_supp_iff, circuit_wires_eq_foldWires,
    foldWires_getD_prefix (oneHot m l) C.gates w (by rw [oneHot_length]; exact hw),
    oneHot_getD]
  simp [Fin.ext_iff, eq_comm]

lemma supp_gate {m : Nat} {C : Circuit} (hbin : IsBinOr m C.gates) (j : Nat) (hj : j < C.gates.length) :
    supp C m (m + j) =
      supp C m ((C.gates[j]).inputs.getD 0 0) ∪ supp C m ((C.gates[j]).inputs.getD 1 0) := by
  ext l
  simp only [mem_supp_iff, Finset.mem_union, circuit_wires_eq_foldWires]
  rw [binOr_foldWires_getD_gate hbin (oneHot m l) (oneHot_length m l) j hj, Bool.or_eq_true]

def stepLvl (acc : List Nat) (g : Gate) : List Nat :=
  let u := g.inputs.getD 0 0
  let v := g.inputs.getD 1 0
  acc ++ [max (acc.getD u 0) (acc.getD v 0) + 1]

def wireLvl (m : Nat) (gs : List Gate) : List Nat :=
  gs.foldl stepLvl (List.replicate m 0)

def stepSupps (m : Nat) (acc : List (Finset (Fin m))) (g : Gate) : List (Finset (Fin m)) :=
  let u := g.inputs.getD 0 0
  let v := g.inputs.getD 1 0
  acc ++ [acc.getD u ∅ ∪ acc.getD v ∅]

def wireSupps (m : Nat) (gs : List Gate) : List (Finset (Fin m)) :=
  gs.foldl (stepSupps m) (List.ofFn (fun l : Fin m => {l}))

lemma foldl_stepLvl_length (acc : List Nat) (gs : List Gate) :
    (gs.foldl stepLvl acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons]; rw [ih]; simp [stepLvl]; omega

lemma foldl_stepLvl_prefix (acc : List Nat) (gs : List Gate) (w : Nat) (hw : w < acc.length) :
    (gs.foldl stepLvl acc).getD w 0 = acc.getD w 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hw' : w < (stepLvl acc g).length := by simp [stepLvl]; omega
    rw [ih (stepLvl acc g) hw']
    simp [stepLvl, List.getD, hw, List.getElem?_append_left]

lemma wireLvl_length (m : Nat) (gs : List Gate) :
    (wireLvl m gs).length = m + gs.length := by
  simp [wireLvl, foldl_stepLvl_length]

lemma wireLvl_append_prefix (m : Nat) (gs1 gs2 : List Gate) (w : Nat) (hw : w < m + gs1.length) :
    (wireLvl m (gs1 ++ gs2)).getD w 0 = (wireLvl m gs1).getD w 0 := by
  unfold wireLvl; rw [List.foldl_append]
  exact foldl_stepLvl_prefix (wireLvl m gs1) gs2 w (by rw [wireLvl_length]; exact hw)

lemma wireLvl_lt (m : Nat) (gs : List Gate) (w : Nat) (hw : w < m) :
    (wireLvl m gs).getD w 0 = 0 := by
  unfold wireLvl
  rw [foldl_stepLvl_prefix (List.replicate m 0) gs w (by simp; exact hw)]
  simp [List.getD, hw]

lemma wireLvl_append_one (m : Nat) (gs : List Gate) (u v : Nat) :
    (wireLvl m (gs ++ [⟨GateOp.or, [u, v]⟩])).getD (m + gs.length) 0 =
      max ((wireLvl m gs).getD u 0) ((wireLvl m gs).getD v 0) + 1 := by
  unfold wireLvl
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepLvl (List.replicate m 0)).length = m + gs.length :=
    by rw [foldl_stepLvl_length, List.length_replicate]
  simp [stepLvl, List.getD, hlen]

lemma foldl_stepSupps_length (m : Nat) (acc : List (Finset (Fin m))) (gs : List Gate) :
    (gs.foldl (stepSupps m) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons]; rw [ih]; simp [stepSupps]; omega

lemma foldl_stepSupps_prefix (m : Nat) (acc : List (Finset (Fin m))) (gs : List Gate) (w : Nat)
    (hw : w < acc.length) :
    (gs.foldl (stepSupps m) acc).getD w ∅ = acc.getD w ∅ := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hw' : w < (stepSupps m acc g).length := by simp [stepSupps]; omega
    rw [ih (stepSupps m acc g) hw']
    simp [stepSupps, List.getD, hw, List.getElem?_append_left]

lemma wireSupps_length (m : Nat) (gs : List Gate) :
    (wireSupps m gs).length = m + gs.length := by
  simp [wireSupps, foldl_stepSupps_length]

lemma wireSupps_append_prefix (m : Nat) (gs1 gs2 : List Gate) (w : Nat) (hw : w < m + gs1.length) :
    (wireSupps m (gs1 ++ gs2)).getD w ∅ = (wireSupps m gs1).getD w ∅ := by
  unfold wireSupps; rw [List.foldl_append]
  exact foldl_stepSupps_prefix m (wireSupps m gs1) gs2 w (by rw [wireSupps_length]; exact hw)

lemma wireSupps_lt (m : Nat) (gs : List Gate) (w : Nat) (hw : w < m) :
    (wireSupps m gs).getD w ∅ = {⟨w, hw⟩} := by
  unfold wireSupps
  rw [foldl_stepSupps_prefix m (List.ofFn (fun l : Fin m => {l})) gs w (by simp; exact hw)]
  simp [List.getD, hw]

lemma wireSupps_append_one (m : Nat) (gs : List Gate) (u v : Nat) :
    (wireSupps m (gs ++ [⟨GateOp.or, [u, v]⟩])).getD (m + gs.length) ∅ =
      (wireSupps m gs).getD u ∅ ∪ (wireSupps m gs).getD v ∅ := by
  unfold wireSupps
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (stepSupps m) (List.ofFn (fun l : Fin m => {l}))).length = m + gs.length :=
    by rw [foldl_stepSupps_length, List.length_ofFn]
  simp [stepSupps, List.getD, hlen]

lemma wireSupps_eq_supp {m : Nat} {gs : List Gate} (hbin : IsBinOr m gs) :
    ∀ w < m + gs.length, supp ⟨gs, 0⟩ m w = (wireSupps m gs).getD w ∅ := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hw0 : w < m
    · rw [supp_input ⟨gs, 0⟩ m w hw0, wireSupps_lt m gs w hw0]
    · set j := w - m
      have hj : j < gs.length := by omega
      have hw_eq : w = m + j := by omega
      have hg := hbin.2 gs[j] (List.getElem_mem hj)
      have hpair := binOr_inputs_pair gs[j] hg.2
      set u := (gs[j]).inputs.getD 0 0
      set v := (gs[j]).inputs.getD 1 0
      have hu_lt : u < m + j := by
        apply hbin.1 j hj; rw [gateAt_eq_getElem gs j hj, hpair]; simp [u]
      have hv_lt : v < m + j := by
        apply hbin.1 j hj; rw [gateAt_eq_getElem gs j hj, hpair]; simp [v]
      have hgs_j : gs[j] = ⟨GateOp.or, [u, v]⟩ := by
        cases hgj : gs[j] with
        | mk op ins =>
          simp only [hgj] at hg hpair
          have : ins = [u, v] := by simpa [u, v, hgj] using hpair
          rw [hg.1, this]
      have hsplit : gs = gs.take j ++ [⟨GateOp.or, [u, v]⟩] ++ gs.drop (j + 1) := by
        have h1 := (List.take_append_drop j gs).symm
        have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
        rw [h2, hgs_j] at h1
        simpa [List.append_assoc] using h1
      have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
      have hws : (wireSupps m gs).getD (m + j) ∅ =
          (wireSupps m gs).getD u ∅ ∪ (wireSupps m gs).getD v ∅ := by
        have h1 : (wireSupps m gs).getD (m + j) ∅ =
            (wireSupps m (gs.take j ++ [⟨GateOp.or, [u, v]⟩])).getD (m + j) ∅ := by
          conv_lhs => rw [hsplit]
          exact wireSupps_append_prefix m (gs.take j ++ [⟨GateOp.or, [u, v]⟩]) (gs.drop (j + 1)) (m + j) (by simp [htake_len])
        have hws1 : (wireSupps m (gs.take j ++ [⟨GateOp.or, [u, v]⟩])).getD (m + j) ∅ =
            (wireSupps m (gs.take j)).getD u ∅ ∪ (wireSupps m (gs.take j)).getD v ∅ := by
          have := wireSupps_append_one m (gs.take j) u v
          rwa [htake_len] at this
        rw [h1, hws1]
        have hpre : ∀ x < m + (gs.take j).length, (wireSupps m (gs.take j)).getD x ∅ = (wireSupps m gs).getD x ∅ := by
          intro x hx
          conv_rhs => rw [← List.take_append_drop j gs]
          exact (wireSupps_append_prefix m (gs.take j) (gs.drop j) x hx).symm
        rw [hpre u (by omega), hpre v (by omega)]
      rw [hw_eq, supp_gate hbin j hj, hws, ih u (by omega) (by omega), ih v (by omega) (by omega)]

lemma wireLvl_strict {m : Nat} {gs : List Gate} (hbin : IsBinOr m gs)
    (j : Nat) (hj : j < gs.length) :
    ∀ w ∈ (gateAt ⟨gs, 0⟩ j).inputs, (wireLvl m gs).getD w 0 < (wireLvl m gs).getD (m + j) 0 := by
  have hg := hbin.2 gs[j] (List.getElem_mem hj)
  have hpair := binOr_inputs_pair gs[j] hg.2
  set u := (gs[j]).inputs.getD 0 0
  set v := (gs[j]).inputs.getD 1 0
  have hu_lt : u < m + j := by
    apply hbin.1 j hj; rw [gateAt_eq_getElem gs j hj, hpair]; simp [u]
  have hv_lt : v < m + j := by
    apply hbin.1 j hj; rw [gateAt_eq_getElem gs j hj, hpair]; simp [v]
  have hgs_j : gs[j] = ⟨GateOp.or, [u, v]⟩ := by
    cases hgj : gs[j] with
    | mk op ins =>
      simp only [hgj] at hg hpair
      have : ins = [u, v] := by simpa [u, v, hgj] using hpair
      rw [hg.1, this]
  have hsplit : gs = gs.take j ++ [⟨GateOp.or, [u, v]⟩] ++ gs.drop (j + 1) := by
    have h1 := (List.take_append_drop j gs).symm
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2, hgs_j] at h1
    simpa [List.append_assoc] using h1
  have htake_len : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hwl : (wireLvl m gs).getD (m + j) 0 =
      max ((wireLvl m gs).getD u 0) ((wireLvl m gs).getD v 0) + 1 := by
    have h2 : (wireLvl m gs).getD (m + j) 0 =
        (wireLvl m (gs.take j ++ [⟨GateOp.or, [u, v]⟩])).getD (m + j) 0 := by
      conv_lhs => rw [hsplit]
      exact wireLvl_append_prefix m (gs.take j ++ [⟨GateOp.or, [u, v]⟩]) (gs.drop (j + 1)) (m + j) (by simp [htake_len])
    have hwl1 : (wireLvl m (gs.take j ++ [⟨GateOp.or, [u, v]⟩])).getD (m + j) 0 =
        max ((wireLvl m (gs.take j)).getD u 0) ((wireLvl m (gs.take j)).getD v 0) + 1 := by
      have := wireLvl_append_one m (gs.take j) u v
      rwa [htake_len] at this
    rw [h2, hwl1]
    have hpre : ∀ x < m + (gs.take j).length, (wireLvl m (gs.take j)).getD x 0 = (wireLvl m gs).getD x 0 := by
      intro x hx
      conv_rhs => rw [← List.take_append_drop j gs]
      exact (wireLvl_append_prefix m (gs.take j) (gs.drop j) x hx).symm
    rw [hpre u (by omega), hpre v (by omega)]
  intro w hw
  rw [gateAt_eq_getElem gs j hj, hpair] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [hwl]
  rcases hw with rfl | rfl <;> omega

def GoodGates (m h : Nat) (gs : List Gate) : Prop :=
  IsBinOr m gs ∧ ∀ w < m + gs.length, (wireLvl m gs).getD w 0 ≤ h

lemma goodGates_nil (m h : Nat) : GoodGates m h [] := by
  refine ⟨⟨fun j hj => by simp at hj, fun g hg => by simp at hg⟩, ?_⟩
  intro w hw
  rw [wireLvl_lt m [] w (by simpa using hw)]
  exact Nat.zero_le _

lemma goodGates_pushOR {m h : Nat} {gs : List Gate} (hG : GoodGates m h gs)
    {u v : Nat} (hu : u < m + gs.length) (hv : v < m + gs.length)
    (hlu : (wireLvl m gs).getD u 0 < h) (hlv : (wireLvl m gs).getD v 0 < h) :
    GoodGates m h (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hga : gateAt ⟨gs ++ [⟨GateOp.or, [u, v]⟩], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp [gateAt, List.getD, hlt, List.getElem?_append_left]
      rw [hga] at hi
      exact hG.1.1 j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hga : gateAt ⟨gs ++ [⟨GateOp.or, [u, v]⟩], 0⟩ gs.length = ⟨GateOp.or, [u, v]⟩ := by
        simp [gateAt, List.getD]
      rw [hga] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hG.1.2 g hg
    · simp
  · intro w hw
    simp only [List.length_append, List.length_singleton] at hw
    by_cases hlt : w < m + gs.length
    · rw [wireLvl_append_prefix m gs _ w hlt]
      exact hG.2 w hlt
    · have hweq : w = m + gs.length := by omega
      rw [hweq, wireLvl_append_one]
      omega

def pushOR (m : Nat) (gs : List Gate) (u v : Nat) : List Gate × Nat :=
  (gs ++ [⟨GateOp.or, [u, v]⟩], m + gs.length)

def balTree (m : Nat) : Nat → List Gate → List Nat → List Gate × Nat
  | 0, gs, xs => (gs, xs.getD 0 0)
  | k + 1, gs, xs =>
    if xs.length ≤ 1 then (gs, xs.getD 0 0)
    else
      let mid := xs.length / 2
      let (gs1, wL) := balTree m k gs (xs.take mid)
      let (gs2, wR) := balTree m k gs1 (xs.drop mid)
      pushOR m gs2 wL wR

lemma balTree_spec {m h : Nat} (k : Nat) :
    ∀ (gs : List Gate) (xs : List Nat),
      GoodGates m h gs →
      (∀ x ∈ xs, x < m) →
      1 ≤ xs.length →
      xs.length ≤ 2 ^ k →
      k ≤ h →
      let res := balTree m k gs xs
      (∃ ext, res.1 = gs ++ ext) ∧
      GoodGates m h res.1 ∧
      res.2 < m + res.1.length ∧
      (wireLvl m res.1).getD res.2 0 ≤ k ∧
      (wireSupps m res.1).getD res.2 ∅ =
        (Finset.range xs.length).biUnion (fun t => (wireSupps m gs).getD (xs.getD t 0) ∅) := by
  induction k with
  | zero =>
    intro gs xs hG hxs h1 h2 _
    have hlen : xs.length = 1 := by simp at h2; omega
    have h0 : xs.getD 0 0 < m := hxs _ (by simp [List.getD, show 0 < xs.length by omega])
    refine ⟨⟨[], by simp [balTree]⟩, hG, by simp only [balTree]; omega, ?_, ?_⟩
    · simp only [balTree]; rw [wireLvl_lt m gs _ h0]
    · simp only [balTree, hlen, Finset.range_one, Finset.singleton_biUnion]
  | succ k ih =>
    intro gs xs hG hxs h1 h2 hkh
    by_cases hle1 : xs.length ≤ 1
    · have hlen : xs.length = 1 := by omega
      have h0 : xs.getD 0 0 < m := hxs _ (by simp [List.getD, show 0 < xs.length by omega])
      have hres : balTree m (k + 1) gs xs = (gs, xs.getD 0 0) := by simp [balTree, hle1]
      dsimp only; rw [hres]; dsimp only
      refine ⟨⟨[], by simp⟩, hG, by omega, ?_, ?_⟩
      · rw [wireLvl_lt m gs _ h0]; exact Nat.zero_le _
      · rw [hlen, Finset.range_one, Finset.singleton_biUnion]
    · set mid := xs.length / 2
      set L := xs.take mid
      set R := xs.drop mid
      have hLlen : L.length = mid := List.length_take_of_le (by omega)
      have hRlen : R.length = xs.length - mid := List.length_drop
      have hL1 : 1 ≤ L.length := by omega
      have hR1 : 1 ≤ R.length := by omega
      have hL2 : L.length ≤ 2 ^ k := by rw [Nat.pow_succ] at h2; omega
      have hR2 : R.length ≤ 2 ^ k := by rw [Nat.pow_succ] at h2; omega
      obtain ⟨⟨ext1, hext1⟩, hG1, hwL, hlL, hsL⟩ :=
        ih gs L hG (fun x hx => hxs x (List.mem_of_mem_take hx)) hL1 hL2 (by omega)
      set gs1 := (balTree m k gs L).1
      set wL := (balTree m k gs L).2
      obtain ⟨⟨ext2, hext2⟩, hG2, hwR, hlR, hsR⟩ :=
        ih gs1 R hG1 (fun x hx => hxs x (List.mem_of_mem_drop hx)) hR1 hR2 (by omega)
      set gs2 := (balTree m k gs1 R).1
      set wR := (balTree m k gs1 R).2
      have hwL2 : wL < m + gs2.length := by rw [hext2, List.length_append]; omega
      have hlL2 : (wireLvl m gs2).getD wL 0 ≤ k := by
        rw [hext2, wireLvl_append_prefix m gs1 ext2 wL hwL]; exact hlL
      have hG3 := goodGates_pushOR hG2 hwL2 hwR (by omega) (by omega)
      have hres : balTree m (k + 1) gs xs = (gs2 ++ [⟨GateOp.or, [wL, wR]⟩], m + gs2.length) := by
        simp only [balTree, hle1, ↓reduceIte, pushOR]; rfl
      dsimp only; rw [hres]; dsimp only
      refine ⟨⟨ext1 ++ ext2 ++ [⟨GateOp.or, [wL, wR]⟩], by
        rw [hext2, hext1]; simp [List.append_assoc]⟩, hG3, by simp, ?_, ?_⟩
      · rw [wireLvl_append_one]; omega
      · rw [wireSupps_append_one, hsR, hext2, wireSupps_append_prefix m gs1 ext2 wL hwL, hsL]
        ext l
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro (⟨t, ht, hlt⟩ | ⟨t, ht, hlt⟩)
          · refine ⟨t, by omega, ?_⟩
            have htk : L.getD t 0 = xs.getD t 0 := by simp [L, List.getD, show t < mid by omega]
            rwa [htk] at hlt
          · refine ⟨mid + t, by omega, ?_⟩
            have hdr : R.getD t 0 = xs.getD (mid + t) 0 := by simp [R, List.getD, List.getElem?_drop]
            have hmemR : R.getD t 0 < m := by rw [hdr]; exact hxs _ (by simp [List.getD, show mid + t < xs.length by omega])
            rw [hext1, wireSupps_append_prefix m gs ext1 _ (by omega), hdr] at hlt
            exact hlt
        · rintro ⟨t, ht, hlt⟩
          by_cases htm : t < mid
          · left
            refine ⟨t, by omega, ?_⟩
            have htk : L.getD t 0 = xs.getD t 0 := by simp [L, List.getD, htm]
            rwa [htk]
          · right
            refine ⟨t - mid, by omega, ?_⟩
            have hdr : R.getD (t - mid) 0 = xs.getD t 0 := by
              simp [R, List.getD, List.getElem?_drop, show mid + (t - mid) = t by omega]
            have hmem : xs.getD t 0 < m := hxs _ (by simp [List.getD, ht])
            rw [hext1, wireSupps_append_prefix m gs ext1 _ (by rw [hdr]; omega), hdr]
            exact hlt

lemma exists_shallow_of_card_le {n h : Nat} (B : Fin n → Finset (Fin n))
    (hnonempty : ∀ i, (B i).Nonempty) (hcard : ∀ i, (B i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (oneHot (2 * n) l)).getD w false =
          decide (∃ j ∈ B i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) := by
  have hbuild : ∀ k (hk : k ≤ n),
      ∃ gs : List Gate, GoodGates (2 * n) h gs ∧
        ∀ i : Fin n, i.val < k → ∃ w < 2 * n + gs.length,
          (wireSupps (2 * n) gs).getD w ∅ =
            Finset.univ.filter (fun l : Fin (2 * n) =>
              ∃ j ∈ B i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], goodGates_nil (2 * n) h, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨gs0, hG0, hprev⟩ := ih (by omega)
      set i0 : Fin n := ⟨k, by omega⟩
      set xs : List Nat := (B i0).toList.map (fun j => 2 * j.val + (if j = i0 then 1 else 0))
      have hxs_len : xs.length = (B i0).card := by simp [xs]
      have hxs_lt : ∀ x ∈ xs, x < 2 * n := by
        intro x hx
        simp only [xs, List.mem_map, Finset.mem_toList] at hx
        rcases hx with ⟨j, _, rfl⟩
        split_ifs <;> omega
      have hxs1 : 1 ≤ xs.length := by rw [hxs_len]; exact Finset.card_pos.mpr (hnonempty i0)
      have hxs2 : xs.length ≤ 2 ^ h := by rw [hxs_len]; exact hcard i0
      obtain ⟨⟨ext, hext⟩, hG1, hw1, _, hs1⟩ := balTree_spec h gs0 xs hG0 hxs_lt hxs1 hxs2 (le_refl h)
      refine ⟨(balTree (2 * n) h gs0 xs).1, hG1, ?_⟩
      intro i hi
      by_cases hik : i.val < k
      · obtain ⟨w, hw, hws⟩ := hprev i hik
        refine ⟨w, by rw [hext, List.length_append]; omega, ?_⟩
        rw [hext, wireSupps_append_prefix (2 * n) gs0 ext w hw, hws]
      · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
        subst hieq
        refine ⟨(balTree (2 * n) h gs0 xs).2, hw1, ?_⟩
        rw [hs1]
        ext l
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, hlt⟩
          have hmem_x : xs.getD t 0 ∈ xs := by simp [List.getD, ht]
          have hlt2n : xs.getD t 0 < 2 * n := hxs_lt _ hmem_x
          rw [wireSupps_lt (2 * n) gs0 _ hlt2n, Finset.mem_singleton] at hlt
          simp only [xs, List.mem_map, Finset.mem_toList] at hmem_x
          rcases hmem_x with ⟨j, hjB, hjx⟩
          exact ⟨j, hjB, by rw [hlt]; exact hjx.symm⟩
        · rintro ⟨j, hjB, hlj⟩
          have hmem : 2 * j.val + (if j = i0 then 1 else 0) ∈ xs := by
            simp only [xs, List.mem_map, Finset.mem_toList]
            exact ⟨j, hjB, rfl⟩
          obtain ⟨t, ht, htx⟩ := List.getElem_of_mem hmem
          refine ⟨t, ht, ?_⟩
          have hget : xs.getD t 0 = 2 * j.val + (if j = i0 then 1 else 0) := by
            simp [List.getD, ht, htx]
          rw [hget, wireSupps_lt (2 * n) gs0 _ (by split_ifs <;> omega), Finset.mem_singleton]
          exact Fin.ext (by dsimp only; omega)
  obtain ⟨gs, hG, houts⟩ := hbuild n (le_refl n)
  refine ⟨⟨gs, 0⟩, hG.1.1, hG.1.2, ?_, ?_⟩
  · intro _ i
    obtain ⟨w, hw, hws⟩ := houts i i.isLt
    refine ⟨w, hw, ?_⟩
    intro l
    have h1 := wireSupps_eq_supp hG.1 w hw
    have hiff : ((Circuit.mk gs 0).wires (oneHot (2 * n) l)).getD w false = true ↔
        ∃ j ∈ B i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
      rw [← mem_supp_iff, h1, hws, Finset.mem_filter]
      simp
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hiff)
  · refine ⟨fun w => (wireLvl (2 * n) gs).getD w 0, fun w hw => wireLvl_lt (2 * n) gs w hw, ?_⟩
    intro j hj
    exact ⟨hG.2 (2 * n + j) (by simp [Circuit.size] at hj ⊢; omega), wireLvl_strict hG.1 j hj⟩

lemma regular_tournament {n d : Nat} (hn : n = 2 * d + 1)
    {A : Fin n → Finset (Fin n)}
    (hdiag : ∀ i, i ∈ A i) (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z)) :
    (∀ i : Fin n, ((A i).erase i).card = d) ∧
    (∀ i z : Fin n, i ≠ z → (z ∈ A i ↔ i ∉ A z)) ∧
    (∀ z : Fin n, (Finset.univ.filter (fun i : Fin n => z ∈ (A i).erase i)).card = d) := by
  have hcov : ∀ i z : Fin n, i ≠ z → z ∈ (A i).erase i ∨ i ∈ (A z).erase z := by
    intro i z hiz
    obtain ⟨j, hji, hjz, hiff⟩ := hfits i z hiz
    by_cases h1 : j = i
    · right; subst h1; exact Finset.mem_erase.mpr ⟨hiz, hjz⟩
    · have h2 : j = z := by by_contra hne; exact h1 (hiff.mpr hne)
      left; subst h2; exact Finset.mem_erase.mpr ⟨hiz.symm, hji⟩
  have herase_le : ∀ i : Fin n, ((A i).erase i).card ≤ d := by
    intro i
    have h1 := Finset.card_erase_add_one (hdiag i)
    have h2 := hcard i
    omega
  set pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  set E1 := pairs.filter (fun p => p.2 ∈ (A p.1).erase p.1)
  set E2 := pairs.filter (fun p => p.1 ∈ (A p.2).erase p.2)
  have hpairs_card : pairs.card = 2 * (n * d) := by
    have hbi : pairs = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩; simp [pairs, eq_comm]
    rw [hbi, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have h1 : ∀ i : Fin n, (Finset.univ.erase i : Finset (Fin n)).card = 2 * d := by
        intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hi hj
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).1.symm
  have hE1_card : E1.card = ∑ i : Fin n, ((A i).erase i).card := by
    have hbi : E1 = Finset.univ.biUnion (fun i : Fin n => ((A i).erase i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩
      simp only [E1, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hiz, hzi, hza⟩; exact ⟨i, z, ⟨hzi, hza⟩, rfl, rfl⟩
      · rintro ⟨_, z', ⟨hzi, hza⟩, rfl, rfl⟩; exact ⟨hzi.symm, hzi, hza⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hi hj
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).1.symm
  have hE2_card : E2.card = ∑ i : Fin n, ((A i).erase i).card := by
    have hbi : E2 = Finset.univ.biUnion (fun z : Fin n => ((A z).erase z).image (fun i => (i, z))) := by
      ext ⟨i, z⟩
      simp only [E2, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hiz, h1, h2⟩; exact ⟨z, i, ⟨h1, h2⟩, rfl, rfl⟩
      · rintro ⟨_, i', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h1, h2⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hi hj
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).2.symm
  have hsub : pairs ⊆ E1 ∪ E2 := by
    intro p hp
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rcases hcov p.1 p.2 hne with h1 | h2
    · left; exact ⟨hp, h1⟩
    · right; exact ⟨hp, h2⟩
  have hsum_le : ∑ i : Fin n, ((A i).erase i).card ≤ n * d := by
    calc ∑ i : Fin n, ((A i).erase i).card ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => herase_le i
      _ = n * d := by simp
  have hcard_u := Finset.card_union_add_card_inter E1 E2
  have hcard_p := Finset.card_le_card hsub
  have hsum_eq : ∑ i : Fin n, ((A i).erase i).card = n * d := by omega
  have hinter0 : (E1 ∩ E2).card = 0 := by omega
  have herase_eq : ∀ i : Fin n, ((A i).erase i).card = d := by
    intro i
    by_contra hne
    have hlt : ((A i).erase i).card < d := by have := herase_le i; omega
    have hlt_sum : ∑ j : Fin n, ((A j).erase j).card < ∑ _j : Fin n, d :=
      Finset.sum_lt_sum (fun j _ => herase_le j) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    omega
  have htourn : ∀ i z : Fin n, i ≠ z → (z ∈ A i ↔ i ∉ A z) := by
    intro i z hiz
    constructor
    · intro hzi hiz'
      have hp : (i, z) ∈ pairs := by simp [pairs, hiz]
      have hmem : (i, z) ∈ E1 ∩ E2 := by
        rw [Finset.mem_inter]
        exact ⟨Finset.mem_filter.mpr ⟨hp, Finset.mem_erase.mpr ⟨hiz.symm, hzi⟩⟩,
               Finset.mem_filter.mpr ⟨hp, Finset.mem_erase.mpr ⟨hiz, hiz'⟩⟩⟩
      have := Finset.card_pos.mpr ⟨(i, z), hmem⟩
      omega
    · intro hniz
      rcases hcov i z hiz with h1 | h2
      · exact (Finset.mem_erase.mp h1).2
      · exact absurd (Finset.mem_erase.mp h2).2 hniz
  refine ⟨herase_eq, htourn, ?_⟩
  intro z
  have hdisj : Disjoint ((A z).erase z) (Finset.univ.filter (fun i : Fin n => z ∈ (A i).erase i)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := Finset.mem_erase.mp hi1
    have h2 := Finset.mem_erase.mp (Finset.mem_filter.mp hi2).2
    exact (htourn z i h1.1.symm).mp h1.2 h2.2
  have hunion : (A z).erase z ∪ Finset.univ.filter (fun i : Fin n => z ∈ (A i).erase i) = Finset.univ.erase z := by
    ext i
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (⟨hiz, _⟩ | ⟨hzi, _⟩)
      · exact hiz
      · exact hzi.symm
    · intro hiz
      by_cases h : i ∈ A z
      · left; exact ⟨hiz, h⟩
      · right; exact ⟨hiz.symm, (htourn i z hiz).mpr h⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin, herase_eq z] at hc
  omega

lemma exists_simple_cycle_of_no_source {n : Nat} (E : Fin n → Fin n → Prop)
    (hirr : ∀ x, ¬ E x x)
    (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hno : ∀ v ∈ S, ∃ u ∈ S, E u v) :
    ∃ (k : Nat) (cyc : Fin k → Fin n), 2 ≤ k ∧ Function.Injective cyc ∧
      ∀ r : Fin k, E (cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by have := r.isLt; omega)⟩) (cyc r) := by
  obtain ⟨v0, hv0⟩ := hSne
  have hstep : ∀ v : Fin n, ∃ u : Fin n, v ∈ S → u ∈ S ∧ E u v := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨u, hu, huv⟩ := hno v hv; exact ⟨u, fun _ => ⟨hu, huv⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose nxt hnxt using hstep
  let seq : Nat → Fin n := fun t => nxt^[t] v0
  have hseq_mem : ∀ t, seq t ∈ S := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact (hnxt _ ih).1
  have hseq_edge : ∀ t, E (seq (t + 1)) (seq t) := by
    intro t
    simp only [seq, Function.iterate_succ_apply']
    exact (hnxt _ (hseq_mem t)).2
  have hex_rep : ∃ d : Nat, 1 ≤ d ∧ ∃ a : Nat, seq a = seq (a + d) := by
    have hnot_inj : ¬ Function.Injective (fun t : Fin (n + 1) => seq t.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnot_inj
    push_neg at hnot_inj
    obtain ⟨t1, t2, heq, hne⟩ := hnot_inj
    have hval_ne : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
    by_cases hlt : t1.val < t2.val
    · exact ⟨t2.val - t1.val, by omega, t1.val, by rw [show t1.val + (t2.val - t1.val) = t2.val by omega]; exact heq⟩
    · exact ⟨t1.val - t2.val, by omega, t2.val, by rw [show t2.val + (t1.val - t2.val) = t1.val by omega]; exact heq.symm⟩
  let k := Nat.find hex_rep
  have hk_spec : 1 ≤ k ∧ ∃ a : Nat, seq a = seq (a + k) := Nat.find_spec hex_rep
  obtain ⟨hk1, a, ha⟩ := hk_spec
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq : k = 1 := by omega
    rw [hk_eq] at ha
    have he := hseq_edge a
    rw [← ha] at he
    exact hirr (seq a) he
  let cyc : Fin k → Fin n := fun r => seq (a + r.val)
  have hinj : Function.Injective cyc := by
    intro r1 r2 heq
    by_contra hne
    have hval_ne : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
    by_cases hlt : r1.val < r2.val
    · have hmin := Nat.find_min hex_rep (show r2.val - r1.val < k by omega)
      apply hmin
      refine ⟨by omega, a + r1.val, ?_⟩
      rw [show a + r1.val + (r2.val - r1.val) = a + r2.val by omega]
      exact heq
    · have hmin := Nat.find_min hex_rep (show r1.val - r2.val < k by omega)
      apply hmin
      refine ⟨by omega, a + r2.val, ?_⟩
      rw [show a + r2.val + (r1.val - r2.val) = a + r1.val by omega]
      exact heq.symm
  refine ⟨k, cyc, hk2, hinj, ?_⟩
  intro r
  by_cases hlast : r.val + 1 < k
  · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [cyc, hmod, show a + (r.val + 1) = (a + r.val) + 1 by omega]
    exact hseq_edge (a + r.val)
  · have hreq : r.val + 1 = k := by omega
    have hmod : (r.val + 1) % k = 0 := by rw [hreq, Nat.mod_self]
    simp only [cyc, hmod, Nat.add_zero]
    rw [ha, show a + k = (a + r.val) + 1 by omega]
    exact hseq_edge (a + r.val)

lemma exists_topo_rank {n : Nat} (E : Fin n → Fin n → Prop)
    (hacyc : ∀ (S : Finset (Fin n)), S.Nonempty → ∃ v ∈ S, ∀ u ∈ S, ¬ E u v) :
    ∃ rank : Fin n ≃ Fin n, ∀ u v : Fin n, E u v → (rank u).val < (rank v).val := by
  have hgen : ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      ∃ f : Fin n → Nat,
        (∀ x ∈ S, f x < m) ∧
        (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) ∧
        (∀ u ∈ S, ∀ v ∈ S, E u v → f u < f v) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have hemp : S = ∅ := Finset.card_eq_zero.mp hS
      subst hemp
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ m ih =>
      intro S hS
      obtain ⟨v0, hv0, hv0_src⟩ := hacyc S (Finset.card_pos.mp (by omega))
      have hcard' : (S.erase v0).card = m := by rw [Finset.card_erase_of_mem hv0, hS]; omega
      obtain ⟨f0, hf0_lt, hf0_inj, hf0_ord⟩ := ih (S.erase v0) hcard'
      let f : Fin n → Nat := fun x => if x = v0 then 0 else f0 x + 1
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hx0 : x = v0
        · simp [f, hx0]
        · simp only [f, hx0, ↓reduceIte]
          have := hf0_lt x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
          omega
      · intro x hx y hy hxy
        by_cases hx0 : x = v0 <;> by_cases hy0 : y = v0
        · rw [hx0, hy0]
        · simp only [f, hx0, hy0, ↓reduceIte] at hxy; omega
        · simp only [f, hx0, hy0, ↓reduceIte] at hxy; omega
        · simp only [f, hx0, hy0, ↓reduceIte] at hxy
          exact hf0_inj x (Finset.mem_erase.mpr ⟨hx0, hx⟩) y (Finset.mem_erase.mpr ⟨hy0, hy⟩) (by omega)
      · intro u hu v hv huv
        by_cases hu0 : u = v0
        · subst hu0
          by_cases hv0' : v = u
          · subst v; exact absurd huv (hv0_src u hu)
          · simp [f, hv0']
        · by_cases hv0' : v = v0
          · subst hv0'; exact absurd huv (hv0_src u hu)
          · simp only [f, hu0, hv0', ↓reduceIte]
            have := hf0_ord u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0', hv⟩) huv
            omega
  obtain ⟨f, hf_lt, hf_inj, hf_ord⟩ := hgen n Finset.univ (by simp)
  let fn : Fin n → Fin n := fun x => ⟨f x, hf_lt x (Finset.mem_univ x)⟩
  have hfn_inj : Function.Injective fn := fun x y h =>
    hf_inj x (Finset.mem_univ x) y (Finset.mem_univ y) (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective fn ((Finite.injective_iff_bijective).mp hfn_inj),
    fun u v huv => hf_ord u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

lemma no_free_cycle_of_unique {n d h : Nat} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {P A : Fin n → Finset (Fin n)}
    (hA_diag : ∀ i, i ∈ A i) (hA_P : ∀ i, P i ⊆ A i) (hA_card : ∀ i, (A i).card ≤ d + 1)
    (hA_fits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z))
    (huniq : ∀ B : Fin n → Finset (Fin n),
      (∀ i, i ∈ B i ∧ P i ⊆ B i ∧ (B i).card ≤ d + 1) →
      (∀ i z : Fin n, i ≠ z → ∃ j ∈ B i, j ∈ B z ∧ (j = i ↔ j ≠ z)) →
      (∃ C : Circuit,
        ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        (∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (oneHot (2 * n) l)).getD w false =
            decide (∃ j ∈ B i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
        (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h ∧
            ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j))) →
      B = A) :
    ∃ rank : Fin n ≃ Fin n,
      ∀ u v : Fin n, v ∈ (A u).erase u → v ∉ P u → (rank u).val < (rank v).val := by
  obtain ⟨herase_eq, htourn, _⟩ := regular_tournament hn hA_diag hA_card hA_fits
  let E : Fin n → Fin n → Prop := fun u v => v ∈ (A u).erase u ∧ v ∉ P u
  have hirr : ∀ x, ¬ E x x := fun x h => (Finset.mem_erase.mp h.1).1 rfl
  suffices h : ∃ rank : Fin n ≃ Fin n, ∀ u v : Fin n, E u v → (rank u).val < (rank v).val by
    obtain ⟨rank, hr⟩ := h; exact ⟨rank, fun u v h1 h2 => hr u v ⟨h1, h2⟩⟩
  apply exists_topo_rank E
  intro S hSne
  by_contra hno
  push_neg at hno
  obtain ⟨k, cyc, hk2, hinj, hcyc_edge⟩ := exists_simple_cycle_of_no_source E hirr S hSne hno
  let pred : Fin k → Fin k := fun r => ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let succ : Fin k → Fin k := fun r => ⟨(r.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hpred_succ : ∀ r : Fin k, pred (succ r) = r := by
    intro r
    apply Fin.ext
    dsimp only [pred, succ]
    by_cases hr0 : r.val = 0
    · have h1 : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hr0, h1, show k - 1 + 1 = k by omega, Nat.mod_self]
    · have h1 : (r.val + k - 1) % k = r.val - 1 := by
        rw [show r.val + k - 1 = (r.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
  have hsucc_pred : ∀ r : Fin k, succ (pred r) = r := by
    intro r
    apply Fin.ext
    dsimp only [pred, succ]
    by_cases hlast : r.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast, show r.val + 1 + k - 1 = r.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    · have hreq : r.val + 1 = k := by omega
      rw [hreq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hpred_ne : ∀ r : Fin k, pred r ≠ r := by
    intro r heq
    have hv := congrArg Fin.val heq
    dsimp only [pred] at hv
    by_cases hlast : r.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have hreq : r.val + 1 = k := by omega
      rw [hreq, Nat.mod_self] at hv; omega
  have hsucc_ne : ∀ r : Fin k, succ r ≠ r := fun r h => hpred_ne (succ r) (by rw [hpred_succ, h])
  let B : Fin n → Finset (Fin n) := fun x =>
    if h : ∃ r : Fin k, cyc r = x then
      let r := Classical.choose h
      insert (cyc (pred r)) ((A x).erase (cyc (succ r)))
    else A x
  have hB_on : ∀ r : Fin k, B (cyc r) = insert (cyc (pred r)) ((A (cyc r)).erase (cyc (succ r))) := by
    intro r
    have hex : ∃ r' : Fin k, cyc r' = cyc r := ⟨r, rfl⟩
    simp only [B, dif_pos hex]
    have hch : Classical.choose hex = r := hinj (Classical.choose_spec hex)
    rw [hch]
  have hB_off : ∀ x : Fin n, (∀ r : Fin k, cyc r ≠ x) → B x = A x := by
    intro x hnot
    have hne : ¬ ∃ r : Fin k, cyc r = x := fun ⟨r, hr⟩ => hnot r hr
    simp only [B, dif_neg hne]
  have hcyc_out : ∀ r : Fin k, cyc (succ r) ∈ (A (cyc r)).erase (cyc r) ∧ cyc (succ r) ∉ P (cyc r) := by
    intro r
    have h := hcyc_edge (succ r)
    change E (cyc (pred (succ r))) (cyc (succ r)) at h
    rw [hpred_succ] at h
    exact h
  have hB_valid1 : ∀ i : Fin n, i ∈ B i ∧ P i ⊆ B i ∧ (B i).card ≤ d + 1 := by
    intro i
    by_cases hex : ∃ r : Fin k, cyc r = i
    · obtain ⟨r, rfl⟩ := hex
      rw [hB_on r]
      have hout := hcyc_out r
      have hne_sr : cyc (succ r) ≠ cyc r := fun h => hsucc_ne r (hinj h)
      have hne_pr : cyc (pred r) ≠ cyc r := fun h => hpred_ne r (hinj h)
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_sr.symm, hA_diag _⟩)
      · intro x hx
        have hne_xs : x ≠ cyc (succ r) := fun h => by rw [h] at hx; exact hout.2 hx
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_xs, hA_P _ hx⟩)
      · have hmem : cyc (succ r) ∈ A (cyc r) := (Finset.mem_erase.mp hout.1).2
        have hc1 := Finset.card_insert_le (cyc (pred r)) ((A (cyc r)).erase (cyc (succ r)))
        have hc2 := Finset.card_erase_add_one hmem
        have hc3 := hA_card (cyc r)
        omega
    · rw [hB_off i (fun r hr => hex ⟨r, hr⟩)]
      exact ⟨hA_diag i, hA_P i, hA_card i⟩
  have hB_fits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ B i, j ∈ B z ∧ (j = i ↔ j ≠ z) := by
    intro i z hiz
    have hclaim : z ∈ B i ∨ i ∈ B z := by
      by_cases hi : ∃ ri : Fin k, cyc ri = i
      · obtain ⟨ri, rfl⟩ := hi
        by_cases hz_succ : z = cyc (succ ri)
        · right
          subst hz_succ
          rw [hB_on (succ ri), hpred_succ]
          exact Finset.mem_insert_self _ _
        · by_cases hz_pred : z = cyc (pred ri)
          · left
            subst hz_pred
            rw [hB_on ri]
            exact Finset.mem_insert_self _ _
          · have h12 : z ∈ A (cyc ri) ∨ cyc ri ∈ A z := by
              by_cases h : z ∈ A (cyc ri)
              · exact Or.inl h
              · exact Or.inr ((htourn z (cyc ri) hiz.symm).mpr h)
            rcases h12 with h1 | h2
            · left
              rw [hB_on ri]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz_succ, h1⟩)
            · right
              by_cases hz : ∃ rz : Fin k, cyc rz = z
              · obtain ⟨rz, rfl⟩ := hz
                rw [hB_on rz]
                have hne_s : cyc ri ≠ cyc (succ rz) := by
                  intro h
                  have h1 : ri = succ rz := hinj h
                  have h2 : pred ri = rz := by rw [h1, hpred_succ]
                  exact hz_pred (by rw [h2])
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_s, h2⟩)
              · rw [hB_off z (fun r hr => hz ⟨r, hr⟩)]
                exact h2
      · by_cases hz : ∃ rz : Fin k, cyc rz = z
        · obtain ⟨rz, rfl⟩ := hz
          have h12 : cyc rz ∈ A i ∨ i ∈ A (cyc rz) := by
            by_cases h : cyc rz ∈ A i
            · exact Or.inl h
            · exact Or.inr ((htourn (cyc rz) i hiz.symm).mpr h)
          rcases h12 with h1 | h2
          · left; rw [hB_off i (fun r hr => hi ⟨r, hr⟩)]; exact h1
          · right
            rw [hB_on rz]
            have hne_s : i ≠ cyc (succ rz) := fun h => hi ⟨succ rz, h.symm⟩
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_s, h2⟩)
        · rw [hB_off i (fun r hr => hi ⟨r, hr⟩), hB_off z (fun r hr => hz ⟨r, hr⟩)]
          by_cases h : z ∈ A i
          · exact Or.inl h
          · exact Or.inr ((htourn z i hiz.symm).mpr h)
    rcases hclaim with h1 | h2
    · exact ⟨z, h1, (hB_valid1 z).1, by simp [hiz.symm]⟩
    · exact ⟨i, (hB_valid1 i).1, h2, by simp [hiz]⟩
  have hB_circ := exists_shallow_of_card_le B
    (fun i => ⟨i, (hB_valid1 i).1⟩) (fun i => le_trans (hB_valid1 i).2.2 hdh)
  have hBA : B = A := huniq B hB_valid1 hB_fits hB_circ
  let r0 : Fin k := ⟨0, by omega⟩
  have hmemA : cyc (succ r0) ∈ A (cyc r0) := (Finset.mem_erase.mp (hcyc_out r0).1).2
  have hmemB : cyc (succ r0) ∈ B (cyc r0) := by rw [hBA]; exact hmemA
  rw [hB_on r0, Finset.mem_insert] at hmemB
  rcases hmemB with heq | hmem_er
  · have hsp : succ r0 = pred r0 := hinj heq
    have h2 : cyc (pred r0) ∈ A (cyc r0) := by rw [← heq]; exact hmemA
    have h3 : cyc r0 ∈ A (cyc (pred r0)) := (Finset.mem_erase.mp (hcyc_edge r0).1).2
    have hne : cyc (pred r0) ≠ cyc r0 := fun h => hpred_ne r0 (hinj h)
    exact (htourn (cyc (pred r0)) (cyc r0) hne).mp h3 h2
  · exact (Finset.mem_erase.mp hmem_er).1 rfl

lemma sum_ge_tri_of_pos_finset (S : Finset Nat) (hpos : ∀ x ∈ S, 1 ≤ x) :
    2 * (∑ x ∈ S, x) ≥ S.card * (S.card + 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hemp : S = ∅
    · subst hemp; simp
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hsub : S.erase M ⊂ S := Finset.erase_ssubset hM_mem
      have ih' := ih (S.erase M) hsub (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
      have hM_ge : S.card ≤ M := by
        have hsub_Icc : S ⊆ Finset.Icc 1 M := fun x hx =>
          Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' S x hx⟩
        have hc := Finset.card_le_card hsub_Icc
        rw [Nat.card_Icc] at hc
        omega
      have hsum := Finset.add_sum_erase S (fun x => x) hM_mem
      have hcard := Finset.card_erase_add_one hM_mem
      have hmul : (S.erase M).card * ((S.erase M).card + 1) + 2 * S.card = S.card * (S.card + 1) := by
        zify [show 1 ≤ S.card by omega] at hcard ⊢
        nlinarith
      omega

lemma sum_Icc_one (d : Nat) : 2 * (∑ x ∈ Finset.Icc 1 d, x) = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    have : 2 * (d + 1 + ∑ x ∈ Finset.Icc 1 d, x) = 2 * (d + 1) + 2 * (∑ x ∈ Finset.Icc 1 d, x) := by ring
    rw [this, ih]
    ring

lemma choose_two_eq (d : Nat) : 2 * (d + 1).choose 2 = d * (d + 1) := by
  rw [Nat.choose_two_right]
  have hev : Even ((d + 1) * d) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * k, by ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  have hdvd : 2 ∣ (d + 1) * d := even_iff_two_dvd.mp hev
  have h1 : 2 * ((d + 1) * d / 2) = (d + 1) * d := Nat.mul_div_cancel' hdvd
  have h2 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  rw [h2, h1, Nat.mul_comm]

lemma distance_bounds {n d e : Nat} (hn : n = 2 * d + 1)
    {P A : Fin n → Finset (Fin n)} (rank : Fin n ≃ Fin n)
    (hdiag : ∀ i, i ∈ A i) (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z))
    (hfree : ∀ u v : Fin n, v ∈ (A u).erase u → v ∉ P u → (rank u).val < (rank v).val)
    (hcost : ∑ i : Fin n, ((P i).erase i).card ≤ (d + 1).choose 2 + e) :
    let δ := fun i j : Fin n => ((rank j).val + n - (rank i).val) % n
    let Miss := fun i : Fin n => (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧ δ i j ≤ d ∧ j ∉ A i)
    let W := fun i : Fin n => ∑ j ∈ Miss i, (d + 1 - δ i j)
    (∑ i : Fin n, (Miss i).card ^ 2 ≤ n * e) ∧ (∑ i : Fin n, W i ≤ n * e) := by
  intro δ Miss W
  obtain ⟨herase_eq, _, hindeg_eq⟩ := regular_tournament hn hdiag hcard hfits
  have hn_pos : 0 < n := by omega
  have hδ_pos : ∀ i j : Fin n, i ≠ j → 1 ≤ δ i j ∧ δ i j < n := by
    intro i j hij
    have hne : (rank i).val ≠ (rank j).val := fun h => hij (rank.injective (Fin.ext h))
    have hlt := Nat.mod_lt ((rank j).val + n - (rank i).val) hn_pos
    refine ⟨?_, hlt⟩
    dsimp only [δ]
    by_cases h1 : (rank i).val < (rank j).val
    · have h2 : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
      have h3 : (rank j).val - (rank i).val < n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3]; omega
    · have h2 : (rank j).val + n - (rank i).val < n := by omega
      rw [Nat.mod_eq_of_lt h2]; omega
  have hδ_int : ∀ i j : Fin n, i ≠ j →
      (δ i j : Int) = (rank j).val - (rank i).val + (if (rank j).val < (rank i).val then (n : Int) else 0) := by
    intro i j hij
    have hne : (rank i).val ≠ (rank j).val := fun h => hij (rank.injective (Fin.ext h))
    dsimp only [δ]
    by_cases h1 : (rank j).val < (rank i).val
    · rw [if_pos h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg h1]
      have h2 : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
      have h3 : (rank j).val - (rank i).val < n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
      omega
  have hδ_inj : ∀ i : Fin n, Function.Injective (δ i) := by
    intro i a b hab
    have ha := (rank a).isLt
    have hb := (rank b).isLt
    have hi := (rank i).isLt
    dsimp only [δ] at hab
    have hmod : ∀ x : Fin n, ((rank x).val + n - (rank i).val) % n =
        if (rank i).val ≤ (rank x).val then (rank x).val - (rank i).val else (rank x).val + n - (rank i).val := by
      intro x
      split_ifs with hle
      · rw [show (rank x).val + n - (rank i).val = ((rank x).val - (rank i).val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod a, hmod b] at hab
    have heq_r : (rank a).val = (rank b).val := by split_ifs at hab <;> omega
    exact rank.injective (Fin.ext heq_r)
  set backCount := ∑ i : Fin n, (((A i).erase i).filter (fun j => (rank j).val < (rank i).val)).card
  have hback_le : backCount ≤ (d + 1).choose 2 + e := by
    have hle : backCount ≤ ∑ i : Fin n, ((P i).erase i).card := by
      refine Finset.sum_le_sum fun i _ => Finset.card_le_card ?_
      intro j hj
      rw [Finset.mem_filter] at hj
      have hjne : j ≠ i := (Finset.mem_erase.mp hj.1).1
      have hjP : j ∈ P i := by
        by_contra hnotP
        have hlt := hfree i j hj.1 hnotP
        omega
      exact Finset.mem_erase.mpr ⟨hjne, hjP⟩
    exact le_trans hle hcost
  have hsum_δ_eq : ∑ i : Fin n, ∑ j ∈ (A i).erase i, δ i j = n * backCount := by
    have hZ : ((∑ i : Fin n, ∑ j ∈ (A i).erase i, δ i j : Nat) : Int) = ((n * backCount : Nat) : Int) := by
      push_cast
      have h1 : ∑ i : Fin n, ∑ j ∈ (A i).erase i, (δ i j : Int) =
          ∑ i : Fin n, ∑ j ∈ (A i).erase i,
            (((rank j).val : Int) - ((rank i).val : Int) + (if (rank j).val < (rank i).val then (n : Int) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        exact hδ_int i j (Finset.mem_erase.mp hj).1.symm
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsum_out : ∑ i : Fin n, ∑ _j ∈ (A i).erase i, ((rank i).val : Int) =
          (d : Int) * ∑ i : Fin n, ((rank i).val : Int) := by
        simp only [Finset.sum_const, herase_eq, nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_in : ∑ i : Fin n, ∑ j ∈ (A i).erase i, ((rank j).val : Int) =
          (d : Int) * ∑ j : Fin n, ((rank j).val : Int) := by
        have hswap : ∑ i : Fin n, ∑ j ∈ (A i).erase i, ((rank j).val : Int) =
            ∑ i : Fin n, ∑ j : Fin n, if j ∈ (A i).erase i then ((rank j).val : Int) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp
        rw [hswap, Finset.sum_comm]
        have h2 : ∀ j : Fin n, ∑ i : Fin n, (if j ∈ (A i).erase i then ((rank j).val : Int) else 0) =
            (d : Int) * ((rank j).val : Int) := by
          intro j
          rw [← Finset.sum_filter, Finset.sum_const, hindeg_eq j, nsmul_eq_mul]
        simp only [h2, ← Finset.mul_sum]
      have hsum_back : ∑ i : Fin n, ∑ j ∈ (A i).erase i, (if (rank j).val < (rank i).val then (n : Int) else 0) =
          (n : Int) * (backCount : Int) := by
        dsimp only [backCount]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_in, hsum_out, hsum_back]
      ring
    exact Int.ofNat.inj hZ
  have hrow_excess : ∀ i : Fin n,
      (Miss i).card ^ 2 + (d + 1).choose 2 ≤ ∑ j ∈ (A i).erase i, δ i j ∧
      W i + (d + 1).choose 2 ≤ ∑ j ∈ (A i).erase i, δ i j := by
    intro i
    set I_set : Finset (Fin n) := Finset.univ.filter (fun j => i ≠ j ∧ δ i j ≤ d)
    set Extra : Finset (Fin n) := ((A i).erase i).filter (fun j => d < δ i j)
    set Kept : Finset (Fin n) := ((A i).erase i).filter (fun j => δ i j ≤ d)
    have hI_img : I_set.image (δ i) = Finset.Icc 1 d := by
      ext t
      simp only [Finset.mem_image, I_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨hij, hle⟩, rfl⟩
        exact ⟨(hδ_pos i j hij).1, hle⟩
      · rintro ⟨h1, h2⟩
        let target : Fin n := ⟨((rank i).val + t) % n, Nat.mod_lt _ hn_pos⟩
        let j := rank.symm target
        have hrj : (rank j).val = ((rank i).val + t) % n := by simp [j, target]
        have hδj : δ i j = t := by
          dsimp only [δ]; rw [hrj]
          by_cases hsum : (rank i).val + t < n
          · rw [Nat.mod_eq_of_lt hsum, show (rank i).val + t + n - (rank i).val = t + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hm : ((rank i).val + t) % n = (rank i).val + t - n := by
              conv_lhs => rw [show (rank i).val + t = ((rank i).val + t - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show (rank i).val + t - n + n - (rank i).val = t by omega, Nat.mod_eq_of_lt (by omega)]
        have hij : i ≠ j := by
          intro heq
          have : δ i j = 0 := by rw [← heq]; dsimp only [δ]; simp
          omega
        exact ⟨j, ⟨hij, by omega⟩, hδj⟩
    have hI_sum : ∑ j ∈ I_set, δ i j = (d + 1).choose 2 := by
      have h1 := Finset.sum_image (f := fun x => x) (g := δ i) (s := I_set) (fun a _ b _ h => hδ_inj i h)
      rw [hI_img] at h1
      have h2 := sum_Icc_one d
      have h3 := choose_two_eq d
      omega
    have hI_card : I_set.card = d := by
      have h1 := Finset.card_image_of_injective I_set (hδ_inj i)
      rw [hI_img, Nat.card_Icc] at h1
      omega
    have hI_split : I_set = Kept ∪ Miss i ∧ Disjoint Kept (Miss i) := by
      refine ⟨?_, ?_⟩
      · ext j
        simp only [I_set, Kept, Miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_erase, true_and]
        by_cases hjA : j ∈ A i <;> by_cases hij : i = j <;> simp [hjA, hij, eq_comm]
      · rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
    have hA_split : (A i).erase i = Kept ∪ Extra ∧ Disjoint Kept Extra := by
      refine ⟨?_, ?_⟩
      · ext j
        simp only [Kept, Extra, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; by_cases hle : δ i j ≤ d
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rw [Finset.disjoint_left]
        intro j h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    have hcard_eq : Extra.card = (Miss i).card := by
      have h1 : I_set.card = Kept.card + (Miss i).card := by
        rw [hI_split.1, Finset.card_union_of_disjoint hI_split.2]
      have h2 : ((A i).erase i).card = Kept.card + Extra.card := by
        rw [hA_split.1, Finset.card_union_of_disjoint hA_split.2]
      rw [hI_card] at h1; rw [herase_eq i] at h2; omega
    have hsum_I_split : ∑ j ∈ I_set, δ i j = (∑ j ∈ Kept, δ i j) + (∑ j ∈ Miss i, δ i j) := by
      rw [hI_split.1, Finset.sum_union hI_split.2]
    have hsum_A_split : ∑ j ∈ (A i).erase i, δ i j = (∑ j ∈ Kept, δ i j) + (∑ j ∈ Extra, δ i j) := by
      rw [hA_split.1, Finset.sum_union hA_split.2]
    set W_extra := ∑ j ∈ Extra, (δ i j - d)
    have hWe_id : ∑ j ∈ Extra, δ i j = W_extra + Extra.card * d := by
      have h1 : ∀ j ∈ Extra, δ i j = (δ i j - d) + d := fun j hj => by
        have := (Finset.mem_filter.mp hj).2; omega
      calc ∑ j ∈ Extra, δ i j = ∑ j ∈ Extra, ((δ i j - d) + d) := Finset.sum_congr rfl h1
        _ = W_extra + Extra.card * d := by simp [W_extra, Finset.sum_add_distrib]
    have hWm_id : (∑ j ∈ Miss i, δ i j) + W i = (Miss i).card * (d + 1) := by
      have h1 : ∀ j ∈ Miss i, δ i j + (d + 1 - δ i j) = d + 1 := fun j hj => by
        have := (Finset.mem_filter.mp hj).2.2.1; omega
      calc (∑ j ∈ Miss i, δ i j) + W i = ∑ j ∈ Miss i, (δ i j + (d + 1 - δ i j)) := by
            simp [W, Finset.sum_add_distrib]
        _ = ∑ _j ∈ Miss i, (d + 1) := Finset.sum_congr rfl h1
        _ = (Miss i).card * (d + 1) := by simp
    have hWe_tri : (Miss i).card * ((Miss i).card + 1) ≤ 2 * W_extra := by
      set Se := Extra.image (fun j => δ i j - d)
      have hinj_e : Set.InjOn (fun j => δ i j - d) Extra := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        exact hδ_inj i (by omega)
      have hSe_card : Se.card = (Miss i).card := by
        rw [Finset.card_image_of_injOn hinj_e, hcard_eq]
      have hSe_sum : ∑ x ∈ Se, x = W_extra := Finset.sum_image hinj_e
      have hSe_pos : ∀ x ∈ Se, 1 ≤ x := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have := (Finset.mem_filter.mp hj).2; omega
      have htri := sum_ge_tri_of_pos_finset Se hSe_pos
      rw [hSe_card, hSe_sum] at htri
      exact htri
    have hWm_tri : (Miss i).card * ((Miss i).card + 1) ≤ 2 * W i := by
      set Sm := (Miss i).image (fun j => d + 1 - δ i j)
      have hinj_m : Set.InjOn (fun j => d + 1 - δ i j) (Miss i) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2.2.1
        have hb' := (Finset.mem_filter.mp hb).2.2.1
        dsimp only at hab
        exact hδ_inj i (by omega)
      have hSm_card : Sm.card = (Miss i).card := Finset.card_image_of_injOn hinj_m
      have hSm_sum : ∑ x ∈ Sm, x = W i := Finset.sum_image hinj_m
      have hSm_pos : ∀ x ∈ Sm, 1 ≤ x := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have := (Finset.mem_filter.mp hj).2.2.1; omega
      have htri := sum_ge_tri_of_pos_finset Sm hSm_pos
      rw [hSm_card, hSm_sum] at htri
      exact htri
    have hWe_ge_m : (Miss i).card ≤ W_extra := by
      have h1 : 2 * (Miss i).card ≤ (Miss i).card * ((Miss i).card + 1) := by
        rcases Nat.eq_zero_or_pos (Miss i).card with h0 | hpos
        · rw [h0]
        · calc 2 * (Miss i).card = (Miss i).card * 2 := Nat.mul_comm _ _
            _ ≤ (Miss i).card * ((Miss i).card + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsq : 2 * (Miss i).card ^ 2 = (Miss i).card * ((Miss i).card + 1) + (Miss i).card * ((Miss i).card + 1) - 2 * (Miss i).card := by
      zify [show 2 * (Miss i).card ≤ (Miss i).card * ((Miss i).card + 1) + (Miss i).card * ((Miss i).card + 1) by nlinarith]
      ring
    have hexcess : (∑ j ∈ (A i).erase i, δ i j) + (Miss i).card =
        (d + 1).choose 2 + W_extra + W i := by
      have hmul : (Miss i).card * (d + 1) = (Miss i).card * d + (Miss i).card := by ring
      rw [hcard_eq] at hWe_id
      omega
    constructor
    · nlinarith
    · omega
  have hsum_all_le : ∑ i : Fin n, ∑ j ∈ (A i).erase i, δ i j ≤ n * (d + 1).choose 2 + n * e := by
    rw [hsum_δ_eq]
    calc n * backCount ≤ n * ((d + 1).choose 2 + e) := Nat.mul_le_mul_left n hback_le
      _ = n * (d + 1).choose 2 + n * e := Nat.mul_add _ _ _
  constructor
  · have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hrow_excess i).1)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    omega
  · have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hrow_excess i).2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    omega

lemma nat_cauchy_sq {α : Type*} (S : Finset α) (f : α → Nat) :
    (∑ i ∈ S, f i) ^ 2 ≤ S.card * ∑ i ∈ S, (f i) ^ 2 := by
  have hZ : ((∑ i ∈ S, f i : Nat) : Int) ^ 2 ≤ (S.card : Int) * ∑ i ∈ S, ((f i : Int) ^ 2) := by
    have hnonneg : (0 : Int) ≤ ∑ i ∈ S, ∑ j ∈ S, ((f i : Int) - (f j : Int)) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i ∈ S, ∑ j ∈ S, ((f i : Int) - (f j : Int)) ^ 2 =
        2 * ((S.card : Int) * ∑ i ∈ S, ((f i : Int) ^ 2) - (∑ i ∈ S, (f i : Int)) ^ 2) := by
      have h1 : ∀ i j : α, ((f i : Int) - (f j : Int)) ^ 2 =
          (f i : Int) ^ 2 + (f j : Int) ^ 2 - 2 * ((f i : Int) * (f j : Int)) := fun i j => by ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [Nat.cast_sum]
    linarith
  exact_mod_cast hZ

lemma sum_div_two_pow_le (M K : Nat) :
    ∑ k ∈ Finset.range K, M / 2 ^ k ≤ 2 * M := by
  induction K generalizing M with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hshift : ∑ k ∈ Finset.range K, M / 2 ^ (k + 1) = ∑ k ∈ Finset.range K, (M / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hshift]
    have ih' := ih (M / 2)
    omega

def buildSharedLevel (m n : Nat) (prev : List Nat) (shift : Nat) (gs : List Gate) :
    Nat → List Gate × List Nat
  | 0 => (gs, [])
  | k + 1 =>
    let (gs1, ws) := buildSharedLevel m n prev shift gs k
    let u := prev.getD k 0
    let v := prev.getD ((k + shift) % n) 0
    let (gs2, w) := pushOR m gs1 u v
    (gs2, ws ++ [w])

def buildSharedTable (m n : Nat) (base : List Nat) (gs : List Gate) :
    Nat → List Gate × List (List Nat)
  | 0 => (gs, [])
  | 1 => (gs, [base])
  | h + 2 =>
    let (gs1, prevs) := buildSharedTable m n base gs (h + 1)
    let prev := prevs.getD h []
    let (gs2, cur) := buildSharedLevel m n prev (2 ^ h) gs1 n
    (gs2, prevs ++ [cur])

lemma buildSharedLevel_spec {m n h : Nat} (hn_pos : 0 < n) (prev : List Nat) (shift lvlCap : Nat)
    (hprev_len : prev.length = n) (hG0 : GoodGates m h gs0)
    (hprev : ∀ u < n, prev.getD u 0 < m + gs0.length ∧ (wireLvl m gs0).getD (prev.getD u 0) 0 ≤ lvlCap)
    (hcap : lvlCap < h) :
    ∀ k ≤ n,
      let res := buildSharedLevel m n prev shift gs0 k
      (∃ ext, res.1 = gs0 ++ ext) ∧
      GoodGates m h res.1 ∧
      res.1.length = gs0.length + k ∧
      res.2.length = k ∧
      ∀ u < k,
        res.2.getD u 0 < m + res.1.length ∧
        (wireLvl m res.1).getD (res.2.getD u 0) 0 ≤ lvlCap + 1 ∧
        (wireSupps m res.1).getD (res.2.getD u 0) ∅ =
          (wireSupps m gs0).getD (prev.getD u 0) ∅ ∪
          (wireSupps m gs0).getD (prev.getD ((u + shift) % n) 0) ∅ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨[], by simp [buildSharedLevel]⟩, hG0, by simp [buildSharedLevel],
      by simp [buildSharedLevel], fun u hu => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨⟨ext1, hext1⟩, hG1, hlen1, hwlen1, hspec1⟩ := ih (by omega)
    set gs1 := (buildSharedLevel m n prev shift gs0 k).1
    set ws1 := (buildSharedLevel m n prev shift gs0 k).2
    have hu0 := hprev k (by omega)
    have hv0 := hprev ((k + shift) % n) (Nat.mod_lt _ hn_pos)
    have hu1 : prev.getD k 0 < m + gs1.length := by rw [hext1, List.length_append]; omega
    have hv1 : prev.getD ((k + shift) % n) 0 < m + gs1.length := by rw [hext1, List.length_append]; omega
    have hlu1 : (wireLvl m gs1).getD (prev.getD k 0) 0 ≤ lvlCap := by
      rw [hext1, wireLvl_append_prefix m gs0 ext1 _ hu0.1]; exact hu0.2
    have hlv1 : (wireLvl m gs1).getD (prev.getD ((k + shift) % n) 0) 0 ≤ lvlCap := by
      rw [hext1, wireLvl_append_prefix m gs0 ext1 _ hv0.1]; exact hv0.2
    have hG2 := goodGates_pushOR hG1 hu1 hv1 (by omega) (by omega)
    dsimp only
    have hres : buildSharedLevel m n prev shift gs0 (k + 1) =
        (gs1 ++ [⟨GateOp.or, [prev.getD k 0, prev.getD ((k + shift) % n) 0]⟩], ws1 ++ [m + gs1.length]) := rfl
    rw [hres]; dsimp only
    refine ⟨⟨ext1 ++ [⟨GateOp.or, [prev.getD k 0, prev.getD ((k + shift) % n) 0]⟩], by
      rw [hext1, List.append_assoc]⟩, hG2, by simp [hlen1]; omega, by simp [hwlen1], ?_⟩
    intro u hu
    by_cases huk : u < k
    · have hget : (ws1 ++ [m + gs1.length]).getD u 0 = ws1.getD u 0 := by
        simp [List.getD, List.getElem?_append_left (show u < ws1.length by omega)]
      rw [hget]
      obtain ⟨h1, h2, h3⟩ := hspec1 u huk
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · rw [wireLvl_append_prefix m gs1 _ _ h1]; exact h2
      · rw [wireSupps_append_prefix m gs1 _ _ h1]; exact h3
    · have hueq : u = k := by omega
      subst u
      have hget : (ws1 ++ [m + gs1.length]).getD k 0 = m + gs1.length := by
        simp [List.getD, hwlen1]
      rw [hget]
      refine ⟨by simp, ?_, ?_⟩
      · rw [wireLvl_append_one]; omega
      · rw [wireSupps_append_one, hext1,
          wireSupps_append_prefix m gs0 ext1 _ hu0.1,
          wireSupps_append_prefix m gs0 ext1 _ hv0.1]

lemma buildSharedTable_spec {n h : Nat} (hn_pos : 0 < n) (rank : Fin n ≃ Fin n) :
    let base := List.ofFn (fun u : Fin n => 2 * (rank.symm u).val)
    ∀ lvl ≤ h,
      let res := buildSharedTable (2 * n) n base [] lvl
      GoodGates (2 * n) h res.1 ∧
      res.1.length ≤ lvl * n ∧
      res.2.length = lvl ∧
      ∀ s < lvl,
        (res.2.getD s []).length = n ∧
        ∀ u < n,
          (res.2.getD s []).getD u 0 < 2 * n + res.1.length ∧
          (wireLvl (2 * n) res.1).getD ((res.2.getD s []).getD u 0) 0 ≤ s ∧
          (wireSupps (2 * n) res.1).getD ((res.2.getD s []).getD u 0) ∅ =
            (Finset.range (2 ^ s)).biUnion (fun t =>
              {⟨2 * (rank.symm ⟨(u + t) % n, Nat.mod_lt _ hn_pos⟩).val, by omega⟩}) := by
  intro base lvl
  have hbase_len : base.length = n := by simp [base]
  have hbase_get : ∀ (u : Nat) (hu : u < n), base.getD u 0 = 2 * (rank.symm ⟨u, hu⟩).val := by
    intro u hu; simp [base, List.getD, hu]
  induction lvl with
  | zero =>
    intro _
    refine ⟨goodGates_nil (2 * n) h, by simp [buildSharedTable], by simp [buildSharedTable],
      fun s hs => by omega⟩
  | succ lvl' ih =>
    cases lvl' with
    | zero =>
      intro _
      dsimp only
      have hres : buildSharedTable (2 * n) n base [] 1 = ([], [base]) := rfl
      rw [hres]; dsimp only
      refine ⟨goodGates_nil (2 * n) h, by simp, by simp, ?_⟩
      intro s hs
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [List.getD_cons_zero, pow_zero, Finset.range_one, Finset.singleton_biUnion]
      refine ⟨hbase_len, ?_⟩
      intro u hu
      have hbu := hbase_get u hu
      have hlt : base.getD u 0 < 2 * n := by rw [hbu]; omega
      refine ⟨by simp only [List.length_nil, Nat.add_zero]; omega, ?_, ?_⟩
      · rw [wireLvl_lt (2 * n) [] _ hlt]
      · rw [wireSupps_lt (2 * n) [] _ hlt]
        congr 1; apply Fin.ext; dsimp only; rw [hbu]
        congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt hu])
    | succ s0 =>
      intro hle
      obtain ⟨hG1, hsz1, hlen1, hspec1⟩ := ih (by omega)
      set gs1 := (buildSharedTable (2 * n) n base [] (s0 + 1)).1
      set prevs := (buildSharedTable (2 * n) n base [] (s0 + 1)).2
      set prev := prevs.getD s0 []
      obtain ⟨hprev_len, hprev_spec⟩ := hspec1 s0 (Nat.lt_succ_self s0)
      obtain ⟨⟨ext2, hext2⟩, hG2, hsz2, hcur_len, hcur_spec⟩ :=
        buildSharedLevel_spec hn_pos prev (2 ^ s0) s0 hprev_len hG1
          (fun u hu => ⟨(hprev_spec u hu).1, (hprev_spec u hu).2.1⟩) (by omega) n (le_refl n)
      set gs2 := (buildSharedLevel (2 * n) n prev (2 ^ s0) gs1 n).1
      set cur := (buildSharedLevel (2 * n) n prev (2 ^ s0) gs1 n).2
      dsimp only
      have hres : buildSharedTable (2 * n) n base [] (s0 + 2) = (gs2, prevs ++ [cur]) := rfl
      rw [hres]; dsimp only
      refine ⟨hG2, ?_, by simp [hlen1], ?_⟩
      · change gs1.length ≤ (s0 + 1) * n at hsz1
        rw [hsz2]; have : (s0 + 1 + 1) * n = (s0 + 1) * n + n := by ring
        omega
      · intro s hs
        by_cases hlt : s < s0 + 1
        · have hget : (prevs ++ [cur]).getD s [] = prevs.getD s [] := by
            simp [List.getD, List.getElem?_append_left (show s < prevs.length by omega)]
          rw [hget]
          obtain ⟨hsl, hss⟩ := hspec1 s hlt
          refine ⟨hsl, ?_⟩
          intro u hu
          obtain ⟨h1, h2, h3⟩ := hss u hu
          refine ⟨by rw [hext2, List.length_append]; omega, ?_, ?_⟩
          · rw [hext2, wireLvl_append_prefix (2 * n) gs1 ext2 _ h1]; exact h2
          · rw [hext2, wireSupps_append_prefix (2 * n) gs1 ext2 _ h1]; exact h3
        · have hseq : s = s0 + 1 := by omega
          subst s
          have hget : (prevs ++ [cur]).getD (s0 + 1) [] = cur := by
            simp [List.getD, hlen1]
          rw [hget]
          refine ⟨hcur_len, ?_⟩
          intro u hu
          obtain ⟨h1, h2, h3⟩ := hcur_spec u hu
          refine ⟨h1, h2, ?_⟩
          rw [h3, (hprev_spec u hu).2.2, (hprev_spec ((u + 2 ^ s0) % n) (Nat.mod_lt _ hn_pos)).2.2]
          ext l
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
          have hpow : 2 ^ (s0 + 1) = 2 ^ s0 + 2 ^ s0 := by rw [Nat.pow_succ]; omega
          constructor
          · rintro (⟨t, ht, hlt'⟩ | ⟨t, ht, hlt'⟩)
            · exact ⟨t, by omega, hlt'⟩
            · refine ⟨2 ^ s0 + t, by omega, ?_⟩
              have hmod : ((u + 2 ^ s0) % n + t) % n = (u + (2 ^ s0 + t)) % n := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              rw [hlt']; apply Fin.ext; dsimp only
              exact congrArg (fun z : Fin n => 2 * (rank.symm z).val) (Fin.ext hmod)
          · rintro ⟨t, ht, hlt'⟩
            by_cases ht0 : t < 2 ^ s0
            · left; exact ⟨t, ht0, hlt'⟩
            · right
              refine ⟨t - 2 ^ s0, by omega, ?_⟩
              have hmod : ((u + 2 ^ s0) % n + (t - 2 ^ s0)) % n = (u + t) % n := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + 2 ^ s0 + (t - 2 ^ s0) = u + t by omega]
              rw [hlt']; apply Fin.ext; dsimp only
              exact congrArg (fun z : Fin n => 2 * (rank.symm z).val) (Fin.ext hmod.symm)

def rowTree (m n d : Nat) (tbl : List (List Nat)) (leafW : Nat → Nat)
    (rank_i : Nat) (missSlots : Finset Nat) :
    Nat → Nat → List Gate → List Gate × Nat
  | 0, c, gs => (gs, leafW c)
  | j + 1, c, gs =>
    if d + 1 ≤ (2 * c + 1) * 2 ^ j then
      rowTree m n d tbl leafW rank_i missSlots j (2 * c) gs
    else if 1 ≤ c ∧ (c + 1) * 2 ^ (j + 1) ≤ d + 1 ∧
        ∀ x ∈ missSlots, ¬ (c * 2 ^ (j + 1) ≤ x ∧ x < (c + 1) * 2 ^ (j + 1)) then
      let u0 := (rank_i + d + 2 - (c + 1) * 2 ^ (j + 1)) % n
      (gs, (tbl.getD (j + 1) []).getD u0 0)
    else
      let (gs1, wL) := rowTree m n d tbl leafW rank_i missSlots j (2 * c) gs
      let (gs2, wR) := rowTree m n d tbl leafW rank_i missSlots j (2 * c + 1) gs1
      pushOR m gs2 wL wR

def needAt (d : Nat) (missSlots : Finset Nat) (s c : Nat) : Prop :=
  c = 0 ∨ (c * 2 ^ s ≤ d ∧ d + 1 < (c + 1) * 2 ^ s) ∨
    (1 ≤ c ∧ ∃ x ∈ missSlots, c * 2 ^ s ≤ x ∧ x < (c + 1) * 2 ^ s)

noncomputable def countNeeds (d : Nat) (missSlots : Finset Nat) (j c : Nat) : Nat :=
  ∑ s ∈ Finset.Icc 1 j,
    ((Finset.Ico (c * 2 ^ (j - s)) ((c + 1) * 2 ^ (j - s))).filter (needAt d missSlots s)).card

lemma countNeeds_zero (d : Nat) (missSlots : Finset Nat) (c : Nat) :
    countNeeds d missSlots 0 c = 0 := by
  simp [countNeeds]

lemma countNeeds_split (d : Nat) (missSlots : Finset Nat) (j c : Nat) :
    countNeeds d missSlots (j + 1) c =
      (if needAt d missSlots (j + 1) c then 1 else 0) +
        countNeeds d missSlots j (2 * c) + countNeeds d missSlots j (2 * c + 1) := by
  unfold countNeeds
  have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have htop : ((Finset.Ico (c * 2 ^ (j + 1 - (j + 1))) ((c + 1) * 2 ^ (j + 1 - (j + 1)))).filter
      (needAt d missSlots (j + 1))).card = if needAt d missSlots (j + 1) c then 1 else 0 := by
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hsing : Finset.Ico c (c + 1) = {c} := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hsing, Finset.filter_singleton]
    split_ifs <;> simp
  rw [htop, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hsj : s ≤ j := (Finset.mem_Icc.mp hs).2
  have hexp : j + 1 - s = (j - s) + 1 := by omega
  have hpow : 2 ^ (j + 1 - s) = 2 * 2 ^ (j - s) := by rw [hexp, Nat.pow_succ]; ring
  have hL : c * 2 ^ (j + 1 - s) = (2 * c) * 2 ^ (j - s) := by rw [hpow]; ring
  have hM : (2 * c + 1) * 2 ^ (j - s) = (2 * c) * 2 ^ (j - s) + 2 ^ (j - s) := by ring
  have hR : (c + 1) * 2 ^ (j + 1 - s) = (2 * c + 1 + 1) * 2 ^ (j - s) := by rw [hpow]; ring
  have hdisj : Disjoint
      ((Finset.Ico (2 * c * 2 ^ (j - s)) ((2 * c + 1) * 2 ^ (j - s))).filter (needAt d missSlots s))
      ((Finset.Ico ((2 * c + 1) * 2 ^ (j - s)) ((2 * c + 1 + 1) * 2 ^ (j - s))).filter (needAt d missSlots s)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hunion :
      (Finset.Ico (c * 2 ^ (j + 1 - s)) ((c + 1) * 2 ^ (j + 1 - s))).filter (needAt d missSlots s) =
      (Finset.Ico (2 * c * 2 ^ (j - s)) ((2 * c + 1) * 2 ^ (j - s))).filter (needAt d missSlots s) ∪
      (Finset.Ico ((2 * c + 1) * 2 ^ (j - s)) ((2 * c + 1 + 1) * 2 ^ (j - s))).filter (needAt d missSlots s) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, hL, hR]
    have hle : (2 * c) * 2 ^ (j - s) ≤ (2 * c + 1) * 2 ^ (j - s) := Nat.mul_le_mul_right _ (by omega)
    have hle2 : (2 * c + 1) * 2 ^ (j - s) ≤ (2 * c + 1 + 1) * 2 ^ (j - s) := Nat.mul_le_mul_right _ (by omega)
    constructor
    · rintro ⟨⟨h1, h2⟩, hn⟩
      by_cases hm : x < (2 * c + 1) * 2 ^ (j - s)
      · exact Or.inl ⟨⟨h1, hm⟩, hn⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hn⟩
    · rintro (⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩)
      · exact ⟨⟨h1, by omega⟩, hn⟩
      · exact ⟨⟨by omega, h2⟩, hn⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma rowTree_spec {n d h : Nat} (hn_pos : 0 < n) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    (rank : Fin n ≃ Fin n) (tbl : List (List Nat)) (gsTbl : List Gate)
    (htbl_spec : ∀ s < h,
      ∀ u < n,
        (tbl.getD s []).getD u 0 < 2 * n + gsTbl.length ∧
        (wireLvl (2 * n) gsTbl).getD ((tbl.getD s []).getD u 0) 0 ≤ s ∧
        (wireSupps (2 * n) gsTbl).getD ((tbl.getD s []).getD u 0) ∅ =
          (Finset.range (2 ^ s)).biUnion (fun t =>
            {⟨2 * (rank.symm ⟨(u + t) % n, Nat.mod_lt _ hn_pos⟩).val, by omega⟩}))
    (leafW : Nat → Nat) (rank_i : Nat) (hranki : rank_i < n) (missSlots : Finset Nat)
    (hleaf_lt : ∀ x ≤ d, leafW x < 2 * n)
    (hleaf_clean : ∀ x, 1 ≤ x → x ≤ d → x ∉ missSlots →
      leafW x = 2 * (rank.symm ⟨(rank_i + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩).val) :
    ∀ j ≤ h, ∀ c, c * 2 ^ j ≤ d →
      ∀ gs : List Gate, (∃ ext0, gs = gsTbl ++ ext0) → GoodGates (2 * n) h gs →
        let res := rowTree (2 * n) n d tbl leafW rank_i missSlots j c gs
        (∃ ext, res.1 = gs ++ ext) ∧
        GoodGates (2 * n) h res.1 ∧
        res.1.length ≤ gs.length + countNeeds d missSlots j c ∧
        res.2 < 2 * n + res.1.length ∧
        (wireLvl (2 * n) res.1).getD res.2 0 ≤ j ∧
        (wireSupps (2 * n) res.1).getD res.2 ∅ =
          (Finset.Ico (c * 2 ^ j) (min (d + 1) ((c + 1) * 2 ^ j))).biUnion (fun x =>
            (wireSupps (2 * n) gs).getD (leafW x) ∅) := by
  intro j
  induction j with
  | zero =>
    intro _ c hc gs _ hG
    have hlw : leafW c < 2 * n := hleaf_lt c (by simpa using hc)
    refine ⟨⟨[], by simp [rowTree]⟩, hG, by simp [rowTree], by simp [rowTree]; omega, ?_, ?_⟩
    · simp only [rowTree]; rw [wireLvl_lt (2 * n) gs _ hlw]
    · simp only [rowTree, pow_zero, mul_one]
      have hmin : min (d + 1) (c + 1) = c + 1 := by simp at hc; omega
      have hsing : Finset.Ico c (c + 1) = {c} := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hmin, hsing, Finset.singleton_biUnion]
  | succ j ih =>
    intro hjh c hc gs hex0 hG
    have h2pow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; ring
    have hL_le : (2 * c) * 2 ^ j ≤ d := by rw [h2pow] at hc; linarith
    by_cases hright_empty : d + 1 ≤ (2 * c + 1) * 2 ^ j
    · obtain ⟨⟨ext1, hext1⟩, hG1, hsz1, hw1, hl1, hs1⟩ := ih (by omega) (2 * c) hL_le gs hex0 hG
      dsimp only
      have hres : rowTree (2 * n) n d tbl leafW rank_i missSlots (j + 1) c gs =
          rowTree (2 * n) n d tbl leafW rank_i missSlots j (2 * c) gs := by
        simp only [rowTree, hright_empty, ↓reduceIte]
      rw [hres]
      refine ⟨⟨ext1, hext1⟩, hG1, ?_, hw1, by omega, ?_⟩
      · rw [countNeeds_split]; omega
      · rw [hs1]
        have heq1 : c * 2 ^ (j + 1) = 2 * c * 2 ^ j := by rw [h2pow]; ring
        have hmin1 : min (d + 1) ((2 * c + 1) * 2 ^ j) = d + 1 := Nat.min_eq_left hright_empty
        have hmin2 : min (d + 1) ((c + 1) * 2 ^ (j + 1)) = d + 1 := by
          apply Nat.min_eq_left
          have : (2 * c + 1) * 2 ^ j ≤ (c + 1) * 2 ^ (j + 1) := by rw [h2pow]; nlinarith
          omega
        rw [heq1, hmin1, hmin2]
    · by_cases hclean : 1 ≤ c ∧ (c + 1) * 2 ^ (j + 1) ≤ d + 1 ∧
          ∀ x ∈ missSlots, ¬ (c * 2 ^ (j + 1) ≤ x ∧ x < (c + 1) * 2 ^ (j + 1))
      · rcases hclean with ⟨hc1, hcb, hcmiss⟩
        have hj1_lt_h : j + 1 < h := by
          by_contra hge
          have heq : j + 1 = h := by omega
          rw [heq] at hcb
          have h2 : 2 * 2 ^ h ≤ (c + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
          have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
          omega
        set u0 := (rank_i + d + 2 - (c + 1) * 2 ^ (j + 1)) % n
        have hu0_lt : u0 < n := Nat.mod_lt _ hn_pos
        obtain ⟨ht1, ht2, ht3⟩ := htbl_spec (j + 1) hj1_lt_h u0 hu0_lt
        obtain ⟨ext0, hext0⟩ := hex0
        dsimp only
        have hcl : 1 ≤ c ∧ (c + 1) * 2 ^ (j + 1) ≤ d + 1 ∧
            ∀ x ∈ missSlots, ¬ (c * 2 ^ (j + 1) ≤ x ∧ x < (c + 1) * 2 ^ (j + 1)) := ⟨hc1, hcb, hcmiss⟩
        have hres : rowTree (2 * n) n d tbl leafW rank_i missSlots (j + 1) c gs =
            (gs, (tbl.getD (j + 1) []).getD u0 0) := by
          rw [rowTree]
          simp only [hright_empty, ↓reduceIte]
          split_ifs
          rfl
        rw [hres]; dsimp only
        refine ⟨⟨[], by simp⟩, hG, by omega, by rw [hext0, List.length_append]; omega, ?_, ?_⟩
        · rw [hext0, wireLvl_append_prefix (2 * n) gsTbl ext0 _ ht1]; exact ht2
        · rw [hext0, wireSupps_append_prefix (2 * n) gsTbl ext0 _ ht1, ht3]
          have hmin : min (d + 1) ((c + 1) * 2 ^ (j + 1)) = (c + 1) * 2 ^ (j + 1) := Nat.min_eq_right hcb
          rw [hmin]
          ext l
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨t, ht, hlt⟩
            set x := (c + 1) * 2 ^ (j + 1) - 1 - t
            have hx_lo : c * 2 ^ (j + 1) ≤ x := by
              have : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              omega
            have hx_hi : x < (c + 1) * 2 ^ (j + 1) := by
              have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ 2 (by omega)
              have : 1 * 2 ^ (j + 1) ≤ (c + 1) * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hx1 : 1 ≤ x := by
              have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ 2 (by omega)
              have : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hc1
              omega
            have hx_nmiss : x ∉ missSlots := fun hm => hcmiss x hm ⟨hx_lo, hx_hi⟩
            have hlw := hleaf_clean x hx1 (by omega) hx_nmiss
            refine ⟨x, ⟨hx_lo, hx_hi⟩, ?_⟩
            rw [wireSupps_lt (2 * n) _ _ (hleaf_lt x (by omega)), Finset.mem_singleton, hlt]
            apply Fin.ext; dsimp only; rw [hlw]
            refine congrArg (fun z : Fin n => 2 * (rank.symm z).val) (Fin.ext ?_)
            dsimp only [u0]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          · rintro ⟨x, ⟨hx_lo, hx_hi⟩, hlx⟩
            have hx1 : 1 ≤ x := by
              have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ 2 (by omega)
              have : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hc1
              omega
            have hx_nmiss : x ∉ missSlots := fun hm => hcmiss x hm ⟨hx_lo, hx_hi⟩
            have hlw := hleaf_clean x hx1 (by omega) hx_nmiss
            rw [wireSupps_lt (2 * n) _ _ (hleaf_lt x (by omega)), Finset.mem_singleton] at hlx
            set t := (c + 1) * 2 ^ (j + 1) - 1 - x
            have ht_lt : t < 2 ^ (j + 1) := by
              have : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              omega
            refine ⟨t, ht_lt, ?_⟩
            rw [hlx]
            apply Fin.ext; dsimp only; rw [hlw]
            refine congrArg (fun z : Fin n => 2 * (rank.symm z).val) (Fin.ext ?_)
            dsimp only [u0]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
      · have hR_le : (2 * c + 1) * 2 ^ j ≤ d := by omega
        obtain ⟨⟨ext1, hext1⟩, hG1, hsz1, hwL, hlL, hsL⟩ := ih (by omega) (2 * c) hL_le gs hex0 hG
        set gs1 := (rowTree (2 * n) n d tbl leafW rank_i missSlots j (2 * c) gs).1
        set wL := (rowTree (2 * n) n d tbl leafW rank_i missSlots j (2 * c) gs).2
        have hex1 : ∃ ext, gs1 = gsTbl ++ ext := by
          obtain ⟨ext0, hext0⟩ := hex0
          exact ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
        obtain ⟨⟨ext2, hext2⟩, hG2, hsz2, hwR, hlR, hsR⟩ := ih (by omega) (2 * c + 1) hR_le gs1 hex1 hG1
        set gs2 := (rowTree (2 * n) n d tbl leafW rank_i missSlots j (2 * c + 1) gs1).1
        set wR := (rowTree (2 * n) n d tbl leafW rank_i missSlots j (2 * c + 1) gs1).2
        have hwL2 : wL < 2 * n + gs2.length := by rw [hext2, List.length_append]; omega
        have hlL2 : (wireLvl (2 * n) gs2).getD wL 0 ≤ j := by
          rw [hext2, wireLvl_append_prefix (2 * n) gs1 ext2 wL hwL]; exact hlL
        have hG3 := goodGates_pushOR hG2 hwL2 hwR (by omega) (by omega)
        have hneed : needAt d missSlots (j + 1) c := by
          unfold needAt
          by_cases hc0 : c = 0
          · exact Or.inl hc0
          · by_cases hcb : (c + 1) * 2 ^ (j + 1) ≤ d + 1
            · right; right
              refine ⟨by omega, ?_⟩
              by_contra hnone
              push_neg at hnone
              exact hclean ⟨by omega, hcb, fun x hx ⟨h1, h2⟩ => absurd h2 (not_lt.mpr (hnone x hx h1))⟩
            · right; left; exact ⟨hc, by omega⟩
        dsimp only
        have hres : rowTree (2 * n) n d tbl leafW rank_i missSlots (j + 1) c gs =
            (gs2 ++ [⟨GateOp.or, [wL, wR]⟩], 2 * n + gs2.length) := by
          simp only [rowTree, hright_empty, hclean, ↓reduceIte, pushOR]; rfl
        rw [hres]; dsimp only
        refine ⟨⟨ext1 ++ ext2 ++ [⟨GateOp.or, [wL, wR]⟩], by
          rw [hext2, hext1]; simp [List.append_assoc]⟩, hG3, ?_, by simp, ?_, ?_⟩
        · rw [countNeeds_split, if_pos hneed]
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [wireLvl_append_one]; omega
        · rw [wireSupps_append_one, hsR, hext2, wireSupps_append_prefix (2 * n) gs1 ext2 wL hwL, hsL]
          ext l
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
          have hL_eq : c * 2 ^ (j + 1) = (2 * c) * 2 ^ j := by rw [h2pow]; ring
          have hR_eq : (c + 1) * 2 ^ (j + 1) = (2 * c + 1 + 1) * 2 ^ j := by rw [h2pow]; ring
          have hM_le : (2 * c + 1) * 2 ^ j ≤ d + 1 := by omega
          have hLM : (2 * c) * 2 ^ j ≤ (2 * c + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
          constructor
          · rintro (⟨x, ⟨h1, h2⟩, hlx⟩ | ⟨x, ⟨h1, h2⟩, hlx⟩)
            · refine ⟨x, ⟨by omega, by rw [hR_eq]; have : (2 * c + 1) * 2 ^ j ≤ (2 * c + 1 + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega); omega⟩, hlx⟩
            · refine ⟨x, ⟨by omega, by rw [hR_eq]; exact h2⟩, ?_⟩
              have hxl : x ≤ d := by omega
              rw [hext1, wireSupps_append_prefix (2 * n) gs ext1 _ (by have := hleaf_lt x hxl; omega)] at hlx
              exact hlx
          · rintro ⟨x, ⟨h1, h2⟩, hlx⟩
            by_cases hxm : x < (2 * c + 1) * 2 ^ j
            · left; exact ⟨x, ⟨by omega, by omega⟩, hlx⟩
            · right
              have hxl : x ≤ d := by omega
              refine ⟨x, ⟨by omega, by rw [← hR_eq]; exact h2⟩, ?_⟩
              rw [hext1, wireSupps_append_prefix (2 * n) gs ext1 _ (by have := hleaf_lt x hxl; omega)]
              exact hlx

lemma touched_blocks_sq_bound (s : Nat) (missSlots : Finset Nat) :
    let T := (Finset.Ico 1 (missSlots.sum id + 1)).filter
      (fun c => ∃ x ∈ missSlots, c * 2 ^ s ≤ x ∧ x < (c + 1) * 2 ^ s)
    2 ^ s * T.card ^ 2 ≤ 2 * ∑ x ∈ missSlots, x := by
  intro T
  have hpick : ∀ c ∈ T, ∃ x ∈ missSlots, c * 2 ^ s ≤ x ∧ x < (c + 1) * 2 ^ s :=
    fun c hc => (Finset.mem_filter.mp hc).2
  choose fx hfx_mem hfx_lo hfx_hi using fun c (hc : c ∈ T) => hpick c hc
  have hinj : Function.Injective (fun p : {c // c ∈ T} => fx p.1 p.2) := by
    intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    apply Subtype.ext; dsimp only
    have h1lo := hfx_lo c1 hc1
    have h1hi := hfx_hi c1 hc1
    have h2lo := hfx_lo c2 hc2
    have h2hi := hfx_hi c2 hc2
    dsimp only at heq; rw [heq] at h1lo h1hi
    have hpow : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : c1 * 2 ^ s < (c2 + 1) * 2 ^ s := lt_of_le_of_lt h1lo h2hi
    have hlt2 : c2 * 2 ^ s < (c1 + 1) * 2 ^ s := lt_of_le_of_lt h2lo h1hi
    have hle1 : c1 < c2 + 1 := Nat.lt_of_mul_lt_mul_right hlt1
    have hle2 : c2 < c1 + 1 := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have hsub : T.attach.image (fun p => fx p.1 p.2) ⊆ missSlots := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact hfx_mem p.1 p.2
  have hsum1 : ∑ c ∈ T, c * 2 ^ s ≤ ∑ x ∈ missSlots, x := by
    calc ∑ c ∈ T, c * 2 ^ s
        = ∑ p ∈ T.attach, p.1 * 2 ^ s := (Finset.sum_attach T (fun c => c * 2 ^ s)).symm
      _ ≤ ∑ p ∈ T.attach, fx p.1 p.2 := Finset.sum_le_sum fun p _ => hfx_lo p.1 p.2
      _ = ∑ x ∈ T.attach.image (fun p => fx p.1 p.2), x := (Finset.sum_image (f := fun x => x) (fun a _ b _ h => hinj h)).symm
      _ ≤ ∑ x ∈ missSlots, x := Finset.sum_le_sum_of_subset hsub
  have hT_pos : ∀ c ∈ T, 1 ≤ c := fun c hc => (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).1
  have htri := sum_ge_tri_of_pos_finset T hT_pos
  have hsum2 : ∑ c ∈ T, c * 2 ^ s = (∑ c ∈ T, c) * 2 ^ s := (Finset.sum_mul T id (2 ^ s)).symm
  rw [hsum2] at hsum1
  have hsq : T.card ^ 2 ≤ T.card * (T.card + 1) := by nlinarith
  calc 2 ^ s * T.card ^ 2 ≤ 2 ^ s * (T.card * (T.card + 1)) := Nat.mul_le_mul_left _ hsq
    _ ≤ 2 ^ s * (2 * ∑ c ∈ T, c) := Nat.mul_le_mul_left _ htri
    _ = 2 * ((∑ c ∈ T, c) * 2 ^ s) := by ring
    _ ≤ 2 * ∑ x ∈ missSlots, x := Nat.mul_le_mul_left 2 hsum1

lemma part2_circuit {n d h e r : Nat} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {A : Fin n → Finset (Fin n)} (rank : Fin n ≃ Fin n)
    (hdiag : ∀ i, i ∈ A i) (hcard : ∀ i, (A i).card ≤ d + 1)
    (hfits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z))
    (hW_bound : ∑ i : Fin n,
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i),
      (d + 1 - ((rank j).val + n - (rank i).val) % n) ≤ n * e)
    (her : e ≤ r ^ 2) :
    ∃ C : Circuit,
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (oneHot (2 * n) l)).getD w false =
          decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size ≤ 4 * n * (h + r) := by
  have hn_pos : 0 < n := by omega
  by_cases hh0 : h = 0
  · subst hh0
    have hd0 : d = 0 := by simp at hdh; omega
    have hn1 : n = 1 := by omega
    refine ⟨⟨[], 0⟩, fun j hj => by simp at hj, fun g hg => by simp at hg, ?_, ?_, by simp [Circuit.size]⟩
    · intro _ i
      refine ⟨2 * i.val + 1, by omega, ?_⟩
      intro l
      have h1 := supp_input ⟨[], 0⟩ (2 * n) (2 * i.val + 1) (by omega)
      have hA_eq : A i = {i} := by
        ext j
        have hij : j = i := Fin.ext (by omega)
        subst j; simp [hdiag i]
      have hiff : ((Circuit.mk [] 0).wires (oneHot (2 * n) l)).getD (2 * i.val + 1) false = true ↔
          ∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
        rw [← mem_supp_iff, h1, Finset.mem_singleton, hA_eq]
        simp only [Finset.mem_singleton, exists_eq_left, ↓reduceIte]
        exact Fin.ext_iff
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hiff)
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun j hj => by simp [Circuit.size] at hj⟩
  obtain ⟨herase_eq, _, _⟩ := regular_tournament hn hdiag hcard hfits
  let δ := fun i j : Fin n => ((rank j).val + n - (rank i).val) % n
  let Miss := fun i : Fin n => (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧ δ i j ≤ d ∧ j ∉ A i)
  let Extra := fun i : Fin n => ((A i).erase i).filter (fun j => d < δ i j)
  have hδ_inj : ∀ i : Fin n, Function.Injective (δ i) := by
    intro i a b hab
    have hmod : ∀ x : Fin n, ((rank x).val + n - (rank i).val) % n =
        if (rank i).val ≤ (rank x).val then (rank x).val - (rank i).val else (rank x).val + n - (rank i).val := by
      intro x
      have hx := (rank x).isLt; have hi := (rank i).isLt
      split_ifs with hle
      · rw [show (rank x).val + n - (rank i).val = ((rank x).val - (rank i).val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    dsimp only [δ] at hab
    rw [hmod a, hmod b] at hab
    have ha := (rank a).isLt; have hb := (rank b).isLt; have hi := (rank i).isLt
    exact rank.injective (Fin.ext (by split_ifs at hab <;> omega))
  have hcard_ME : ∀ i : Fin n, (Extra i).card = (Miss i).card := by
    intro i
    set I_set : Finset (Fin n) := Finset.univ.filter (fun j => i ≠ j ∧ δ i j ≤ d)
    set Kept : Finset (Fin n) := ((A i).erase i).filter (fun j => δ i j ≤ d)
    have hI_img : I_set.image (δ i) = Finset.Icc 1 d := by
      ext t
      simp only [Finset.mem_image, I_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨hij, hle⟩, rfl⟩
        have hne : (rank i).val ≠ (rank j).val := fun h => hij (rank.injective (Fin.ext h))
        refine ⟨?_, hle⟩
        dsimp only [δ]
        by_cases h1 : (rank i).val < (rank j).val
        · rw [show (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rintro ⟨h1, h2⟩
        let target : Fin n := ⟨((rank i).val + t) % n, Nat.mod_lt _ hn_pos⟩
        let j := rank.symm target
        have hrj : (rank j).val = ((rank i).val + t) % n := by simp [j, target]
        have hδj : δ i j = t := by
          dsimp only [δ]; rw [hrj]
          by_cases hsum : (rank i).val + t < n
          · rw [Nat.mod_eq_of_lt hsum, show (rank i).val + t + n - (rank i).val = t + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hm : ((rank i).val + t) % n = (rank i).val + t - n := by
              conv_lhs => rw [show (rank i).val + t = ((rank i).val + t - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show (rank i).val + t - n + n - (rank i).val = t by omega, Nat.mod_eq_of_lt (by omega)]
        have hij : i ≠ j := by
          intro heq
          have : δ i j = 0 := by rw [← heq]; dsimp only [δ]; simp
          omega
        exact ⟨j, ⟨hij, by omega⟩, hδj⟩
    have hI_card : I_set.card = d := by
      have h1 := Finset.card_image_of_injective I_set (hδ_inj i)
      rw [hI_img, Nat.card_Icc] at h1; omega
    have h1 : I_set = Kept ∪ Miss i ∧ Disjoint Kept (Miss i) := by
      refine ⟨?_, ?_⟩
      · ext j; simp only [I_set, Kept, Miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_erase, true_and]
        by_cases hjA : j ∈ A i <;> by_cases hij : i = j <;> simp [hjA, hij, eq_comm]
      · rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
    have h2 : (A i).erase i = Kept ∪ Extra i ∧ Disjoint Kept (Extra i) := by
      refine ⟨?_, ?_⟩
      · ext j; simp only [Kept, Extra, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; by_cases hle : δ i j ≤ d
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hc1 : I_set.card = Kept.card + (Miss i).card := by rw [h1.1, Finset.card_union_of_disjoint h1.2]
    have hc2 : ((A i).erase i).card = Kept.card + (Extra i).card := by rw [h2.1, Finset.card_union_of_disjoint h2.2]
    rw [hI_card] at hc1; rw [herase_eq i] at hc2; omega
  have hbij_ex : ∀ i : Fin n, ∃ e_i : {j // j ∈ Miss i} ≃ {j // j ∈ Extra i}, True := by
    intro i
    have h1 : Fintype.card {j // j ∈ Miss i} = Fintype.card {j // j ∈ Extra i} := by
      simp [hcard_ME i]
    exact ⟨Fintype.equivOfCardEq h1, trivial⟩
  choose bijME _ using hbij_ex
  let missSlots : Fin n → Finset Nat := fun i => (Miss i).image (fun j => d + 1 - δ i j)
  let slotElem : Fin n → Nat → Fin n := fun i x =>
    if x = 0 then i
    else
      let u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
      if hu : u ∈ Miss i then (bijME i ⟨u, hu⟩).1 else u
  let leafW : Fin n → Nat → Nat := fun i x =>
    if x = 0 then 2 * i.val + 1 else 2 * (slotElem i x).val
  have hslot_bij : ∀ i : Fin n,
      (∀ x ≤ d, slotElem i x ∈ A i) ∧
      (∀ j ∈ A i, ∃ x ≤ d, slotElem i x = j ∧ (x = 0 ↔ j = i)) := by
    intro i
    have hδ_of_x : ∀ x, 1 ≤ x → x ≤ d →
        let u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
        δ i u = d + 1 - x ∧ u ≠ i := by
      intro x hx1 hxd u
      have hru : (rank u).val = ((rank i).val + d + 1 - x) % n := by simp [u]
      have hdt : 1 ≤ d + 1 - x ∧ d + 1 - x ≤ d := by omega
      have hδu : δ i u = d + 1 - x := by
        dsimp only [δ]; rw [hru]
        have hi := (rank i).isLt
        by_cases hsum : (rank i).val + (d + 1 - x) < n
        · rw [show (rank i).val + d + 1 - x = (rank i).val + (d + 1 - x) by omega,
            Nat.mod_eq_of_lt hsum,
            show (rank i).val + (d + 1 - x) + n - (rank i).val = (d + 1 - x) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hm : ((rank i).val + d + 1 - x) % n = (rank i).val + (d + 1 - x) - n := by
            conv_lhs => rw [show (rank i).val + d + 1 - x = ((rank i).val + (d + 1 - x) - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, show (rank i).val + (d + 1 - x) - n + n - (rank i).val = d + 1 - x by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hne : u ≠ i := by
        intro heq
        have : δ i u = 0 := by rw [heq]; dsimp only [δ]; simp
        omega
      exact ⟨hδu, hne⟩
    constructor
    · intro x hx
      by_cases hx0 : x = 0
      · simp only [slotElem, hx0, ↓reduceIte]; exact hdiag i
      · simp only [slotElem, hx0, ↓reduceIte]
        set u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
        by_cases hu : u ∈ Miss i
        · simp only [hu, ↓reduceDIte]
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (bijME i ⟨u, hu⟩).2).1).2
        · simp only [hu, ↓reduceDIte]
          obtain ⟨hδu, hne⟩ := hδ_of_x x (by omega) hx
          change δ i u = d + 1 - x at hδu
          by_contra hnotA
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne.symm, by omega, hnotA⟩)
    · intro j hjA
      by_cases hji : j = i
      · subst hji; exact ⟨0, Nat.zero_le d, by simp [slotElem], by simp⟩
      · have hj_er : j ∈ (A i).erase i := Finset.mem_erase.mpr ⟨hji, hjA⟩
        by_cases hle : δ i j ≤ d
        · have hδ_pos : 1 ≤ δ i j := by
            have hne : (rank i).val ≠ (rank j).val := fun h => hji (rank.injective (Fin.ext h)).symm
            dsimp only [δ]
            by_cases h1 : (rank i).val < (rank j).val
            · rw [show (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          set x := d + 1 - δ i j
          have hx1 : 1 ≤ x := by omega
          have hxd : x ≤ d := by omega
          obtain ⟨hδu, _⟩ := hδ_of_x x hx1 hxd
          set u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
          have huj : u = j := hδ_inj i (by rw [hδu]; omega)
          have hu_nmiss : u ∉ Miss i := by
            rw [huj]; intro hm; exact (Finset.mem_filter.mp hm).2.2.2 hjA
          refine ⟨x, hxd, ?_, by simp [hji, show x ≠ 0 by omega]⟩
          dsimp only [slotElem]
          rw [if_neg (show x ≠ 0 by omega)]
          change (if hu : u ∈ Miss i then (bijME i ⟨u, hu⟩).1 else u) = j
          rw [dif_neg hu_nmiss, huj]
        · have hjE : j ∈ Extra i := Finset.mem_filter.mpr ⟨hj_er, by omega⟩
          set m := (bijME i).symm ⟨j, hjE⟩
          have hm_mem : m.1 ∈ Miss i := m.2
          have hm_ne : i ≠ m.1 := (Finset.mem_filter.mp hm_mem).2.1
          have hm_le : δ i m.1 ≤ d := (Finset.mem_filter.mp hm_mem).2.2.1
          have hm_pos : 1 ≤ δ i m.1 := by
            have hne : (rank i).val ≠ (rank m.1).val := fun h => hm_ne (rank.injective (Fin.ext h))
            dsimp only [δ]
            by_cases h1 : (rank i).val < (rank m.1).val
            · rw [show (rank m.1).val + n - (rank i).val = ((rank m.1).val - (rank i).val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          set x := d + 1 - δ i m.1
          have hx1 : 1 ≤ x := by omega
          have hxd : x ≤ d := by omega
          obtain ⟨hδu, _⟩ := hδ_of_x x hx1 hxd
          set u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
          have hum : u = m.1 := hδ_inj i (by rw [hδu]; omega)
          have hu_miss : u ∈ Miss i := by rwa [hum]
          refine ⟨x, hxd, ?_, by simp [hji, show x ≠ 0 by omega]⟩
          dsimp only [slotElem]
          rw [if_neg (show x ≠ 0 by omega)]
          change (if hu : u ∈ Miss i then (bijME i ⟨u, hu⟩).1 else u) = j
          rw [dif_pos hu_miss]
          have heq_sub : (⟨u, hu_miss⟩ : {k // k ∈ Miss i}) = m := Subtype.ext hum
          rw [heq_sub]
          simp [m]
  have hleaf_clean : ∀ (i : Fin n) x, 1 ≤ x → x ≤ d → x ∉ missSlots i →
      leafW i x = 2 * (rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩).val := by
    intro i x hx1 hxd hnm
    have hx0 : x ≠ 0 := by omega
    simp only [leafW, slotElem, hx0, ↓reduceIte]
    set u := rank.symm ⟨((rank i).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
    have hu_nmiss : u ∉ Miss i := by
      intro hu
      have hru : (rank u).val = ((rank i).val + d + 1 - x) % n := by simp [u]
      have hδu : δ i u = d + 1 - x := by
        dsimp only [δ]; rw [hru]
        have hi := (rank i).isLt
        by_cases hsum : (rank i).val + (d + 1 - x) < n
        · rw [show (rank i).val + d + 1 - x = (rank i).val + (d + 1 - x) by omega,
            Nat.mod_eq_of_lt hsum,
            show (rank i).val + (d + 1 - x) + n - (rank i).val = (d + 1 - x) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hm : ((rank i).val + d + 1 - x) % n = (rank i).val + (d + 1 - x) - n := by
            conv_lhs => rw [show (rank i).val + d + 1 - x = ((rank i).val + (d + 1 - x) - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, show (rank i).val + (d + 1 - x) - n + n - (rank i).val = d + 1 - x by omega,
            Nat.mod_eq_of_lt (by omega)]
      apply hnm
      rw [Finset.mem_image]
      exact ⟨u, hu, by rw [hδu]; omega⟩
    simp only [hu_nmiss, ↓reduceDIte]
  let base := List.ofFn (fun u : Fin n => 2 * (rank.symm u).val)
  obtain ⟨hG_tbl, hsz_tbl, _, htbl_spec⟩ := buildSharedTable_spec (h := h) hn_pos rank h (le_refl h)
  set gsTbl := (buildSharedTable (2 * n) n base [] h).1
  set tbl := (buildSharedTable (2 * n) n base [] h).2
  have hbuild_rows : ∀ k (hk : k ≤ n),
      ∃ gs : List Gate, (∃ ext, gs = gsTbl ++ ext) ∧ GoodGates (2 * n) h gs ∧
        gs.length ≤ gsTbl.length + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          countNeeds d (missSlots i) h 0 ∧
        ∀ i : Fin n, i.val < k → ∃ w < 2 * n + gs.length,
          (wireSupps (2 * n) gs).getD w ∅ =
            Finset.univ.filter (fun l : Fin (2 * n) =>
              ∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨gsTbl, ⟨[], by simp⟩, hG_tbl, by simp, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨gs0, ⟨ext0, hext0⟩, hG0, hsz0, hprev⟩ := ih (by omega)
      set i0 : Fin n := ⟨k, by omega⟩
      have hleaf_lt0 : ∀ x ≤ d, leafW i0 x < 2 * n := fun x _ => by
        dsimp only [leafW]; split_ifs <;> omega
      obtain ⟨⟨ext1, hext1⟩, hG1, hsz1, hw1, _, hs1⟩ :=
        rowTree_spec hn_pos hn hdh rank tbl gsTbl (fun s hs u hu => (htbl_spec s hs).2 u hu)
          (leafW i0) (rank i0).val (rank i0).isLt (missSlots i0) hleaf_lt0 (hleaf_clean i0)
          h (le_refl h) 0 (by simp) gs0 ⟨ext0, hext0⟩ hG0
      set gs1 := (rowTree (2 * n) n d tbl (leafW i0) (rank i0).val (missSlots i0) h 0 gs0).1
      set w1 := (rowTree (2 * n) n d tbl (leafW i0) (rank i0).val (missSlots i0) h 0 gs0).2
      refine ⟨gs1, ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩, hG1, ?_, ?_⟩
      · have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
          omega
        rw [hfilt, Finset.sum_insert (by simp [i0])]
        omega
      · intro i hi
        by_cases hik : i.val < k
        · obtain ⟨w, hw, hws⟩ := hprev i hik
          refine ⟨w, by rw [hext1, List.length_append]; omega, ?_⟩
          rw [hext1, wireSupps_append_prefix (2 * n) gs0 ext1 w hw, hws]
        · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
          subst hieq
          refine ⟨w1, hw1, ?_⟩
          rw [hs1]
          have hmin : min (d + 1) ((0 + 1) * 2 ^ h) = d + 1 := by simp [Nat.min_eq_left hdh]
          rw [Nat.zero_mul, hmin]
          ext l
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, ⟨_, hxd⟩, hlx⟩
            rw [wireSupps_lt (2 * n) gs0 _ (hleaf_lt0 x (by omega)), Finset.mem_singleton] at hlx
            have hA_mem := (hslot_bij i0).1 x (by omega)
            by_cases hx0 : x = 0
            · subst hx0
              simp only [leafW, slotElem, ↓reduceIte] at hlx
              refine ⟨i0, hdiag i0, ?_⟩
              rw [hlx]; simp
            · simp only [leafW, hx0, ↓reduceIte] at hlx
              have hne_i0 : slotElem i0 x ≠ i0 := by
                intro heq
                obtain ⟨x', hx', hx'eq, hx'iff⟩ := (hslot_bij i0).2 (slotElem i0 x) hA_mem
                have hslot_ne : slotElem i0 x ≠ i0 := by
                  dsimp only [slotElem]
                  simp only [hx0, ↓reduceIte]
                  set u := rank.symm ⟨((rank i0).val + d + 1 - x) % n, Nat.mod_lt _ hn_pos⟩
                  by_cases hu : u ∈ Miss i0
                  · simp only [hu, ↓reduceDIte]
                    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (bijME i0 ⟨u, hu⟩).2).1).1
                  · simp only [hu, ↓reduceDIte]
                    intro hu0
                    have hmod : ((rank i0).val + d + 1 - x) % n = (rank i0).val := by
                      have := congrArg (fun z => (rank z).val) hu0
                      simpa [u] using this
                    have hi := (rank i0).isLt
                    by_cases hsum : (rank i0).val + (d + 1 - x) < n
                    · rw [show (rank i0).val + d + 1 - x = (rank i0).val + (d + 1 - x) by omega,
                        Nat.mod_eq_of_lt hsum] at hmod; omega
                    · have hm : ((rank i0).val + d + 1 - x) % n = (rank i0).val + (d + 1 - x) - n := by
                        conv_lhs => rw [show (rank i0).val + d + 1 - x = ((rank i0).val + (d + 1 - x) - n) + n by omega]
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      rw [hm] at hmod; omega
                exact hslot_ne heq
              refine ⟨slotElem i0 x, hA_mem, ?_⟩
              rw [hlx]; simp [hne_i0]
          · rintro ⟨j, hjA, hlj⟩
            obtain ⟨x, hxd, hxj, hx0iff⟩ := (hslot_bij i0).2 j hjA
            refine ⟨x, ⟨Nat.zero_le x, by omega⟩, ?_⟩
            rw [wireSupps_lt (2 * n) gs0 _ (hleaf_lt0 x hxd), Finset.mem_singleton]
            apply Fin.ext; dsimp only [leafW]
            by_cases hx0 : x = 0
            · have hji : j = i0 := hx0iff.mp hx0
              simp only [hx0, ↓reduceIte]
              rw [hji] at hlj; simp at hlj; omega
            · have hji : j ≠ i0 := fun h => hx0 (hx0iff.mpr h)
              simp only [hx0, ↓reduceIte, hxj]
              simp [hji] at hlj; omega
  obtain ⟨gsF, _, hGF, hszF, houtsF⟩ := hbuild_rows n (le_refl n)
  have hfilt_univ : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hfilt_univ] at hszF
  have hsum_needs : ∑ i : Fin n, countNeeds d (missSlots i) h 0 ≤ 2 * n * h + 4 * n * r := by
    have hW_eq : ∀ i : Fin n, ∑ x ∈ missSlots i, x = ∑ j ∈ Miss i, (d + 1 - δ i j) := by
      intro i
      refine Finset.sum_image ?_
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.2.1
      have hb' := (Finset.mem_filter.mp hb).2.2.1
      dsimp only at hab
      exact hδ_inj i (by omega)
    set Tblk : Fin n → Nat → Finset Nat := fun i s =>
      (Finset.Ico 1 ((missSlots i).sum id + 1)).filter
        (fun c => ∃ x ∈ missSlots i, c * 2 ^ s ≤ x ∧ x < (c + 1) * 2 ^ s)
    have hrow_cnt : ∀ i : Fin n,
        countNeeds d (missSlots i) h 0 ≤ 2 * h + ∑ s ∈ Finset.Icc 1 h, (Tblk i s).card := by
      intro i
      unfold countNeeds
      have hper : ∀ s ∈ Finset.Icc 1 h,
          ((Finset.Ico (0 * 2 ^ (h - s)) ((0 + 1) * 2 ^ (h - s))).filter (needAt d (missSlots i) s)).card ≤
            2 + (Tblk i s).card := by
        intro s _
        have hsub : (Finset.Ico (0 * 2 ^ (h - s)) ((0 + 1) * 2 ^ (h - s))).filter (needAt d (missSlots i) s) ⊆
            ({0, d / 2 ^ s} : Finset Nat) ∪ Tblk i s := by
          intro c hc
          have hn_c := (Finset.mem_filter.mp hc).2
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          rcases hn_c with rfl | ⟨h1, h2⟩ | ⟨hc1, x, hx, hxlo, hxhi⟩
          · left; left; rfl
          · left; right
            have hpow : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
            have hle1 : c ≤ d / 2 ^ s := (Nat.le_div_iff_mul_le hpow).mpr h1
            have hlt2 : d / 2 ^ s < c + 1 := (Nat.div_lt_iff_lt_mul hpow).mpr (by omega)
            omega
          · right
            rw [Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨hc1, ?_⟩, x, hx, hxlo, hxhi⟩
            have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
            have hxle : x ≤ (missSlots i).sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
            have hcle : c ≤ c * 2 ^ s := Nat.le_mul_of_pos_right c hpow
            omega
        calc ((Finset.Ico (0 * 2 ^ (h - s)) ((0 + 1) * 2 ^ (h - s))).filter (needAt d (missSlots i) s)).card
            ≤ (({0, d / 2 ^ s} : Finset Nat) ∪ Tblk i s).card := Finset.card_le_card hsub
          _ ≤ ({0, d / 2 ^ s} : Finset Nat).card + (Tblk i s).card := Finset.card_union_le _ _
          _ ≤ 2 + (Tblk i s).card := by
              have := Finset.card_insert_le 0 {d / 2 ^ s}
              simp at this; omega
      calc ∑ s ∈ Finset.Icc 1 h, _ ≤ ∑ s ∈ Finset.Icc 1 h, (2 + (Tblk i s).card) := Finset.sum_le_sum hper
        _ = 2 * h + ∑ s ∈ Finset.Icc 1 h, (Tblk i s).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
            simp [mul_comm]
    have hsum_rows : ∑ i : Fin n, countNeeds d (missSlots i) h 0 ≤
        2 * n * h + ∑ s ∈ Finset.Icc 1 h, ∑ i : Fin n, (Tblk i s).card := by
      calc ∑ i : Fin n, countNeeds d (missSlots i) h 0
          ≤ ∑ i : Fin n, (2 * h + ∑ s ∈ Finset.Icc 1 h, (Tblk i s).card) := Finset.sum_le_sum fun i _ => hrow_cnt i
        _ = 2 * n * h + ∑ i : Fin n, ∑ s ∈ Finset.Icc 1 h, (Tblk i s).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
        _ = 2 * n * h + ∑ s ∈ Finset.Icc 1 h, ∑ i : Fin n, (Tblk i s).card := by rw [Finset.sum_comm]
    have hS_bound : ∀ s : Nat, 1 ≤ s →
        (∑ i : Fin n, (Tblk i s).card) ≤ (n * r) / 2 ^ ((s - 1) / 2) := by
      intro s hs1
      set Ss := ∑ i : Fin n, (Tblk i s).card
      have hcs := nat_cauchy_sq (Finset.univ : Finset (Fin n)) (fun i => (Tblk i s).card)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      have hsq_sum : 2 ^ s * ∑ i : Fin n, (Tblk i s).card ^ 2 ≤ 2 * (n * e) := by
        calc 2 ^ s * ∑ i : Fin n, (Tblk i s).card ^ 2
            = ∑ i : Fin n, (2 ^ s * (Tblk i s).card ^ 2) := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin n, (2 * ∑ x ∈ missSlots i, x) :=
              Finset.sum_le_sum fun i _ => touched_blocks_sq_bound s (missSlots i)
          _ = 2 * ∑ i : Fin n, ∑ x ∈ missSlots i, x := (Finset.mul_sum _ _ _).symm
          _ = 2 * ∑ i : Fin n, ∑ j ∈ Miss i, (d + 1 - δ i j) := by
              congr 1; exact Finset.sum_congr rfl fun i _ => hW_eq i
          _ ≤ 2 * (n * e) := Nat.mul_le_mul_left 2 hW_bound
      have hSs_sq : 2 ^ s * Ss ^ 2 ≤ 2 * (n * r) ^ 2 := by
        calc 2 ^ s * Ss ^ 2 ≤ 2 ^ s * (n * ∑ i : Fin n, (Tblk i s).card ^ 2) := Nat.mul_le_mul_left _ hcs
          _ = n * (2 ^ s * ∑ i : Fin n, (Tblk i s).card ^ 2) := by ring
          _ ≤ n * (2 * (n * e)) := Nat.mul_le_mul_left n hsq_sum
          _ ≤ n * (2 * (n * r ^ 2)) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n her))
          _ = 2 * (n * r) ^ 2 := by ring
      set k := (s - 1) / 2
      have h2k_le : 2 * (2 ^ k) ^ 2 ≤ 2 ^ s := by
        have h1 : 2 * (2 ^ k) ^ 2 = 2 ^ (2 * k + 1) := by
          rw [sq, ← Nat.pow_add, show k + k = 2 * k by omega, Nat.pow_succ]; ring
        rw [h1]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_sq : (Ss * 2 ^ k) ^ 2 ≤ (n * r) ^ 2 := by
        have h1 : 2 * (Ss * 2 ^ k) ^ 2 ≤ 2 * (n * r) ^ 2 := by
          calc 2 * (Ss * 2 ^ k) ^ 2 = (2 * (2 ^ k) ^ 2) * Ss ^ 2 := by ring
            _ ≤ 2 ^ s * Ss ^ 2 := Nat.mul_le_mul_right _ h2k_le
            _ ≤ 2 * (n * r) ^ 2 := hSs_sq
        omega
      have hmul_le : Ss * 2 ^ k ≤ n * r := by
        by_contra hgt
        have hlt : n * r < Ss * 2 ^ k := by omega
        have : (n * r) ^ 2 < (Ss * 2 ^ k) ^ 2 := by rw [sq, sq]; exact Nat.mul_lt_mul'' hlt hlt
        omega
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).mpr hmul_le
    have hsum_S : ∑ s ∈ Finset.Icc 1 h, ∑ i : Fin n, (Tblk i s).card ≤ 4 * n * r := by
      have h1 : ∑ s ∈ Finset.Icc 1 h, ∑ i : Fin n, (Tblk i s).card ≤
          ∑ s ∈ Finset.Icc 1 h, (n * r) / 2 ^ ((s - 1) / 2) :=
        Finset.sum_le_sum fun s hs => hS_bound s (Finset.mem_Icc.mp hs).1
      have h2 : ∑ s ∈ Finset.Icc 1 h, (n * r) / 2 ^ ((s - 1) / 2) ≤
          2 * ∑ k ∈ Finset.range h, (n * r) / 2 ^ k := by
        have hsplit : Finset.Icc 1 h =
            (Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = 0) ∪
            (Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = 1) := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hs; by_cases hm : (s - 1) % 2 = 0
            · exact Or.inl ⟨hs, hm⟩
            · exact Or.inr ⟨hs, by omega⟩
          · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
        have hdisj : Disjoint ((Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = 0))
            ((Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = 1)) := by
          rw [Finset.disjoint_left]; intro s h1' h2'
          have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hpart : ∀ rem : Nat, rem < 2 →
            ∑ s ∈ (Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = rem), (n * r) / 2 ^ ((s - 1) / 2) ≤
              ∑ k ∈ Finset.range h, (n * r) / 2 ^ k := by
          intro rem _
          set F := (Finset.Icc 1 h).filter (fun s => (s - 1) % 2 = rem)
          have hinj : Set.InjOn (fun s => (s - 1) / 2) F := by
            intro a ha b hb hab
            have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
            have ha2 := (Finset.mem_filter.mp ha).2
            have hb2 := (Finset.mem_filter.mp hb).2
            dsimp only at hab
            omega
          have hsub : F.image (fun s => (s - 1) / 2) ⊆ Finset.range h := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
            have hs1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
            rw [Finset.mem_range]; omega
          calc ∑ s ∈ F, (n * r) / 2 ^ ((s - 1) / 2)
              = ∑ k ∈ F.image (fun s => (s - 1) / 2), (n * r) / 2 ^ k := (Finset.sum_image (f := fun k => (n * r) / 2 ^ k) hinj).symm
            _ ≤ ∑ k ∈ Finset.range h, (n * r) / 2 ^ k := Finset.sum_le_sum_of_subset hsub
        have hev := hpart 0 (by omega)
        have hod := hpart 1 (by omega)
        omega
      have h3 := sum_div_two_pow_le (n * r) h
      have h4 : 2 * (2 * (n * r)) = 4 * n * r := by ring
      omega
    omega
  refine ⟨⟨gsF, 0⟩, hGF.1.1, hGF.1.2, ?_, ?_, ?_⟩
  · intro _ i
    obtain ⟨w, hw, hws⟩ := houtsF i i.isLt
    refine ⟨w, hw, ?_⟩
    intro l
    have h1 := wireSupps_eq_supp hGF.1 w hw
    have hiff : ((Circuit.mk gsF 0).wires (oneHot (2 * n) l)).getD w false = true ↔
        ∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
      rw [← mem_supp_iff, h1, hws, Finset.mem_filter]
      simp
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hiff)
  · refine ⟨fun w => (wireLvl (2 * n) gsF).getD w 0, fun w hw => wireLvl_lt (2 * n) gsF w hw, ?_⟩
    intro j hj
    exact ⟨hGF.2 (2 * n + j) (by simp [Circuit.size] at hj ⊢; omega), wireLvl_strict hGF.1 j hj⟩
  · change gsF.length ≤ 4 * n * (h + r)
    calc gsF.length ≤ gsTbl.length + ∑ i : Fin n, countNeeds d (missSlots i) h 0 := hszF
      _ ≤ h * n + (2 * n * h + 4 * n * r) := Nat.add_le_add hsz_tbl hsum_needs
      _ ≤ 4 * n * (h + r) := by nlinarith

end PEqualNP.Outside.L_lib_1932_aux

theorem PEqualNP.Outside.L_lib_1932 : ∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ d h : Nat, n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (P A : Fin n → Finset (Fin n)) =>
      (∀ i, i ∈ A i ∧ P i ⊆ A i ∧ (A i).card ≤ d+1) ∧ fits (fun _ => A) ∧
        ∃ C, makes (fun _ => A) C ∧ shallow C h
    let cost := fun (P : Fin n → Finset (Fin n)) => Finset.univ.sum (fun i => ((P i).erase i).card)
    ∀ P A, valid P A → (∀ B, valid P B → B = A) →
      ∀ e : Nat, cost P ≤ (d+1).choose 2 + e →
        ∃ rank : Fin n ≃ Fin n,
          let miss := fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
            i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ A i)).card
          Finset.univ.sum (fun i : Fin n => (miss i)^2) ≤ n*e ∧
          ∀ r : Nat, e ≤ r^2 → ∃ C, makes (fun _ => A) C ∧ shallow C h ∧ C.size ≤ 4*n*(h+r) := by
  intro n _ fits makes shallow d h hn hdh valid cost P A hval huniq e hcost
  obtain ⟨rank, hfree⟩ := PEqualNP.Outside.L_lib_1932_aux.no_free_cycle_of_unique hn hdh
    (fun i => (hval.1 i).1) (fun i => (hval.1 i).2.1) (fun i => (hval.1 i).2.2) hval.2.1
    (fun B hB1 hB2 ⟨C, hC1, hC2, hC3, hC4⟩ => huniq B ⟨hB1, hB2, ⟨C, ⟨hC1, hC2, hC3⟩, hC4⟩⟩)
  obtain ⟨hmiss_sq, hW_bound⟩ := PEqualNP.Outside.L_lib_1932_aux.distance_bounds hn rank
    (fun i => (hval.1 i).1) (fun i => (hval.1 i).2.2) hval.2.1 hfree hcost
  refine ⟨rank, hmiss_sq, ?_⟩
  intro r her
  obtain ⟨C, hC1, hC2, hC3, hC4, hCsz⟩ := PEqualNP.Outside.L_lib_1932_aux.part2_circuit hn hdh rank
    (fun i => (hval.1 i).1) (fun i => (hval.1 i).2.2) hval.2.1 hW_bound her
  exact ⟨C, ⟨hC1, hC2, hC3⟩, hC4, hCsz⟩
