import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1591

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover Finset

private instance : DecidableEq GateOp
  | .and, .and => isTrue rfl
  | .or, .or => isTrue rfl
  | .not, .not => isTrue rfl
  | .maj, .maj => isTrue rfl
  | .mod m1, .mod m2 =>
    if h : m1 = m2 then isTrue (h ▸ rfl) else isFalse (fun heq => h (GateOp.mod.inj heq))
  | .and, .or | .and, .not | .and, .mod _ | .and, .maj
  | .or, .and | .or, .not | .or, .mod _ | .or, .maj
  | .not, .and | .not, .or | .not, .mod _ | .not, .maj
  | .mod _, .and | .mod _, .or | .mod _, .not | .mod _, .maj
  | .maj, .and | .maj, .or | .maj, .not | .maj, .mod _ => isFalse (fun h => GateOp.noConfusion h)

section Basics

private def oneVec (n : Nat) : Fin n → Bool := fun _ => true
private def zeroVec (n : Nat) : Fin n → Bool := fun _ => false

private def inpList {n : Nat} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ [false, true]

private lemma inpList_length {n : Nat} (x : Fin n → Bool) :
    (inpList x).length = n + 2 := by
  simp [inpList]

private def val {n : Nat} (C : Circuit) (w : Nat) (x : Fin n → Bool) : Bool :=
  (C.wires (inpList x)).getD w false

private lemma foldl_wires_len (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_wires_prefix (gs1 gs2 : List Gate) (x : List Bool) (j : Nat)
    (hj : j < x.length + gs1.length) :
    ((gs1 ++ gs2).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD j false =
    (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD j false := by
  rw [List.foldl_append]
  generalize h1 : gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x = w1
  have hw1 : j < w1.length := by rw [← h1, foldl_wires_len]; exact hj
  clear h1 hj gs1
  induction gs2 generalizing w1 with
  | nil => rfl
  | cons g gs2 ih =>
    simp only [List.foldl_cons]
    have hw2 : j < (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hw2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw1]

private lemma foldl_wires_last (gs : List Gate) (g : Gate) (x : List Bool) :
    ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
      (x.length + gs.length) false =
    g.op.eval (g.inputs.map fun i =>
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD i false) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize h1 : gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x = w1
  have hlen : w1.length = x.length + gs.length := by rw [← h1, foldl_wires_len]
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private lemma val_lt_n2 {n : Nat} (C : Circuit) (w : Nat) (hw : w < n + 2) (x : Fin n → Bool) :
    val C w x = (inpList x).getD w false := by
  unfold val Circuit.wires
  have h := foldl_wires_prefix [] C.gates (inpList x) w (by rw [inpList_length, List.length_nil, Nat.add_zero]; exact hw)
  simpa using h

private lemma val_var {n : Nat} (C : Circuit) (i : Fin n) (x : Fin n → Bool) :
    val C i.val x = x i := by
  rw [val_lt_n2 C i.val (by omega) x]
  unfold inpList
  have hlt : i.val < (List.ofFn x).length := by simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn, Fin.eta]

private lemma val_false {n : Nat} (C : Circuit) (x : Fin n → Bool) :
    val C n x = false := by
  rw [val_lt_n2 C n (by omega) x]
  unfold inpList
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (List.ofFn x).length ≤ n),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma val_true {n : Nat} (C : Circuit) (x : Fin n → Bool) :
    val C (n + 1) x = true := by
  rw [val_lt_n2 C (n + 1) (by omega) x]
  unfold inpList
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (List.ofFn x).length ≤ n + 1),
    hlen, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

private lemma val_gate {n : Nat} (C : Circuit) (hrb : ReadsBack (n + 2) C) (j : Nat) (hj : j < C.gates.length)
    (x : Fin n → Bool) :
    val C (n + 2 + j) x = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C i x) := by
  unfold val Circuit.wires
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]]) ++ C.gates.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
  have htake_len : (C.gates.take j).length = j := List.length_take_of_le (le_of_lt hj)
  have hgat : gateAt C j = C.gates[j] := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have h1 : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (inpList x)).getD
      (n + 2 + j) false =
      ((C.gates.take j ++ [C.gates[j]]).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (inpList x)).getD (n + 2 + j) false := by
    conv_lhs => rw [hsplit]
    exact foldl_wires_prefix (C.gates.take j ++ [C.gates[j]]) (C.gates.drop (j + 1)) (inpList x) (n + 2 + j)
      (by rw [inpList_length, List.length_append, htake_len, List.length_singleton]; omega)
  rw [h1]
  have hidx : n + 2 + j = (inpList x).length + (C.gates.take j).length := by
    rw [inpList_length, htake_len]
  rw [hidx, foldl_wires_last, hgat]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < n + 2 + j := hrb j hj i (by rw [hgat]; exact hi)
  have hsplit2 : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  conv_rhs => rw [hsplit2]
  exact (foldl_wires_prefix (C.gates.take j) (C.gates.drop j) (inpList x) i
    (by rw [inpList_length, htake_len]; exact hi_lt)).symm

private lemma all_ofFn_eq_true_iff {n : Nat} (x : Fin n → Bool) :
    (List.ofFn x).all id = true ↔ ∀ i : Fin n, x i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact h i

private lemma gateOp_eval_and_or_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {xs ys : List Bool} (h : ∀ i, xs.getD i false ≤ ys.getD i false) (hlen : xs.length = ys.length) :
    op.eval xs ≤ op.eval ys := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro hall b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hxi : i < xs.length := by omega
    have hx := hall xs[i] (List.getElem_mem hxi)
    have hle := h i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi, List.getElem?_eq_getElem hi,
      Option.getD_some] at hle
    exact Bool.le_iff_imp.mp hle hx
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have hyi : i < ys.length := by omega
    have hle := h i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hyi,
      Option.getD_some, hbi] at hle
    exact ⟨ys[i], List.getElem_mem hyi, Bool.le_iff_imp.mp hle rfl⟩

private lemma val_mono_below {n : Nat} (C : Circuit) (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (k : Nat) (hnoNot : ∀ j < k, j < C.gates.length → (gateAt C j).op ≠ GateOp.not)
    {x y : Fin n → Bool} (hxy : ∀ i : Fin n, x i ≤ y i) :
    ∀ w < n + 2 + k, w < n + 2 + C.gates.length → val C w x ≤ val C w y := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hwk hwc
    by_cases h1 : w < n
    · rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var, val_var]
      exact hxy ⟨w, h1⟩
    · by_cases h2 : w = n
      · subst h2; rw [val_false, val_false]
      · by_cases h3 : w = n + 1
        · subst h3; rw [val_true, val_true]
        · have hj : w - (n + 2) < C.gates.length := by omega
          have hjk : w - (n + 2) < k := by omega
          have hw_eq : w = n + 2 + (w - (n + 2)) := by omega
          rw [hw_eq, val_gate C hrb _ hj x, val_gate C hrb _ hj y]
          have hmem : gateAt C (w - (n + 2)) ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact List.getElem_mem hj
          have hop_all := (hf2 _ hmem).1
          have hne := hnoNot _ hjk hj
          have hop : (gateAt C (w - (n + 2))).op = GateOp.and ∨ (gateAt C (w - (n + 2))).op = GateOp.or := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_all
            rcases hop_all with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hne h)
          apply gateOp_eval_and_or_mono hop
          · intro idx
            by_cases hidx : idx < (gateAt C (w - (n + 2))).inputs.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
              have hu_lt : (gateAt C (w - (n + 2))).inputs[idx] < w := by
                have := hrb (w - (n + 2)) hj _ (List.getElem_mem hidx)
                omega
              exact ih _ hu_lt (by omega) (by omega)
            · have hge : (gateAt C (w - (n + 2))).inputs.length ≤ idx := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_none hge, Option.map_none, Option.getD_none]
              exact le_rfl
          · simp

private def Budget (n : Nat) (g : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (n + 2) C ∧ C.size ≤ s ∧
    ∃ f t : Fin (n + 2 + C.size), ∀ x : Fin n → Bool,
      val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x

private lemma cert_props {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    1 ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧
    (∀ S : Finset (Fin n), (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false) → c ≤ S.card) := by
  dsimp only
  set P : Set Nat := {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  have hmem_n : n ∈ P := by
    refine ⟨Finset.univ, by simp, fun x hx => ?_⟩
    have hx0 : x = zeroVec n := by
      funext i; exact hx i (mem_univ i)
    rw [hx0]; exact h0
  have hne : P.Nonempty := ⟨n, hmem_n⟩
  have hnot0 : 0 ∉ P := by
    rintro ⟨S, hSc, hS⟩
    have hSe : S = ∅ := card_eq_zero.mp hSc
    obtain ⟨x, hx⟩ := h1
    have hf := hS x (fun i hi => by rw [hSe] at hi; exact False.elim (notMem_empty i hi))
    rw [hx] at hf
    exact Bool.noConfusion hf
  have hc_mem : sInf P ∈ P := Nat.sInf_mem hne
  have hc_ge1 : 1 ≤ sInf P := by
    by_contra hlt
    have hc0 : sInf P = 0 := by omega
    rw [hc0] at hc_mem
    exact hnot0 hc_mem
  have hc_le_n : sInf P ≤ n := Nat.sInf_le hmem_n
  refine ⟨by omega, hc_ge1, hc_le_n, fun S hS => Nat.sInf_le ⟨S, rfl, hS⟩⟩

end Basics

section DeleteGate

private def remap (k u w : Nat) : Nat :=
  if w = k then u else if k < w then w - 1 else w

private lemma remap_lt {k u m w : Nat} (hu : u < k) (hk : k < m) (hw : w < m) :
    remap k u w < m - 1 := by
  unfold remap
  split_ifs <;> omega

private def delGates (k u j : Nat) (gs : List Gate) : List Gate :=
  gs.take j ++ (gs.drop (j + 1)).map (fun g => ⟨g.op, g.inputs.map (remap k u)⟩)

private lemma delGates_length {k u j : Nat} {gs : List Gate} (hj : j < gs.length) :
    (delGates k u j gs).length = gs.length - 1 := by
  unfold delGates
  rw [List.length_append, List.length_take_of_le (le_of_lt hj), List.length_map, List.length_drop]
  omega

private lemma delGates_fanInTwo {k u j : Nat} {C : Circuit} (hf2 : FanInTwo C) :
    FanInTwo ⟨delGates k u j C.gates, 0⟩ := by
  intro g hg
  unfold delGates at hg
  rw [List.mem_append] at hg
  rcases hg with h1 | h2
  · exact hf2 g (List.mem_of_mem_take h1)
  · rw [List.mem_map] at h2
    obtain ⟨g0, hg0, rfl⟩ := h2
    have h := hf2 g0 (List.mem_of_mem_drop hg0)
    exact ⟨h.1, by simp [h.2]⟩

private lemma delGates_getElem_lt {k u j m : Nat} {gs : List Gate} (hj : j < gs.length) (hm : m < j) :
    gateAt ⟨delGates k u j gs, 0⟩ m = gateAt ⟨gs, 0⟩ m := by
  have hm1 : m < (delGates k u j gs).length := by rw [delGates_length hj]; omega
  have hm2 : m < gs.length := by omega
  change (delGates k u j gs).getD m ⟨GateOp.or, []⟩ = gs.getD m ⟨GateOp.or, []⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2, Option.getD_some, Option.getD_some]
  simp only [delGates]
  have hlt : m < (gs.take j).length := by rw [List.length_take_of_le (le_of_lt hj)]; exact hm
  rw [List.getElem_append_left hlt, List.getElem_take]

private lemma delGates_getElem_ge {k u j m : Nat} {gs : List Gate} (hj : j < gs.length)
    (hm : j ≤ m) (hmlt : m < gs.length - 1) :
    gateAt ⟨delGates k u j gs, 0⟩ m =
      ⟨(gateAt ⟨gs, 0⟩ (m + 1)).op, (gateAt ⟨gs, 0⟩ (m + 1)).inputs.map (remap k u)⟩ := by
  have hm1 : m < (delGates k u j gs).length := by rw [delGates_length hj]; exact hmlt
  have hm2 : m + 1 < gs.length := by omega
  change (delGates k u j gs).getD m ⟨GateOp.or, []⟩ =
    ⟨(gs.getD (m + 1) ⟨GateOp.or, []⟩).op, (gs.getD (m + 1) ⟨GateOp.or, []⟩).inputs.map (remap k u)⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2, Option.getD_some, Option.getD_some]
  simp only [delGates]
  have hlen : (gs.take j).length = j := List.length_take_of_le (le_of_lt hj)
  have hge : (gs.take j).length ≤ m := by omega
  rw [List.getElem_append_right hge, List.getElem_map, List.getElem_drop]
  have hget : gs[j + 1 + (m - (gs.take j).length)]'(by omega) = gs[m + 1]'hm2 := by
    congr 1; omega
  rw [hget]

private lemma delGates_readsBack {n u j : Nat} {C : Circuit} (hrb : ReadsBack (n + 2) C)
    (hj : j < C.gates.length) (hu : u < n + 2 + j) :
    ReadsBack (n + 2) ⟨delGates (n + 2 + j) u j C.gates, 0⟩ := by
  intro m hm i hi
  have hmlt : m < C.gates.length - 1 := by
    rw [← delGates_length (k := n + 2 + j) (u := u) hj]
    exact hm
  by_cases hmj : m < j
  · rw [delGates_getElem_lt hj hmj] at hi
    exact hrb m (by omega) i hi
  · rw [delGates_getElem_ge hj (by omega) hmlt] at hi
    simp only [List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    have hi0_lt : i0 < n + 2 + (m + 1) := hrb (m + 1) (by omega) i0 hi0
    unfold remap
    split_ifs <;> omega

private lemma delGates_val {n u j : Nat} {C : Circuit} (hrb : ReadsBack (n + 2) C)
    (hj : j < C.gates.length) (hu : u < n + 2 + j)
    (hred : (∀ x : Fin n → Bool, val C (n + 2 + j) x = val C u x) ∨
      (∀ m < C.gates.length, n + 2 + j ∉ (gateAt C m).inputs))
    (x : Fin n → Bool) :
    let C' : Circuit := ⟨delGates (n + 2 + j) u j C.gates, 0⟩
    ∀ w < n + 2 + C.gates.length,
      (w ≠ n + 2 + j ∨ ∀ y : Fin n → Bool, val C (n + 2 + j) y = val C u y) →
      val C' (remap (n + 2 + j) u w) x = val C w x := by
  dsimp only
  set C' : Circuit := ⟨delGates (n + 2 + j) u j C.gates, 0⟩
  have hrb' : ReadsBack (n + 2) C' := delGates_readsBack hrb hj hu
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hok
    by_cases hw_lt : w < n + 2
    · have hrm : remap (n + 2 + j) u w = w := by unfold remap; split_ifs <;> omega
      rw [hrm, val_lt_n2 C' w hw_lt x, val_lt_n2 C w hw_lt x]
    · by_cases hw_ltj : w < n + 2 + j
      · have hrm : remap (n + 2 + j) u w = w := by unfold remap; split_ifs <;> omega
        rw [hrm]
        set m := w - (n + 2)
        have hm_eq : w = n + 2 + m := by omega
        have hmj : m < j := by omega
        have hm_len : m < C.gates.length := by omega
        have hm_len' : m < C'.gates.length := by
          change m < (delGates (n + 2 + j) u j C.gates).length
          rw [delGates_length hj]; omega
        rw [hm_eq, val_gate C' hrb' m hm_len' x, val_gate C hrb m hm_len x]
        have hgat : gateAt C' m = gateAt C m := delGates_getElem_lt hj hmj
        rw [hgat]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hi_lt : i < n + 2 + m := hrb m hm_len i hi
        have hrm_i : remap (n + 2 + j) u i = i := by unfold remap; split_ifs <;> omega
        conv_lhs => rw [← hrm_i]
        exact ih i (by omega) (by omega) (Or.inl (by omega))
      · by_cases hw_eq : w = n + 2 + j
        · subst hw_eq
          have heq_val : ∀ y : Fin n → Bool, val C (n + 2 + j) y = val C u y := by
            rcases hok with hne | heq
            · exact False.elim (hne rfl)
            · exact heq
          have hrm : remap (n + 2 + j) u (n + 2 + j) = u := by unfold remap; simp
          have hrm_u : remap (n + 2 + j) u u = u := by unfold remap; split_ifs <;> omega
          rw [hrm, heq_val x]
          conv_lhs => rw [← hrm_u]
          exact ih u hu (by omega) (Or.inl (by omega))
        · have hw_gt : n + 2 + j < w := by omega
          have hrm : remap (n + 2 + j) u w = w - 1 := by unfold remap; split_ifs <;> omega
          rw [hrm]
          set m := w - 1 - (n + 2)
          have hm_eq1 : w - 1 = n + 2 + m := by omega
          have hm_eq2 : w = n + 2 + (m + 1) := by omega
          have hmj : j ≤ m := by omega
          have hmlt : m < C.gates.length - 1 := by omega
          have hm_len' : m < C'.gates.length := by
            change m < (delGates (n + 2 + j) u j C.gates).length
            rw [delGates_length hj]; exact hmlt
          rw [hm_eq1, val_gate C' hrb' m hm_len' x, hm_eq2, val_gate C hrb (m + 1) (by omega) x]
          have hgat : gateAt C' m =
              ⟨(gateAt C (m + 1)).op, (gateAt C (m + 1)).inputs.map (remap (n + 2 + j) u)⟩ :=
            delGates_getElem_ge hj hmj hmlt
          rw [hgat, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i hi
          have hi_lt : i < n + 2 + (m + 1) := hrb (m + 1) (by omega) i hi
          have hi_ok : i ≠ n + 2 + j ∨ ∀ y : Fin n → Bool, val C (n + 2 + j) y = val C u y := by
            rcases hred with heq | hunused
            · exact Or.inr heq
            · exact Or.inl (fun h => hunused (m + 1) (by omega) (h ▸ hi))
          exact ih i (by omega) (by omega) hi_ok

private lemma budget_of_redundant {n : Nat} {g : (Fin n → Bool) → Bool}
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x)
    (j : Nat) (hj : j < C.gates.length) (u : Nat) (hu : u < n + 2 + j)
    (hred : ∀ x : Fin n → Bool, val C (n + 2 + j) x = val C u x) :
    Budget n g (C.size - 1) := by
  let C' : Circuit := ⟨delGates (n + 2 + j) u j C.gates, 0⟩
  have hsz : C'.size = C.size - 1 := delGates_length hj
  have hlt_f : remap (n + 2 + j) u f.val < n + 2 + C'.size := by
    rw [hsz]
    have h1 := remap_lt hu (m := n + 2 + C.gates.length) (by omega) f.isLt
    change remap (n + 2 + j) u f.val < n + 2 + (C.gates.length - 1)
    omega
  have hlt_t : remap (n + 2 + j) u t.val < n + 2 + C'.size := by
    rw [hsz]
    have h1 := remap_lt hu (m := n + 2 + C.gates.length) (by omega) t.isLt
    change remap (n + 2 + j) u t.val < n + 2 + (C.gates.length - 1)
    omega
  refine ⟨C', delGates_fanInTwo hf2, delGates_readsBack hrb hj hu, le_of_eq hsz,
    ⟨remap (n + 2 + j) u f.val, hlt_f⟩, ⟨remap (n + 2 + j) u t.val, hlt_t⟩, fun x => ?_⟩
  have hf := delGates_val hrb hj hu (Or.inl hred) x f.val f.isLt (Or.inr hred)
  have ht := delGates_val hrb hj hu (Or.inl hred) x t.val t.isLt (Or.inr hred)
  exact ⟨hf.trans (hft x).1, ht.trans (hft x).2⟩

private lemma budget_of_unused {n : Nat} {g : (Fin n → Bool) → Bool}
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x)
    (j : Nat) (hj : j < C.gates.length)
    (hunused : ∀ m < C.gates.length, n + 2 + j ∉ (gateAt C m).inputs)
    (hfne : f.val ≠ n + 2 + j) (htne : t.val ≠ n + 2 + j) :
    Budget n g (C.size - 1) := by
  let C' : Circuit := ⟨delGates (n + 2 + j) n j C.gates, 0⟩
  have hu : n < n + 2 + j := by omega
  have hsz : C'.size = C.size - 1 := delGates_length hj
  have hlt_f : remap (n + 2 + j) n f.val < n + 2 + C'.size := by
    rw [hsz]
    have h1 := remap_lt hu (m := n + 2 + C.gates.length) (by omega) f.isLt
    change remap (n + 2 + j) n f.val < n + 2 + (C.gates.length - 1)
    omega
  have hlt_t : remap (n + 2 + j) n t.val < n + 2 + C'.size := by
    rw [hsz]
    have h1 := remap_lt hu (m := n + 2 + C.gates.length) (by omega) t.isLt
    change remap (n + 2 + j) n t.val < n + 2 + (C.gates.length - 1)
    omega
  refine ⟨C', delGates_fanInTwo hf2, delGates_readsBack hrb hj hu, le_of_eq hsz,
    ⟨remap (n + 2 + j) n f.val, hlt_f⟩, ⟨remap (n + 2 + j) n t.val, hlt_t⟩, fun x => ?_⟩
  have hf := delGates_val hrb hj hu (Or.inr hunused) x f.val f.isLt (Or.inl hfne)
  have ht := delGates_val hrb hj hu (Or.inr hunused) x t.val t.isLt (Or.inl htne)
  exact ⟨hf.trans (hft x).1, ht.trans (hft x).2⟩

end DeleteGate

section JointPotential

private def isEq {n : Nat} (C : Circuit) (w : Nat) : Bool :=
  decide (val C w (zeroVec n) = val C w (oneVec n))

private def phi {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) : Nat :=
  (W1.filter (fun w => isEq (n := n) C w = false)).card +
  (W0.filter (fun w => isEq (n := n) C w = false)).card +
  ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card

private lemma phi_insert_left {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) (a : Nat) :
    phi (n := n) C (insert a W1) W0 ≤ phi (n := n) C W1 W0 + 1 := by
  unfold phi
  cases ha : isEq (n := n) C a
  · have h1 : ((insert a W1).filter (fun w => isEq (n := n) C w = false)).card ≤
        (W1.filter (fun w => isEq (n := n) C w = false)).card + 1 := by
      rw [filter_insert, if_pos ha]
      exact card_insert_le _ _
    have h3 : ((insert a W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)) =
        ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)) := by
      rw [insert_union, filter_insert, if_neg (by simp [ha])]
    rw [h3]; omega
  · have h1 : ((insert a W1).filter (fun w => isEq (n := n) C w = false)) =
        (W1.filter (fun w => isEq (n := n) C w = false)) := by
      rw [filter_insert, if_neg (by simp [ha])]
    have h3 : ((insert a W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card ≤
        ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card + 1 := by
      rw [insert_union, filter_insert, if_pos ha]
      exact card_insert_le _ _
    rw [h1]; omega

private lemma phi_insert_right {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) (a : Nat) :
    phi (n := n) C W1 (insert a W0) ≤ phi (n := n) C W1 W0 + 1 := by
  unfold phi
  cases ha : isEq (n := n) C a
  · have h2 : ((insert a W0).filter (fun w => isEq (n := n) C w = false)).card ≤
        (W0.filter (fun w => isEq (n := n) C w = false)).card + 1 := by
      rw [filter_insert, if_pos ha]
      exact card_insert_le _ _
    have h3 : ((W1 ∪ insert a W0).filter (fun w => isEq (n := n) C w = true)) =
        ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)) := by
      rw [union_insert, filter_insert, if_neg (by simp [ha])]
    rw [h3]; omega
  · have h2 : ((insert a W0).filter (fun w => isEq (n := n) C w = false)) =
        (W0.filter (fun w => isEq (n := n) C w = false)) := by
      rw [filter_insert, if_neg (by simp [ha])]
    have h3 : ((W1 ∪ insert a W0).filter (fun w => isEq (n := n) C w = true)).card ≤
        ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card + 1 := by
      rw [union_insert, filter_insert, if_pos ha]
      exact card_insert_le _ _
    rw [h2]; omega

private lemma phi_insert_both_eq {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) (a : Nat)
    (ha : isEq (n := n) C a = true) :
    phi (n := n) C (insert a W1) (insert a W0) ≤ phi (n := n) C W1 W0 + 1 := by
  unfold phi
  have h1 : ((insert a W1).filter (fun w => isEq (n := n) C w = false)) =
      (W1.filter (fun w => isEq (n := n) C w = false)) := by
    rw [filter_insert, if_neg (by simp [ha])]
  have h2 : ((insert a W0).filter (fun w => isEq (n := n) C w = false)) =
      (W0.filter (fun w => isEq (n := n) C w = false)) := by
    rw [filter_insert, if_neg (by simp [ha])]
  have h3 : ((insert a W1 ∪ insert a W0).filter (fun w => isEq (n := n) C w = true)).card ≤
      ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card + 1 := by
    have hu : insert a W1 ∪ insert a W0 = insert a (W1 ∪ W0) := by ext x; simp
    rw [hu, filter_insert, if_pos ha]
    exact card_insert_le _ _
  rw [h1, h2]; omega

private lemma phi_erase_eq {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) (m : Nat)
    (hm : m ∈ W1 ∪ W0) (heq : isEq (n := n) C m = true) :
    phi (n := n) C (W1.erase m) (W0.erase m) + 1 = phi (n := n) C W1 W0 := by
  unfold phi
  have h1 : ((W1.erase m).filter (fun w => isEq (n := n) C w = false)) =
      (W1.filter (fun w => isEq (n := n) C w = false)) := by
    ext x; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hf⟩; exact ⟨hx, hf⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨fun h => by subst h; rw [heq] at hf; exact Bool.noConfusion hf, hx⟩, hf⟩
  have h2 : ((W0.erase m).filter (fun w => isEq (n := n) C w = false)) =
      (W0.filter (fun w => isEq (n := n) C w = false)) := by
    ext x; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hf⟩; exact ⟨hx, hf⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨fun h => by subst h; rw [heq] at hf; exact Bool.noConfusion hf, hx⟩, hf⟩
  have hu : W1.erase m ∪ W0.erase m = (W1 ∪ W0).erase m := by ext x; simp; tauto
  have h3 : (((W1 ∪ W0).erase m).filter (fun w => isEq (n := n) C w = true)).card + 1 =
      ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)).card := by
    rw [filter_erase]
    have hmem : m ∈ (W1 ∪ W0).filter (fun w => isEq (n := n) C w = true) :=
      mem_filter.mpr ⟨hm, heq⟩
    exact card_erase_add_one hmem
  rw [h1, h2, hu]; omega

private lemma phi_erase_ne {n : Nat} (C : Circuit) (W1 W0 : Finset Nat) (m : Nat)
    (hne : isEq (n := n) C m = false) :
    phi (n := n) C (W1.erase m) (W0.erase m) + (if m ∈ W1 then 1 else 0) + (if m ∈ W0 then 1 else 0) =
      phi (n := n) C W1 W0 := by
  unfold phi
  have h1 : ((W1.erase m).filter (fun w => isEq (n := n) C w = false)).card + (if m ∈ W1 then 1 else 0) =
      (W1.filter (fun w => isEq (n := n) C w = false)).card := by
    rw [filter_erase]
    by_cases hm : m ∈ W1
    · rw [if_pos hm]; exact card_erase_add_one (mem_filter.mpr ⟨hm, hne⟩)
    · rw [if_neg hm, Nat.add_zero, erase_eq_of_notMem (fun h => hm (mem_filter.mp h).1)]
  have h2 : ((W0.erase m).filter (fun w => isEq (n := n) C w = false)).card + (if m ∈ W0 then 1 else 0) =
      (W0.filter (fun w => isEq (n := n) C w = false)).card := by
    rw [filter_erase]
    by_cases hm : m ∈ W0
    · rw [if_pos hm]; exact card_erase_add_one (mem_filter.mpr ⟨hm, hne⟩)
    · rw [if_neg hm, Nat.add_zero, erase_eq_of_notMem (fun h => hm (mem_filter.mp h).1)]
  have hu : W1.erase m ∪ W0.erase m = (W1 ∪ W0).erase m := by ext x; simp; tauto
  have h3 : (((W1 ∪ W0).erase m).filter (fun w => isEq (n := n) C w = true)) =
      ((W1 ∪ W0).filter (fun w => isEq (n := n) C w = true)) := by
    ext x; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, ht⟩; exact ⟨hx, ht⟩
    · rintro ⟨hx, ht⟩; exact ⟨⟨fun h => by subst h; rw [hne] at ht; exact Bool.noConfusion ht, hx⟩, ht⟩
  rw [hu, h3]; omega

private def binGatesBelow (C : Circuit) (k : Nat) : Finset Nat :=
  (Finset.range k).filter (fun j => j < C.gates.length ∧
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or))

private lemma gate_witness_list {n : Nat} (C : Circuit) (hrb : ReadsBack (n + 2) C)
    (j : Nat) (hj : j < C.gates.length) (x0 : Fin n → Bool)
    (hop : (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or ∨ (gateAt C j).op = GateOp.not)
    (hlen : (gateAt C j).inputs.length ≤ 2) :
    ∃ L : List Nat, (∀ a ∈ L, a ∈ (gateAt C j).inputs) ∧
      (∀ x : Fin n → Bool, (∀ a ∈ L, val C a x = val C a x0) →
        val C (n + 2 + j) x = val C (n + 2 + j) x0) ∧
      ((gateAt C j).op = GateOp.not → L = (gateAt C j).inputs.take 1) ∧
      ((gateAt C j).op = GateOp.and → val C (n + 2 + j) x0 = false → L.length ≤ 1) ∧
      ((gateAt C j).op = GateOp.or → val C (n + 2 + j) x0 = true → L.length ≤ 1) ∧
      L.length ≤ 2 ∧
      ((gateAt C j).op = GateOp.and → val C (n + 2 + j) x0 = true → ∀ a ∈ L, val C a x0 = true) ∧
      ((gateAt C j).op = GateOp.or → val C (n + 2 + j) x0 = false → ∀ a ∈ L, val C a x0 = false) := by
  set g := gateAt C j
  have hv : ∀ x, val C (n + 2 + j) x = g.op.eval (g.inputs.map fun i => val C i x) :=
    fun x => val_gate C hrb j hj x
  rcases hop with hand | hor | hnot
  · cases hval0 : val C (n + 2 + j) x0
    · have hf : g.op.eval (g.inputs.map fun i => val C i x0) = false := by rw [← hv x0]; exact hval0
      rw [hand] at hf
      simp only [GateOp.eval, List.all_eq_false, List.mem_map, id_eq] at hf
      obtain ⟨_, ⟨a, ha, rfl⟩, haf⟩ := hf
      refine ⟨[a], by simp [ha], fun x hx => ?_, by simp [hand], by simp, by simp [hand], by simp,
        by simp [hval0], by simp [hand]⟩
      rw [hv x, hand]
      simp only [GateOp.eval, List.all_eq_false, List.mem_map, id_eq]
      exact ⟨false, ⟨a, ha, by rw [hx a (by simp)]; exact Bool.eq_false_iff.mpr haf⟩, by simp⟩
    · have ht : g.op.eval (g.inputs.map fun i => val C i x0) = true := by rw [← hv x0]; exact hval0
      rw [hand] at ht
      simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at ht
      refine ⟨g.inputs, fun _ h => h, fun x hx => ?_, by simp [hand], by simp [hval0], by simp [hand], hlen,
        fun _ _ a ha => ht _ ⟨a, ha, rfl⟩, by simp [hand]⟩
      rw [hv x, hand]
      simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
      rintro _ ⟨a, ha, rfl⟩
      rw [hx a ha]
      exact ht _ ⟨a, ha, rfl⟩
  · cases hval0 : val C (n + 2 + j) x0
    · have hf : g.op.eval (g.inputs.map fun i => val C i x0) = false := by rw [← hv x0]; exact hval0
      rw [hor] at hf
      simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq] at hf
      refine ⟨g.inputs, fun _ h => h, fun x hx => ?_, by simp [hor], by simp [hor], by simp [hval0], hlen,
        by simp [hor], fun _ _ a ha => Bool.eq_false_iff.mpr (hf _ ⟨a, ha, rfl⟩)⟩
      rw [hv x, hor]
      simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq]
      rintro _ ⟨a, ha, rfl⟩
      rw [hx a ha]
      exact hf _ ⟨a, ha, rfl⟩
    · have ht : g.op.eval (g.inputs.map fun i => val C i x0) = true := by rw [← hv x0]; exact hval0
      rw [hor] at ht
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at ht
      obtain ⟨_, ⟨a, ha, rfl⟩, hat⟩ := ht
      refine ⟨[a], by simp [ha], fun x hx => ?_, by simp [hor], by simp [hor], by simp, by simp,
        by simp [hor], by simp [hval0]⟩
      rw [hv x, hor]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
      exact ⟨true, ⟨a, ha, by rw [hx a (by simp)]; exact hat⟩, rfl⟩
  · cases hgi : g.inputs with
    | nil =>
      refine ⟨[], by simp, fun x _ => by rw [hv x, hv x0, hnot, hgi]; rfl, by intro _; rfl, by simp [hnot],
        by simp [hnot], by simp, by simp [hnot], by simp [hnot]⟩
    | cons a rest =>
      refine ⟨[a], by simp [hgi], fun x hx => ?_, by intro _; rfl, by simp [hnot], by simp [hnot], by simp,
        by simp [hnot], by simp [hnot]⟩
      rw [hv x, hv x0, hnot, hgi]
      simp only [List.map_cons, GateOp.eval, List.headD_cons]
      rw [hx a (by simp)]

private lemma joint_potential_aux {n : Nat} (C : Circuit) (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C) :
    ∀ k : Nat, ∀ W1 W0 : Finset Nat,
      (∀ w ∈ W1 ∪ W0, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
      ∃ S1 S0 : Finset (Fin n),
        (∀ x : Fin n → Bool, (∀ i ∈ S1, x i = true) → ∀ w ∈ W1, val C w x = val C w (oneVec n)) ∧
        (∀ x : Fin n → Bool, (∀ i ∈ S0, x i = false) → ∀ w ∈ W0, val C w x = val C w (zeroVec n)) ∧
        S1.card + S0.card ≤ phi (n := n) C W1 W0 + (binGatesBelow C k).card := by
  intro k
  induction k with
  | zero =>
    intro W1 W0 hW
    let S1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ∈ W1)
    let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ∈ W0)
    refine ⟨S1, S0, ?_, ?_, ?_⟩
    · intro x hx w hw
      have hwlt : w < n + 2 := (hW w (mem_union_left W0 hw)).1
      by_cases h1 : w < n
      · have hi : (⟨w, h1⟩ : Fin n) ∈ S1 := mem_filter.mpr ⟨mem_univ _, hw⟩
        rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var, val_var, hx _ hi]
        rfl
      · by_cases h2 : w = n
        · subst h2; rw [val_false, val_false]
        · have h3 : w = n + 1 := by omega
          subst h3; rw [val_true, val_true]
    · intro x hx w hw
      have hwlt : w < n + 2 := (hW w (mem_union_right W1 hw)).1
      by_cases h1 : w < n
      · have hi : (⟨w, h1⟩ : Fin n) ∈ S0 := mem_filter.mpr ⟨mem_univ _, hw⟩
        rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var, val_var, hx _ hi]
        rfl
      · by_cases h2 : w = n
        · subst h2; rw [val_false, val_false]
        · have h3 : w = n + 1 := by omega
          subst h3; rw [val_true, val_true]
    · have hS1_le : S1.card ≤ (W1.filter (fun w => isEq (n := n) C w = false)).card := by
        have hsub : S1.image Fin.val ⊆ W1.filter (fun w => isEq (n := n) C w = false) := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
          refine mem_filter.mpr ⟨(mem_filter.mp hi).2, ?_⟩
          simp [isEq, val_var, zeroVec, oneVec]
        calc S1.card = (S1.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (W1.filter (fun w => isEq (n := n) C w = false)).card := card_le_card hsub
      have hS0_le : S0.card ≤ (W0.filter (fun w => isEq (n := n) C w = false)).card := by
        have hsub : S0.image Fin.val ⊆ W0.filter (fun w => isEq (n := n) C w = false) := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
          refine mem_filter.mpr ⟨(mem_filter.mp hi).2, ?_⟩
          simp [isEq, val_var, zeroVec, oneVec]
        calc S0.card = (S0.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (W0.filter (fun w => isEq (n := n) C w = false)).card := card_le_card hsub
      unfold phi
      omega
  | succ k ih =>
    intro W1 W0 hW
    set m := n + 2 + k
    by_cases hm : m ∈ W1 ∪ W0
    · have hk_lt : k < C.gates.length := by
        have := (hW m hm).2; omega
      have hmem_g : gateAt C k ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact List.getElem_mem hk_lt
      have hfg := hf2 _ hmem_g
      have hop : (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or ∨ (gateAt C k).op = GateOp.not := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hfg.1
      obtain ⟨L1, hL1_sub, hL1_snd, hL1_not, hL1_and0, hL1_or1, hL1_len, hL1_and1, hL1_or0⟩ :=
        gate_witness_list C hrb k hk_lt (oneVec n) hop hfg.2
      obtain ⟨L0, hL0_sub, hL0_snd, hL0_not, hL0_and0, hL0_or1, hL0_len, hL0_and1, hL0_or0⟩ :=
        gate_witness_list C hrb k hk_lt (zeroVec n) hop hfg.2
      let W1' : Finset Nat := if m ∈ W1 then W1.erase m ∪ L1.toFinset else W1.erase m
      let W0' : Finset Nat := if m ∈ W0 then W0.erase m ∪ L0.toFinset else W0.erase m
      have hW' : ∀ w ∈ W1' ∪ W0', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
        intro w hw
        rw [mem_union] at hw
        rcases hw with hw1 | hw0
        · dsimp only [W1'] at hw1
          split_ifs at hw1
          · rw [mem_union] at hw1
            rcases hw1 with h | h
            · have h1 := hW w (mem_union_left W0 (mem_of_mem_erase h))
              have hne : w ≠ m := (mem_erase.mp h).1
              omega
            · have h1 := hrb k hk_lt w (hL1_sub w (List.mem_toFinset.mp h))
              omega
          · have h1 := hW w (mem_union_left W0 (mem_of_mem_erase hw1))
            have hne : w ≠ m := (mem_erase.mp hw1).1
            omega
        · dsimp only [W0'] at hw0
          split_ifs at hw0
          · rw [mem_union] at hw0
            rcases hw0 with h | h
            · have h1 := hW w (mem_union_right W1 (mem_of_mem_erase h))
              have hne : w ≠ m := (mem_erase.mp h).1
              omega
            · have h1 := hrb k hk_lt w (hL0_sub w (List.mem_toFinset.mp h))
              omega
          · have h1 := hW w (mem_union_right W1 (mem_of_mem_erase hw0))
            have hne : w ≠ m := (mem_erase.mp hw0).1
            omega
      obtain ⟨S1, S0, hS1, hS0, hcard⟩ := ih W1' W0' hW'
      refine ⟨S1, S0, ?_, ?_, ?_⟩
      · intro x hx w hw
        by_cases hwm : w = m
        · subst hwm
          apply hL1_snd x
          intro a ha
          apply hS1 x hx a
          dsimp only [W1']
          rw [if_pos hw]
          exact mem_union_right _ (List.mem_toFinset.mpr ha)
        · apply hS1 x hx w
          dsimp only [W1']
          split_ifs
          · exact mem_union_left _ (mem_erase.mpr ⟨hwm, hw⟩)
          · exact mem_erase.mpr ⟨hwm, hw⟩
      · intro x hx w hw
        by_cases hwm : w = m
        · subst hwm
          apply hL0_snd x
          intro a ha
          apply hS0 x hx a
          dsimp only [W0']
          rw [if_pos hw]
          exact mem_union_right _ (List.mem_toFinset.mpr ha)
        · apply hS0 x hx w
          dsimp only [W0']
          split_ifs
          · exact mem_union_left _ (mem_erase.mpr ⟨hwm, hw⟩)
          · exact mem_erase.mpr ⟨hwm, hw⟩
      · have hphi_add_list_l : ∀ (A B : Finset Nat) (L : List Nat),
            phi (n := n) C (A ∪ L.toFinset) B ≤ phi (n := n) C A B + L.length := by
          intro A B L
          induction L generalizing A with
          | nil => simp
          | cons a rest ihl =>
            have hu : A ∪ (a :: rest).toFinset = (insert a A) ∪ rest.toFinset := by
              ext z; simp
            rw [hu, List.length_cons]
            have h1 := ihl (insert a A)
            have h2 := phi_insert_left (n := n) C A B a
            omega
        have hphi_add_list_r : ∀ (A B : Finset Nat) (L : List Nat),
            phi (n := n) C A (B ∪ L.toFinset) ≤ phi (n := n) C A B + L.length := by
          intro A B L
          induction L generalizing B with
          | nil => simp
          | cons a rest ihl =>
            have hu : B ∪ (a :: rest).toFinset = (insert a B) ∪ rest.toFinset := by
              ext z; simp
            rw [hu, List.length_cons]
            have h1 := ihl (insert a B)
            have h2 := phi_insert_right (n := n) C A B a
            omega
        have hphi_step : phi (n := n) C W1' W0' + (binGatesBelow C k).card ≤
            phi (n := n) C W1 W0 + (binGatesBelow C (k + 1)).card := by
          by_cases hnot : (gateAt C k).op = GateOp.not
          · have hbin_le : (binGatesBelow C k).card ≤ (binGatesBelow C (k + 1)).card := by
              apply card_le_card; intro j hj
              simp only [binGatesBelow, mem_filter, mem_range] at hj ⊢
              exact ⟨by omega, hj.2⟩
            have h1l : L1 = (gateAt C k).inputs.take 1 := hL1_not hnot
            have h0l : L0 = (gateAt C k).inputs.take 1 := hL0_not hnot
            cases hgi : (gateAt C k).inputs with
            | nil =>
              have hL1e : L1 = [] := by rw [h1l, hgi]; rfl
              have hL0e : L0 = [] := by rw [h0l, hgi]; rfl
              have hW1e : W1' = W1.erase m := by dsimp only [W1']; rw [hL1e]; split_ifs <;> simp
              have hW0e : W0' = W0.erase m := by dsimp only [W0']; rw [hL0e]; split_ifs <;> simp
              rw [hW1e, hW0e]
              cases hmeq : isEq (n := n) C m
              · have := phi_erase_ne (n := n) C W1 W0 m hmeq; omega
              · have := phi_erase_eq (n := n) C W1 W0 m hm hmeq; omega
            | cons a rest =>
              have hL1a : L1 = [a] := by rw [h1l, hgi]; rfl
              have hL0a : L0 = [a] := by rw [h0l, hgi]; rfl
              have hma_eq : isEq (n := n) C a = isEq (n := n) C m := by
                have hgv1 := val_gate C hrb k hk_lt (oneVec n)
                have hgv0 := val_gate C hrb k hk_lt (zeroVec n)
                rw [hnot, hgi] at hgv1 hgv0
                simp only [List.map_cons, GateOp.eval, List.headD_cons] at hgv1 hgv0
                simp only [isEq, m, hgv1, hgv0]
                cases val C a (zeroVec n) <;> cases val C a (oneVec n) <;> rfl
              have hW1a : W1' = if m ∈ W1 then insert a (W1.erase m) else W1.erase m := by
                dsimp only [W1']; rw [hL1a]; split_ifs <;> (ext z; simp [or_comm])
              have hW0a : W0' = if m ∈ W0 then insert a (W0.erase m) else W0.erase m := by
                dsimp only [W0']; rw [hL0a]; split_ifs <;> (ext z; simp [or_comm])
              rw [hW1a, hW0a]
              cases hmeq : isEq (n := n) C m
              · have her := phi_erase_ne (n := n) C W1 W0 m hmeq
                have h1 : phi (n := n) C (if m ∈ W1 then insert a (W1.erase m) else W1.erase m) (W0.erase m) ≤
                    phi (n := n) C (W1.erase m) (W0.erase m) + (if m ∈ W1 then 1 else 0) := by
                  split_ifs
                  · exact phi_insert_left (n := n) C (W1.erase m) (W0.erase m) a
                  · omega
                let A1 := if m ∈ W1 then insert a (W1.erase m) else W1.erase m
                have h2 : phi (n := n) C A1 (if m ∈ W0 then insert a (W0.erase m) else W0.erase m) ≤
                    phi (n := n) C A1 (W0.erase m) + (if m ∈ W0 then 1 else 0) := by
                  split_ifs
                  · exact phi_insert_right (n := n) C A1 (W0.erase m) a
                  · omega
                change phi (n := n) C A1 (W0.erase m) ≤ _ at h1
                have h3 : phi (n := n) C A1 (if m ∈ W0 then insert a (W0.erase m) else W0.erase m) ≤
                    phi (n := n) C W1 W0 := by omega
                exact Nat.add_le_add h3 hbin_le
              · have her := phi_erase_eq (n := n) C W1 W0 m hm hmeq
                have haeq : isEq (n := n) C a = true := hma_eq.trans hmeq
                split_ifs
                · have := phi_insert_both_eq (n := n) C (W1.erase m) (W0.erase m) a haeq; omega
                · have := phi_insert_left (n := n) C (W1.erase m) (W0.erase m) a; omega
                · have := phi_insert_right (n := n) C (W1.erase m) (W0.erase m) a; omega
                · omega
          · have hbin_eq : (binGatesBelow C k).card + 1 = (binGatesBelow C (k + 1)).card := by
              have hmem : k ∈ binGatesBelow C (k + 1) := by
                simp only [binGatesBelow, mem_filter, mem_range]
                refine ⟨by omega, hk_lt, ?_⟩
                rcases hop with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact False.elim (hnot h)
              have hkn : k ∉ binGatesBelow C k := by
                intro h; simp only [binGatesBelow, mem_filter, mem_range] at h; omega
              have hun : binGatesBelow C (k + 1) = insert k (binGatesBelow C k) := by
                ext j
                simp only [binGatesBelow, mem_filter, mem_range, mem_insert]
                constructor
                · rintro ⟨hlt, h2⟩
                  by_cases hjk : j = k
                  · exact Or.inl hjk
                  · exact Or.inr ⟨by omega, h2⟩
                · rintro (rfl | ⟨hlt, h2⟩)
                  · exact ⟨by omega, hk_lt, by rcases hop with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hnot h)⟩
                  · exact ⟨by omega, h2⟩
              rw [hun, card_insert_of_notMem hkn]
            have hphi_le : phi (n := n) C W1' W0' ≤ phi (n := n) C W1 W0 + 1 := by
              cases hmeq : isEq (n := n) C m
              · have her := phi_erase_ne (n := n) C W1 W0 m hmeq
                have hne_val : val C m (zeroVec n) ≠ val C m (oneVec n) := by
                  simp [isEq] at hmeq; exact hmeq
                have hsum_len : (if m ∈ W1 then L1.length else 0) + (if m ∈ W0 then L0.length else 0) ≤
                    (if m ∈ W1 then 1 else 0) + (if m ∈ W0 then 1 else 0) + 1 := by
                  rcases hop with hand | hor | hnot'
                  · cases hv1 : val C m (oneVec n)
                    · have h1 := hL1_and0 hand hv1
                      split_ifs <;> omega
                    · have hv0 : val C m (zeroVec n) = false := by
                        cases hv0' : val C m (zeroVec n)
                        · rfl
                        · exfalso; exact hne_val (hv0'.trans hv1.symm)
                      have h0 := hL0_and0 hand hv0
                      split_ifs <;> omega
                  · cases hv1 : val C m (oneVec n)
                    · have hv0 : val C m (zeroVec n) = true := by
                        cases hv0' : val C m (zeroVec n)
                        · exfalso; exact hne_val (hv0'.trans hv1.symm)
                        · rfl
                      have h0 := hL0_or1 hor hv0
                      split_ifs <;> omega
                    · have h1 := hL1_or1 hor hv1
                      split_ifs <;> omega
                  · exact False.elim (hnot hnot')
                have hstep1 : phi (n := n) C W1' (W0.erase m) ≤
                    phi (n := n) C (W1.erase m) (W0.erase m) + (if m ∈ W1 then L1.length else 0) := by
                  dsimp only [W1']
                  split_ifs
                  · exact hphi_add_list_l (W1.erase m) (W0.erase m) L1
                  · omega
                have hstep2 : phi (n := n) C W1' W0' ≤
                    phi (n := n) C W1' (W0.erase m) + (if m ∈ W0 then L0.length else 0) := by
                  dsimp only [W0']
                  split_ifs
                  · exact hphi_add_list_r W1' (W0.erase m) L0
                  · omega
                omega
              · have her := phi_erase_eq (n := n) C W1 W0 m hm hmeq
                have heq_val : val C m (zeroVec n) = val C m (oneVec n) := by
                  simp [isEq] at hmeq; exact hmeq
                rcases hop with hand | hor | hnot'
                · cases hv1 : val C m (oneVec n)
                  · have hv0 : val C m (zeroVec n) = false := heq_val.trans hv1
                    have h1 := hL1_and0 hand hv1
                    have h0 := hL0_and0 hand hv0
                    have hstep1 : phi (n := n) C W1' (W0.erase m) ≤
                        phi (n := n) C (W1.erase m) (W0.erase m) + 1 := by
                      dsimp only [W1']
                      split_ifs
                      · have := hphi_add_list_l (W1.erase m) (W0.erase m) L1; omega
                      · omega
                    have hstep2 : phi (n := n) C W1' W0' ≤ phi (n := n) C W1' (W0.erase m) + 1 := by
                      dsimp only [W0']
                      split_ifs
                      · have := hphi_add_list_r W1' (W0.erase m) L0; omega
                      · omega
                    omega
                  · have hv0 : val C m (zeroVec n) = true := heq_val.trans hv1
                    have h1_all : ∀ a ∈ L1, isEq (n := n) C a = true := by
                      intro a ha
                      have h1t := hL1_and1 hand hv1 a ha
                      have ha_in := hL1_sub a ha
                      have h0t : val C a (zeroVec n) = true := by
                        have hgv := val_gate C hrb k hk_lt (zeroVec n)
                        rw [hv0, hand] at hgv
                        simp only [GateOp.eval] at hgv
                        have hall := List.all_eq_true.mp hgv.symm
                        exact hall _ (List.mem_map.mpr ⟨a, ha_in, rfl⟩)
                      simp [isEq, h1t, h0t]
                    have h0_all : ∀ a ∈ L0, isEq (n := n) C a = true := by
                      intro a ha
                      have h0t := hL0_and1 hand hv0 a ha
                      have ha_in := hL0_sub a ha
                      have h1t : val C a (oneVec n) = true := by
                        have hgv := val_gate C hrb k hk_lt (oneVec n)
                        rw [hv1, hand] at hgv
                        simp only [GateOp.eval] at hgv
                        have hall := List.all_eq_true.mp hgv.symm
                        exact hall _ (List.mem_map.mpr ⟨a, ha_in, rfl⟩)
                      simp [isEq, h1t, h0t]
                    have hsub_u : (W1' ∪ W0').filter (fun w => isEq (n := n) C w = true) ⊆
                        ((W1.erase m ∪ W0.erase m).filter (fun w => isEq (n := n) C w = true)) ∪
                        (gateAt C k).inputs.toFinset := by
                      intro w hw
                      have ⟨hwu, hweq⟩ := mem_filter.mp hw
                      rw [mem_union] at hwu
                      rcases hwu with hw1 | hw0
                      · dsimp only [W1'] at hw1
                        split_ifs at hw1
                        · rcases mem_union.mp hw1 with h | h
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ h, hweq⟩)
                          · exact mem_union_right _ (List.mem_toFinset.mpr (hL1_sub w (List.mem_toFinset.mp h)))
                        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hw1, hweq⟩)
                      · dsimp only [W0'] at hw0
                        split_ifs at hw0
                        · rcases mem_union.mp hw0 with h | h
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ h, hweq⟩)
                          · exact mem_union_right _ (List.mem_toFinset.mpr (hL0_sub w (List.mem_toFinset.mp h)))
                        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hw0, hweq⟩)
                    have hW1_f : W1'.filter (fun w => isEq (n := n) C w = false) =
                        (W1.erase m).filter (fun w => isEq (n := n) C w = false) := by
                      ext w; dsimp only [W1']; split_ifs
                      · simp only [mem_filter, mem_union]
                        constructor
                        · rintro ⟨h | h, hf⟩
                          · exact ⟨h, hf⟩
                          · exfalso; have := h1_all w (List.mem_toFinset.mp h); rw [this] at hf; exact Bool.noConfusion hf
                        · rintro ⟨h, hf⟩; exact ⟨Or.inl h, hf⟩
                      · rfl
                    have hW0_f : W0'.filter (fun w => isEq (n := n) C w = false) =
                        (W0.erase m).filter (fun w => isEq (n := n) C w = false) := by
                      ext w; dsimp only [W0']; split_ifs
                      · simp only [mem_filter, mem_union]
                        constructor
                        · rintro ⟨h | h, hf⟩
                          · exact ⟨h, hf⟩
                          · exfalso; have := h0_all w (List.mem_toFinset.mp h); rw [this] at hf; exact Bool.noConfusion hf
                        · rintro ⟨h, hf⟩; exact ⟨Or.inl h, hf⟩
                      · rfl
                    have hcard_in : (gateAt C k).inputs.toFinset.card ≤ 2 :=
                      le_trans (List.toFinset_card_le _) hfg.2
                    have hcard3 := le_trans (card_le_card hsub_u) (card_union_le _ _)
                    unfold phi at her ⊢
                    rw [hW1_f, hW0_f]
                    omega
                · cases hv1 : val C m (oneVec n)
                  · have hv0 : val C m (zeroVec n) = false := heq_val.trans hv1
                    have h1_all : ∀ a ∈ L1, isEq (n := n) C a = true := by
                      intro a ha
                      have h1f := hL1_or0 hor hv1 a ha
                      have ha_in := hL1_sub a ha
                      have h0f : val C a (zeroVec n) = false := by
                        have hgv := val_gate C hrb k hk_lt (zeroVec n)
                        rw [hv0, hor] at hgv
                        simp only [GateOp.eval] at hgv
                        have hall := List.any_eq_false.mp hgv.symm
                        exact Bool.eq_false_iff.mpr (hall _ (List.mem_map.mpr ⟨a, ha_in, rfl⟩))
                      simp [isEq, h1f, h0f]
                    have h0_all : ∀ a ∈ L0, isEq (n := n) C a = true := by
                      intro a ha
                      have h0f := hL0_or0 hor hv0 a ha
                      have ha_in := hL0_sub a ha
                      have h1f : val C a (oneVec n) = false := by
                        have hgv := val_gate C hrb k hk_lt (oneVec n)
                        rw [hv1, hor] at hgv
                        simp only [GateOp.eval] at hgv
                        have hall := List.any_eq_false.mp hgv.symm
                        exact Bool.eq_false_iff.mpr (hall _ (List.mem_map.mpr ⟨a, ha_in, rfl⟩))
                      simp [isEq, h1f, h0f]
                    have hsub_u : (W1' ∪ W0').filter (fun w => isEq (n := n) C w = true) ⊆
                        ((W1.erase m ∪ W0.erase m).filter (fun w => isEq (n := n) C w = true)) ∪
                        (gateAt C k).inputs.toFinset := by
                      intro w hw
                      have ⟨hwu, hweq⟩ := mem_filter.mp hw
                      rw [mem_union] at hwu
                      rcases hwu with hw1 | hw0
                      · dsimp only [W1'] at hw1
                        split_ifs at hw1
                        · rcases mem_union.mp hw1 with h | h
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ h, hweq⟩)
                          · exact mem_union_right _ (List.mem_toFinset.mpr (hL1_sub w (List.mem_toFinset.mp h)))
                        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hw1, hweq⟩)
                      · dsimp only [W0'] at hw0
                        split_ifs at hw0
                        · rcases mem_union.mp hw0 with h | h
                          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ h, hweq⟩)
                          · exact mem_union_right _ (List.mem_toFinset.mpr (hL0_sub w (List.mem_toFinset.mp h)))
                        · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hw0, hweq⟩)
                    have hW1_f : W1'.filter (fun w => isEq (n := n) C w = false) =
                        (W1.erase m).filter (fun w => isEq (n := n) C w = false) := by
                      ext w; dsimp only [W1']; split_ifs
                      · simp only [mem_filter, mem_union]
                        constructor
                        · rintro ⟨h | h, hf⟩
                          · exact ⟨h, hf⟩
                          · exfalso; have := h1_all w (List.mem_toFinset.mp h); rw [this] at hf; exact Bool.noConfusion hf
                        · rintro ⟨h, hf⟩; exact ⟨Or.inl h, hf⟩
                      · rfl
                    have hW0_f : W0'.filter (fun w => isEq (n := n) C w = false) =
                        (W0.erase m).filter (fun w => isEq (n := n) C w = false) := by
                      ext w; dsimp only [W0']; split_ifs
                      · simp only [mem_filter, mem_union]
                        constructor
                        · rintro ⟨h | h, hf⟩
                          · exact ⟨h, hf⟩
                          · exfalso; have := h0_all w (List.mem_toFinset.mp h); rw [this] at hf; exact Bool.noConfusion hf
                        · rintro ⟨h, hf⟩; exact ⟨Or.inl h, hf⟩
                      · rfl
                    have hcard_in : (gateAt C k).inputs.toFinset.card ≤ 2 :=
                      le_trans (List.toFinset_card_le _) hfg.2
                    have hcard3 := le_trans (card_le_card hsub_u) (card_union_le _ _)
                    unfold phi at her ⊢
                    rw [hW1_f, hW0_f]
                    omega
                  · have hv0 : val C m (zeroVec n) = true := heq_val.trans hv1
                    have h1 := hL1_or1 hor hv1
                    have h0 := hL0_or1 hor hv0
                    have hstep1 : phi (n := n) C W1' (W0.erase m) ≤
                        phi (n := n) C (W1.erase m) (W0.erase m) + 1 := by
                      dsimp only [W1']
                      split_ifs
                      · have := hphi_add_list_l (W1.erase m) (W0.erase m) L1; omega
                      · omega
                    have hstep2 : phi (n := n) C W1' W0' ≤ phi (n := n) C W1' (W0.erase m) + 1 := by
                      dsimp only [W0']
                      split_ifs
                      · have := hphi_add_list_r W1' (W0.erase m) L0; omega
                      · omega
                    omega
                · exact False.elim (hnot hnot')
            omega
        omega
    · have hW' : ∀ w ∈ W1 ∪ W0, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
        intro w hw
        have h1 := hW w hw
        have hne : w ≠ m := fun h => hm (h ▸ hw)
        omega
      obtain ⟨S1, S0, hS1, hS0, hcard⟩ := ih W1 W0 hW'
      have hbin_le : (binGatesBelow C k).card ≤ (binGatesBelow C (k + 1)).card := by
        apply card_le_card; intro j hj
        simp only [binGatesBelow, mem_filter, mem_range] at hj ⊢
        exact ⟨by omega, hj.2⟩
      exact ⟨S1, S0, hS1, hS0, by omega⟩

private lemma binary_gate_lb {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true)
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    n + c - 2 ≤ (binGatesBelow C C.gates.length).card := by
  dsimp only
  obtain ⟨hn1, hc1, _, hc_lb⟩ := cert_props h0 h1
  obtain ⟨S1, S0, hS1, hS0, hcard⟩ := joint_potential_aux C hf2 hrb C.gates.length {f.val} {t.val} (by
    intro w hw
    simp only [mem_union, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨f.isLt, f.isLt⟩
    · exact ⟨t.isLt, t.isLt⟩)
  have hS1_univ : S1 = Finset.univ := by
    ext i
    simp only [mem_univ, iff_true]
    by_contra hi
    let x : Fin n → Bool := fun j => if j = i then false else true
    have hxS1 : ∀ j ∈ S1, x j = true := fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [x, hne]
    have hfeq := hS1 x hxS1 f.val (mem_singleton_self _)
    rw [(hft x).1, (hft (oneVec n)).1] at hfeq
    have h1t : (List.ofFn (oneVec n)).all id = true :=
      (all_ofFn_eq_true_iff _).mpr (fun _ => rfl)
    rw [h1t, all_ofFn_eq_true_iff] at hfeq
    have hxi := hfeq i
    simp [x] at hxi
  have hS1_card : S1.card = n := by rw [hS1_univ, card_univ, Fintype.card_fin]
  have hS0_card : sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} ≤ S0.card := by
    apply hc_lb S0
    intro x hx
    have hteq := hS0 x hx t.val (mem_singleton_self _)
    rw [(hft x).2, (hft (zeroVec n)).2, h0] at hteq
    exact hteq
  have hphi_le : phi (n := n) C {f.val} {t.val} ≤ 2 := by
    unfold phi
    have hf_ne : isEq (n := n) C f.val = false := by
      have hf0 : val C f.val (zeroVec n) = false := by
        rw [(hft (zeroVec n)).1]
        have hnot : ¬ (List.ofFn (zeroVec n)).all id = true := by
          rw [all_ofFn_eq_true_iff]
          intro hall
          have := hall ⟨0, by omega⟩
          exact Bool.noConfusion this
        exact Bool.eq_false_iff.mpr hnot
      have hf1 : val C f.val (oneVec n) = true := by
        rw [(hft (oneVec n)).1, all_ofFn_eq_true_iff]
        intro _; rfl
      simp [isEq, hf0, hf1]
    have h1 : (({f.val} : Finset Nat).filter (fun w => isEq (n := n) C w = false)).card ≤ 1 :=
      le_trans (card_filter_le _ _) (by simp)
    cases ht_eq : isEq (n := n) C t.val
    · have h2 : (({t.val} : Finset Nat).filter (fun w => isEq (n := n) C w = false)).card ≤ 1 :=
        le_trans (card_filter_le _ _) (by simp)
      have h3 : ((({f.val} : Finset Nat) ∪ {t.val}).filter (fun w => isEq (n := n) C w = true)) = ∅ := by
        ext w; simp only [mem_filter, mem_union, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) heq
        · rw [hf_ne] at heq; exact Bool.noConfusion heq
        · rw [ht_eq] at heq; exact Bool.noConfusion heq
      rw [h3, card_empty]; omega
    · have h2 : (({t.val} : Finset Nat).filter (fun w => isEq (n := n) C w = false)) = ∅ := by
        ext w; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro rfl hf; rw [ht_eq] at hf; exact Bool.noConfusion hf
      have h3 : ((({f.val} : Finset Nat) ∪ {t.val}).filter (fun w => isEq (n := n) C w = true)).card ≤ 1 := by
        have hsub : (({f.val} : Finset Nat) ∪ {t.val}).filter (fun w => isEq (n := n) C w = true) ⊆ {t.val} := by
          intro w hw
          have ⟨hu, heq⟩ := mem_filter.mp hw
          rcases mem_union.mp hu with h | h
          · rw [mem_singleton.mp h, hf_ne] at heq; exact False.elim (Bool.noConfusion heq)
          · exact h
        exact le_trans (card_le_card hsub) (by simp)
      rw [h2, card_empty]; omega
  omega

end JointPotential

section CaseOneNot

private def andTrueBelow {n : Nat} (C : Circuit) (k : Nat) : Finset Nat :=
  (Finset.range k).filter (fun j => j < C.gates.length ∧
    (gateAt C j).op = GateOp.and ∧ val C (n + 2 + j) (oneVec n) = true)

private def orFalseBelow {n : Nat} (C : Circuit) (k : Nat) : Finset Nat :=
  (Finset.range k).filter (fun j => j < C.gates.length ∧
    (gateAt C j).op = GateOp.or ∧ val C (n + 2 + j) (zeroVec n) = false)

private lemma single_one_lb_aux {n : Nat} (C : Circuit) (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (hnot1 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (oneVec n) = false) :
    ∀ k : Nat, ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (oneVec n) = true) →
      ∃ S : Finset (Fin n),
        (∀ x : Fin n → Bool, (∀ i ∈ S, x i = true) → ∀ w ∈ W, val C w x = true) ∧
        S.card ≤ W.card + (andTrueBelow (n := n) C k).card := by
  intro k
  induction k with
  | zero =>
    intro W hW
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ∈ W)
    refine ⟨S, ?_, ?_⟩
    · intro x hx w hw
      have ⟨hwlt, _, hw1⟩ := hW w hw
      by_cases h1 : w < n
      · have hi : (⟨w, h1⟩ : Fin n) ∈ S := mem_filter.mpr ⟨mem_univ _, hw⟩
        rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var, hx _ hi]
      · by_cases h2 : w = n
        · subst h2; rw [val_false] at hw1; exact False.elim (Bool.noConfusion hw1)
        · have h3 : w = n + 1 := by omega
          subst h3; exact val_true C x
    · have hsub : S.image Fin.val ⊆ W := fun w hw => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw; exact (mem_filter.mp hi).2
      have h1 : S.card ≤ W.card := by
        calc S.card = (S.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ W.card := card_le_card hsub
      omega
  | succ k ih =>
    intro W hW
    set m := n + 2 + k
    by_cases hm : m ∈ W
    · have ⟨_, hk_c, hm1⟩ := hW m hm
      have hk_lt : k < C.gates.length := by omega
      have hmem_g : gateAt C k ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact List.getElem_mem hk_lt
      have hfg := hf2 _ hmem_g
      have hop : (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
        have h := hfg.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; have := hnot1 k hk_lt h; rw [hm1] at this; exact Bool.noConfusion this
      rcases hop with hand | hor
      · have hin_t : ∀ a ∈ (gateAt C k).inputs, val C a (oneVec n) = true := by
          have hgv := val_gate C hrb k hk_lt (oneVec n)
          rw [hm1, hand] at hgv
          simp only [GateOp.eval] at hgv
          intro a ha
          exact List.all_eq_true.mp hgv.symm _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
        let W' := W.erase m ∪ (gateAt C k).inputs.toFinset
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (oneVec n) = true := by
          intro w hw
          rcases mem_union.mp hw with h | h
          · have h1 := hW w (mem_of_mem_erase h)
            have hne := (mem_erase.mp h).1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
          · have ha := List.mem_toFinset.mp h
            have hlt := hrb k hk_lt w ha
            exact ⟨hlt, by omega, hin_t w ha⟩
        obtain ⟨S, hS, hcard⟩ := ih W' hW'
        refine ⟨S, ?_, ?_⟩
        · intro x hx w hw
          by_cases hwm : w = m
          · subst hwm
            rw [val_gate C hrb k hk_lt x, hand]
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
            rintro _ ⟨a, ha, rfl⟩
            exact hS x hx a (mem_union_right _ (List.mem_toFinset.mpr ha))
          · exact hS x hx w (mem_union_left _ (mem_erase.mpr ⟨hwm, hw⟩))
        · have hW'c : W'.card + 1 ≤ W.card + 2 := by
            have h1 := card_union_le (W.erase m) (gateAt C k).inputs.toFinset
            have h2 := card_erase_add_one hm
            have h3 : (gateAt C k).inputs.toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hfg.2
            dsimp only [W']
            omega
          have hand_eq : (andTrueBelow (n := n) C k).card + 1 = (andTrueBelow (n := n) C (k + 1)).card := by
            have hkn : k ∉ andTrueBelow (n := n) C k := by
              intro h; simp only [andTrueBelow, mem_filter, mem_range] at h; omega
            have hun : andTrueBelow (n := n) C (k + 1) = insert k (andTrueBelow (n := n) C k) := by
              ext j; simp only [andTrueBelow, mem_filter, mem_range, mem_insert]
              constructor
              · rintro ⟨hlt, h2⟩
                by_cases hjk : j = k
                · exact Or.inl hjk
                · exact Or.inr ⟨by omega, h2⟩
              · rintro (rfl | ⟨hlt, h2⟩)
                · exact ⟨by omega, hk_lt, hand, hm1⟩
                · exact ⟨by omega, h2⟩
            rw [hun, card_insert_of_notMem hkn]
          omega
      · have hex_a : ∃ a ∈ (gateAt C k).inputs, val C a (oneVec n) = true := by
          have hgv := val_gate C hrb k hk_lt (oneVec n)
          rw [hm1, hor] at hgv
          simp only [GateOp.eval] at hgv
          obtain ⟨_, hm_map, rfl⟩ := List.any_eq_true.mp hgv.symm
          obtain ⟨a, ha, hval⟩ := List.mem_map.mp hm_map
          exact ⟨a, ha, hval⟩
        obtain ⟨a, ha, ha1⟩ := hex_a
        let W' := insert a (W.erase m)
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (oneVec n) = true := by
          intro w hw
          rcases mem_insert.mp hw with rfl | h
          · have hlt := hrb k hk_lt w ha
            exact ⟨hlt, by omega, ha1⟩
          · have h1 := hW w (mem_of_mem_erase h)
            have hne := (mem_erase.mp h).1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
        obtain ⟨S, hS, hcard⟩ := ih W' hW'
        refine ⟨S, ?_, ?_⟩
        · intro x hx w hw
          by_cases hwm : w = m
          · subst hwm
            rw [val_gate C hrb k hk_lt x, hor]
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
            exact ⟨true, ⟨a, ha, hS x hx a (mem_insert_self a _)⟩, rfl⟩
          · exact hS x hx w (mem_insert_of_mem (mem_erase.mpr ⟨hwm, hw⟩))
        · have hW'c : W'.card ≤ W.card := by
            have h1 := card_insert_le a (W.erase m)
            have h2 := card_erase_add_one hm
            dsimp only [W']
            omega
          have hand_le : (andTrueBelow (n := n) C k).card ≤ (andTrueBelow (n := n) C (k + 1)).card := by
            apply card_le_card; intro j hj
            simp only [andTrueBelow, mem_filter, mem_range] at hj ⊢
            exact ⟨by omega, hj.2⟩
          omega
    · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (oneVec n) = true := by
        intro w hw
        have h1 := hW w hw
        have hne : w ≠ m := fun h => hm (h ▸ hw)
        exact ⟨by omega, h1.2.1, h1.2.2⟩
      obtain ⟨S, hS, hcard⟩ := ih W hW'
      have hand_le : (andTrueBelow (n := n) C k).card ≤ (andTrueBelow (n := n) C (k + 1)).card := by
        apply card_le_card; intro j hj
        simp only [andTrueBelow, mem_filter, mem_range] at hj ⊢
        exact ⟨by omega, hj.2⟩
      exact ⟨S, hS, by omega⟩

private lemma single_zero_lb_aux {n : Nat} (C : Circuit) (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (hnot0 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (zeroVec n) = true) :
    ∀ k : Nat, ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (zeroVec n) = false) →
      ∃ S : Finset (Fin n),
        (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → ∀ w ∈ W, val C w x = false) ∧
        S.card ≤ W.card + (orFalseBelow (n := n) C k).card := by
  intro k
  induction k with
  | zero =>
    intro W hW
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ∈ W)
    refine ⟨S, ?_, ?_⟩
    · intro x hx w hw
      have ⟨hwlt, _, hw0⟩ := hW w hw
      by_cases h1 : w < n
      · have hi : (⟨w, h1⟩ : Fin n) ∈ S := mem_filter.mpr ⟨mem_univ _, hw⟩
        rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var, hx _ hi]
      · by_cases h2 : w = n
        · subst h2; exact val_false C x
        · have h3 : w = n + 1 := by omega
          subst h3; rw [val_true] at hw0; exact False.elim (Bool.noConfusion hw0)
    · have hsub : S.image Fin.val ⊆ W := fun w hw => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw; exact (mem_filter.mp hi).2
      have h1 : S.card ≤ W.card := by
        calc S.card = (S.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ W.card := card_le_card hsub
      omega
  | succ k ih =>
    intro W hW
    set m := n + 2 + k
    by_cases hm : m ∈ W
    · have ⟨_, hk_c, hm0⟩ := hW m hm
      have hk_lt : k < C.gates.length := by omega
      have hmem_g : gateAt C k ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact List.getElem_mem hk_lt
      have hfg := hf2 _ hmem_g
      have hop : (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
        have h := hfg.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; have := hnot0 k hk_lt h; rw [hm0] at this; exact Bool.noConfusion this
      rcases hop with hand | hor
      · have hex_a : ∃ a ∈ (gateAt C k).inputs, val C a (zeroVec n) = false := by
          have hgv := val_gate C hrb k hk_lt (zeroVec n)
          rw [hm0, hand] at hgv
          simp only [GateOp.eval] at hgv
          obtain ⟨_, hm_map, hf⟩ := List.all_eq_false.mp hgv.symm
          obtain ⟨a, ha, hval⟩ := List.mem_map.mp hm_map
          exact ⟨a, ha, by rw [hval]; exact Bool.eq_false_iff.mpr hf⟩
        obtain ⟨a, ha, ha0⟩ := hex_a
        let W' := insert a (W.erase m)
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (zeroVec n) = false := by
          intro w hw
          rcases mem_insert.mp hw with rfl | h
          · have hlt := hrb k hk_lt w ha
            exact ⟨hlt, by omega, ha0⟩
          · have h1 := hW w (mem_of_mem_erase h)
            have hne := (mem_erase.mp h).1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
        obtain ⟨S, hS, hcard⟩ := ih W' hW'
        refine ⟨S, ?_, ?_⟩
        · intro x hx w hw
          by_cases hwm : w = m
          · subst hwm
            rw [val_gate C hrb k hk_lt x, hand]
            simp only [GateOp.eval, List.all_eq_false, List.mem_map, id_eq]
            exact ⟨false, ⟨a, ha, hS x hx a (mem_insert_self a _)⟩, by simp⟩
          · exact hS x hx w (mem_insert_of_mem (mem_erase.mpr ⟨hwm, hw⟩))
        · have hW'c : W'.card ≤ W.card := by
            have h1 := card_insert_le a (W.erase m)
            have h2 := card_erase_add_one hm
            dsimp only [W']
            omega
          have hor_le : (orFalseBelow (n := n) C k).card ≤ (orFalseBelow (n := n) C (k + 1)).card := by
            apply card_le_card; intro j hj
            simp only [orFalseBelow, mem_filter, mem_range] at hj ⊢
            exact ⟨by omega, hj.2⟩
          omega
      · have hin_f : ∀ a ∈ (gateAt C k).inputs, val C a (zeroVec n) = false := by
          have hgv := val_gate C hrb k hk_lt (zeroVec n)
          rw [hm0, hor] at hgv
          simp only [GateOp.eval] at hgv
          intro a ha
          exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hgv.symm _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        let W' := W.erase m ∪ (gateAt C k).inputs.toFinset
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (zeroVec n) = false := by
          intro w hw
          rcases mem_union.mp hw with h | h
          · have h1 := hW w (mem_of_mem_erase h)
            have hne := (mem_erase.mp h).1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
          · have ha := List.mem_toFinset.mp h
            have hlt := hrb k hk_lt w ha
            exact ⟨hlt, by omega, hin_f w ha⟩
        obtain ⟨S, hS, hcard⟩ := ih W' hW'
        refine ⟨S, ?_, ?_⟩
        · intro x hx w hw
          by_cases hwm : w = m
          · subst hwm
            rw [val_gate C hrb k hk_lt x, hor]
            simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq]
            rintro _ ⟨a, ha, rfl⟩
            rw [hS x hx a (mem_union_right _ (List.mem_toFinset.mpr ha))]
            simp
          · exact hS x hx w (mem_union_left _ (mem_erase.mpr ⟨hwm, hw⟩))
        · have hW'c : W'.card + 1 ≤ W.card + 2 := by
            have h1 := card_union_le (W.erase m) (gateAt C k).inputs.toFinset
            have h2 := card_erase_add_one hm
            have h3 : (gateAt C k).inputs.toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hfg.2
            dsimp only [W']
            omega
          have hor_eq : (orFalseBelow (n := n) C k).card + 1 = (orFalseBelow (n := n) C (k + 1)).card := by
            have hkn : k ∉ orFalseBelow (n := n) C k := by
              intro h; simp only [orFalseBelow, mem_filter, mem_range] at h; omega
            have hun : orFalseBelow (n := n) C (k + 1) = insert k (orFalseBelow (n := n) C k) := by
              ext j; simp only [orFalseBelow, mem_filter, mem_range, mem_insert]
              constructor
              · rintro ⟨hlt, h2⟩
                by_cases hjk : j = k
                · exact Or.inl hjk
                · exact Or.inr ⟨by omega, h2⟩
              · rintro (rfl | ⟨hlt, h2⟩)
                · exact ⟨by omega, hk_lt, hor, hm0⟩
                · exact ⟨by omega, h2⟩
            rw [hun, card_insert_of_notMem hkn]
          omega
    · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length ∧ val C w (zeroVec n) = false := by
        intro w hw
        have h1 := hW w hw
        have hne : w ≠ m := fun h => hm (h ▸ hw)
        exact ⟨by omega, h1.2.1, h1.2.2⟩
      obtain ⟨S, hS, hcard⟩ := ih W hW'
      have hor_le : (orFalseBelow (n := n) C k).card ≤ (orFalseBelow (n := n) C (k + 1)).card := by
        apply card_le_card; intro j hj
        simp only [orFalseBelow, mem_filter, mem_range] at hj ⊢
        exact ⟨by omega, hj.2⟩
      exact ⟨S, hS, by omega⟩

private lemma andTrue_lb {n : Nat} {g : (Fin n → Bool) → Bool}
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (hnot1 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (oneVec n) = false)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x) :
    n - 1 ≤ (andTrueBelow (n := n) C C.gates.length).card := by
  have hf1 : val C f.val (oneVec n) = true := by
    rw [(hft (oneVec n)).1, all_ofFn_eq_true_iff]; intro _; rfl
  obtain ⟨S, hS, hcard⟩ := single_one_lb_aux C hf2 hrb hnot1 C.gates.length {f.val} (by
    intro w hw; rw [mem_singleton.mp hw]; exact ⟨f.isLt, f.isLt, hf1⟩)
  have hSu : S = Finset.univ := by
    ext i; simp only [mem_univ, iff_true]; by_contra hi
    let x : Fin n → Bool := fun j => if j = i then false else true
    have hx : ∀ j ∈ S, x j = true := fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [x, hne]
    have ht := hS x hx f.val (mem_singleton_self _)
    rw [(hft x).1, all_ofFn_eq_true_iff] at ht
    have := ht i; simp [x] at this
  rw [hSu, card_univ, Fintype.card_fin, card_singleton] at hcard
  omega

private lemma orFalse_lb {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true)
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (hnot0 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (zeroVec n) = true)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    c - 1 ≤ (orFalseBelow (n := n) C C.gates.length).card := by
  dsimp only
  obtain ⟨_, _, _, hc_lb⟩ := cert_props h0 h1
  have ht0 : val C t.val (zeroVec n) = false := by rw [(hft (zeroVec n)).2, h0]
  obtain ⟨S, hS, hcard⟩ := single_zero_lb_aux C hf2 hrb hnot0 C.gates.length {t.val} (by
    intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt, ht0⟩)
  have hSc : sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} ≤ S.card := by
    apply hc_lb S
    intro x hx
    rw [← (hft x).2]
    exact hS x hx t.val (mem_singleton_self _)
  rw [card_singleton] at hcard
  omega

private lemma budget_of_has_not {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true)
    {C : Circuit} (hf2 : FanInTwo C) (hrb : ReadsBack (n + 2) C)
    (hsz : C.size ≤ n + sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} - 1)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x)
    (j0 : Nat) (hj0 : j0 < C.gates.length) (hnot_j0 : (gateAt C j0).op = GateOp.not) :
    Budget n g (n + sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} - 2) := by
  set c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  obtain ⟨hn1, hc1, _, _⟩ := cert_props h0 h1
  have hbin := binary_gate_lb h0 h1 hf2 hrb f t hft
  have hnot_set : ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)).card ≤ 1 := by
    have hdisj : Disjoint (binGatesBelow C C.gates.length)
        ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)) := by
      rw [disjoint_left]; intro j hj1 hj2
      have h1 := (mem_filter.mp hj1).2.2
      have h2 := (mem_filter.mp hj2).2
      rcases h1 with h | h <;> rw [h] at h2 <;> exact GateOp.noConfusion h2
    have hsub : binGatesBelow C C.gates.length ∪
        ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)) ⊆
        Finset.range C.gates.length := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_range] at hle
    change C.gates.length ≤ n + c - 1 at hsz
    omega
  have huniq_not : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → j = j0 := by
    intro j hj hnj
    by_contra hne
    have hsub : ({j, j0} : Finset Nat) ⊆
        (Finset.range C.gates.length).filter (fun k => (gateAt C k).op = GateOp.not) := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk2
      · exact mem_filter.mpr ⟨mem_range.mpr hj, hnj⟩
      · rw [mem_singleton.mp hk2]; exact mem_filter.mpr ⟨mem_range.mpr hj0, hnot_j0⟩
    have h2 := card_le_card hsub
    rw [card_pair hne] at h2
    omega
  have hsz_eq : C.size = n + c - 1 := by
    have hnot_ge1 : 1 ≤ ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)).card :=
      Finset.one_le_card.mpr ⟨j0, mem_filter.mpr ⟨mem_range.mpr hj0, hnot_j0⟩⟩
    have hdisj : Disjoint (binGatesBelow C C.gates.length)
        ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)) := by
      rw [disjoint_left]; intro j hj1 hj2
      have h1 := (mem_filter.mp hj1).2.2; have h2 := (mem_filter.mp hj2).2
      rcases h1 with h | h <;> rw [h] at h2 <;> exact GateOp.noConfusion h2
    have hsub : binGatesBelow C C.gates.length ∪
        ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.not)) ⊆
        Finset.range C.gates.length := by
      intro j hj; rcases mem_union.mp hj with h | h <;> exact (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_range] at hle
    change C.gates.length = n + c - 1
    change C.gates.length ≤ n + c - 1 at hsz
    omega
  have hsub_sz : C.size - 1 = n + c - 2 := by omega
  have hnoNot_below : ∀ j < j0, j < C.gates.length → (gateAt C j).op ≠ GateOp.not := by
    intro j hjj0 hj hnj
    have := huniq_not j hj hnj; omega
  have hanti_j0 : ∀ x y : Fin n → Bool, (∀ i, x i ≤ y i) →
      val C (n + 2 + j0) y ≤ val C (n + 2 + j0) x := by
    intro x y hxy
    rw [val_gate C hrb j0 hj0 x, val_gate C hrb j0 hj0 y, hnot_j0]
    cases hgi : (gateAt C j0).inputs with
    | nil => simp [GateOp.eval]
    | cons a rest =>
      simp only [List.map_cons, GateOp.eval, List.headD_cons]
      have ha_lt : a < n + 2 + j0 := hrb j0 hj0 a (by rw [hgi]; exact List.mem_cons_self)
      have hmono := val_mono_below C hf2 hrb j0 hnoNot_below hxy a ha_lt (by omega)
      cases hax : val C a x <;> cases hay : val C a y <;> simp_all
  by_cases hv0 : val C (n + 2 + j0) (zeroVec n) = false
  · have hconst : ∀ x : Fin n → Bool, val C (n + 2 + j0) x = val C n x := by
      intro x
      rw [val_false]
      have hle := hanti_j0 (zeroVec n) x (fun i => by simp [zeroVec])
      rw [hv0] at hle
      cases hx : val C (n + 2 + j0) x
      · rfl
      · rw [hx] at hle; exact False.elim (Bool.noConfusion (hle rfl))
    have hb := budget_of_redundant hf2 hrb f t hft j0 hj0 n (by omega) hconst
    rwa [hsub_sz] at hb
  · have hv0t : val C (n + 2 + j0) (zeroVec n) = true := by
      cases h : val C (n + 2 + j0) (zeroVec n)
      · exact False.elim (hv0 h)
      · rfl
    by_cases hv1 : val C (n + 2 + j0) (oneVec n) = true
    · have hconst : ∀ x : Fin n → Bool, val C (n + 2 + j0) x = val C (n + 1) x := by
        intro x
        rw [val_true]
        have hle := hanti_j0 x (oneVec n) (fun i => by simp [oneVec])
        rw [hv1] at hle
        exact hle rfl
      have hb := budget_of_redundant hf2 hrb f t hft j0 hj0 (n + 1) (by omega) hconst
      rwa [hsub_sz] at hb
    · have hv1f : val C (n + 2 + j0) (oneVec n) = false := by
        cases h : val C (n + 2 + j0) (oneVec n)
        · rfl
        · exact False.elim (hv1 h)
      have hnot1 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (oneVec n) = false := by
        intro j hj hnj; rw [huniq_not j hj hnj]; exact hv1f
      have hnot0 : ∀ j < C.gates.length, (gateAt C j).op = GateOp.not → val C (n + 2 + j) (zeroVec n) = true := by
        intro j hj hnj; rw [huniq_not j hj hnj]; exact hv0t
      have hAT := andTrue_lb hf2 hrb hnot1 f t hft
      have hOF := orFalse_lb h0 h1 hf2 hrb hnot0 f t hft
      have hdisj_ao : Disjoint (andTrueBelow (n := n) C C.gates.length) (orFalseBelow (n := n) C C.gates.length) := by
        rw [disjoint_left]; intro j hj1 hj2
        have h1 := (mem_filter.mp hj1).2.2.1; have h2 := (mem_filter.mp hj2).2.2.1
        rw [h1] at h2; exact GateOp.noConfusion h2
      have hsub_bin : andTrueBelow (n := n) C C.gates.length ∪ orFalseBelow (n := n) C C.gates.length ⊆
          binGatesBelow C C.gates.length := by
        intro j hj
        rcases mem_union.mp hj with h | h
        · have ⟨hr, hlt, hop, _⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hr, hlt, Or.inl hop⟩
        · have ⟨hr, hlt, hop, _⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hr, hlt, Or.inr hop⟩
      have hbin_eq : (binGatesBelow C C.gates.length).card = n + c - 2 := by
        have hdisj2 : Disjoint (binGatesBelow C C.gates.length) ({j0} : Finset Nat) := by
          rw [disjoint_right]; intro j hj hbin
          rw [mem_singleton.mp hj] at hbin
          rcases (mem_filter.mp hbin).2.2 with h | h <;> rw [hnot_j0] at h <;> exact GateOp.noConfusion h
        have hsub2 : binGatesBelow C C.gates.length ∪ {j0} ⊆ Finset.range C.gates.length := by
          intro j hj; rcases mem_union.mp hj with h | h
          · exact (mem_filter.mp h).1
          · rw [mem_singleton.mp h]; exact mem_range.mpr hj0
        have hle := card_le_card hsub2
        rw [card_union_of_disjoint hdisj2, card_singleton, card_range] at hle
        change C.gates.length = n + c - 1 at hsz_eq
        omega
      have heq_set : andTrueBelow (n := n) C C.gates.length ∪ orFalseBelow (n := n) C C.gates.length =
          binGatesBelow C C.gates.length := by
        apply eq_of_subset_of_card_le hsub_bin
        rw [card_union_of_disjoint hdisj_ao, hbin_eq]
        omega
      have hunused : ∀ m < C.gates.length, n + 2 + j0 ∉ (gateAt C m).inputs := by
        intro m hm hmem_in
        have hm_g : gateAt C m ∈ C.gates := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
          exact List.getElem_mem hm
        have hop := (hf2 _ hm_g).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with hand | hor | hnotm
        · have hm_bin : m ∈ binGatesBelow C C.gates.length :=
            mem_filter.mpr ⟨mem_range.mpr hm, hm, Or.inl hand⟩
          rw [← heq_set, mem_union] at hm_bin
          rcases hm_bin with hATm | hOFm
          · have hm1 : val C (n + 2 + m) (oneVec n) = true := (mem_filter.mp hATm).2.2.2
            rw [val_gate C hrb m hm (oneVec n), hand] at hm1
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hm1
            have := hm1 _ ⟨n + 2 + j0, hmem_in, rfl⟩
            rw [hv1f] at this; exact Bool.noConfusion this
          · have := (mem_filter.mp hOFm).2.2.1; rw [hand] at this; exact GateOp.noConfusion this
        · have hm_bin : m ∈ binGatesBelow C C.gates.length :=
            mem_filter.mpr ⟨mem_range.mpr hm, hm, Or.inr hor⟩
          rw [← heq_set, mem_union] at hm_bin
          rcases hm_bin with hATm | hOFm
          · have := (mem_filter.mp hATm).2.2.1; rw [hor] at this; exact GateOp.noConfusion this
          · have hm0 : val C (n + 2 + m) (zeroVec n) = false := (mem_filter.mp hOFm).2.2.2
            rw [val_gate C hrb m hm (zeroVec n), hor] at hm0
            simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq] at hm0
            have := hm0 _ ⟨n + 2 + j0, hmem_in, rfl⟩
            rw [hv0t] at this; exact this rfl
        · have heq := huniq_not m hm hnotm
          subst heq
          have := hrb m hm _ hmem_in
          omega
      have hfne : f.val ≠ n + 2 + j0 := by
        intro heq
        have hf1 : val C f.val (oneVec n) = true := by
          rw [(hft (oneVec n)).1, all_ofFn_eq_true_iff]; intro _; rfl
        rw [heq, hv1f] at hf1; exact Bool.noConfusion hf1
      have htne : t.val ≠ n + 2 + j0 := by
        intro heq
        have ht0 : val C t.val (zeroVec n) = false := by rw [(hft (zeroVec n)).2, h0]
        rw [heq, hv0t] at ht0; exact Bool.noConfusion ht0
      have hb := budget_of_unused hf2 hrb f t hft j0 hj0 hunused hfne htne
      rwa [hsub_sz] at hb

end CaseOneNot

section BranchTree

private def IsReducedMono (n : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (n + 2) C ∧
  (∀ j < C.gates.length, (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
  (∀ j < C.gates.length, ∀ u < n + 2 + j, ∃ x : Fin n → Bool, val C (n + 2 + j) x ≠ val C u x)

private lemma reduced_gate_props {n : Nat} {C : Circuit} (hred : IsReducedMono n C)
    (j : Nat) (hj : j < C.gates.length) :
    let g := gateAt C j
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    g.inputs = [a, b] ∧ a ≠ b ∧ a < n + 2 + j ∧ b < n + 2 + j ∧
    a ≠ n ∧ a ≠ n + 1 ∧ b ≠ n ∧ b ≠ n + 1 ∧
    val C (n + 2 + j) (zeroVec n) = false ∧ val C (n + 2 + j) (oneVec n) = true := by
  dsimp only
  obtain ⟨hf2, hrb, hnoNot, hnr⟩ := hred
  set g := gateAt C j
  have hmem : g ∈ C.gates := by
    simp only [g, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hlen : g.inputs.length ≤ 2 := (hf2 g hmem).2
  have hop := hnoNot j hj
  have h2 : g.inputs.length = 2 := by
    cases hgi : g.inputs with
    | nil =>
      exfalso
      rcases hop with hand | hor
      · obtain ⟨x, hx⟩ := hnr j hj (n + 1) (by omega)
        apply hx; rw [val_gate C hrb j hj x, val_true, hand, hgi]; rfl
      · obtain ⟨x, hx⟩ := hnr j hj n (by omega)
        apply hx; rw [val_gate C hrb j hj x, val_false, hor, hgi]; rfl
    | cons a rest =>
      cases rest with
      | nil =>
        exfalso
        have ha_lt : a < n + 2 + j := hrb j hj a (by rw [hgi]; exact List.mem_cons_self)
        obtain ⟨x, hx⟩ := hnr j hj a ha_lt
        apply hx
        rw [val_gate C hrb j hj x, hgi]
        rcases hop with hand | hor
        · simp [hand, GateOp.eval]
        · simp [hor, GateOp.eval]
      | cons b rest2 =>
        cases rest2 with
        | nil => rfl
        | cons _ _ => rw [hgi] at hlen; simp at hlen
  obtain ⟨a, b, hab_eq⟩ : ∃ a b, g.inputs = [a, b] := by
    cases hgi : g.inputs with
    | nil => rw [hgi] at h2; simp at h2
    | cons a r1 =>
      cases r1 with
      | nil => rw [hgi] at h2; simp at h2
      | cons b r2 =>
        cases r2 with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => rw [hgi] at h2; simp at h2
  have ha_eq : g.inputs.getD 0 0 = a := by rw [hab_eq]; rfl
  have hb_eq : g.inputs.getD 1 0 = b := by rw [hab_eq]; rfl
  rw [ha_eq, hb_eq]
  have ha_lt : a < n + 2 + j := hrb j hj a (by rw [hab_eq]; simp)
  have hb_lt : b < n + 2 + j := hrb j hj b (by rw [hab_eq]; simp)
  have hne : a ≠ b := by
    intro h; subst h
    obtain ⟨x, hx⟩ := hnr j hj a ha_lt
    apply hx
    rw [val_gate C hrb j hj x, hab_eq]
    rcases hop with hand | hor
    · simp [hand, GateOp.eval]
    · simp [hor, GateOp.eval]
  have han : a ≠ n := by
    intro h
    rcases hop with hand | hor
    · obtain ⟨x, hx⟩ := hnr j hj n (by omega)
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hand]; simp [GateOp.eval, val_false]
    · obtain ⟨x, hx⟩ := hnr j hj b hb_lt
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hor]; simp [GateOp.eval, val_false]
  have han1 : a ≠ n + 1 := by
    intro h
    rcases hop with hand | hor
    · obtain ⟨x, hx⟩ := hnr j hj b hb_lt
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hand]; simp [GateOp.eval, val_true]
    · obtain ⟨x, hx⟩ := hnr j hj (n + 1) (by omega)
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hor]; simp [GateOp.eval, val_true]
  have hbn : b ≠ n := by
    intro h
    rcases hop with hand | hor
    · obtain ⟨x, hx⟩ := hnr j hj n (by omega)
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hand]; simp [GateOp.eval, val_false]
    · obtain ⟨x, hx⟩ := hnr j hj a ha_lt
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hor]; simp [GateOp.eval, val_false]
  have hbn1 : b ≠ n + 1 := by
    intro h
    rcases hop with hand | hor
    · obtain ⟨x, hx⟩ := hnr j hj a ha_lt
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hand]; simp [GateOp.eval, val_true]
    · obtain ⟨x, hx⟩ := hnr j hj (n + 1) (by omega)
      apply hx; rw [val_gate C hrb j hj x, hab_eq, h, hor]; simp [GateOp.eval, val_true]
  have hnoNot' : ∀ m < C.gates.length, m < C.gates.length → (gateAt C m).op ≠ GateOp.not := by
    intro m hm _ hnm
    rcases hnoNot m hm with h | h <;> rw [h] at hnm <;> exact GateOp.noConfusion hnm
  have hv0 : val C (n + 2 + j) (zeroVec n) = false := by
    cases h : val C (n + 2 + j) (zeroVec n)
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := hnr j hj (n + 1) (by omega)
      apply hx; rw [val_true]
      have hle := val_mono_below C hf2 hrb C.gates.length hnoNot' (fun i => Bool.false_le (x i))
        (n + 2 + j) (by omega) (by omega)
      change val C (n + 2 + j) (zeroVec n) ≤ val C (n + 2 + j) x at hle
      rw [h] at hle
      cases hx' : val C (n + 2 + j) x
      · rw [hx'] at hle; exact False.elim ((by decide : ¬ (true ≤ false)) hle)
      · rfl
  have hv1 : val C (n + 2 + j) (oneVec n) = true := by
    cases h : val C (n + 2 + j) (oneVec n)
    · exfalso
      obtain ⟨x, hx⟩ := hnr j hj n (by omega)
      apply hx; rw [val_false]
      have hle := val_mono_below C hf2 hrb C.gates.length hnoNot' (fun i => Bool.le_true (x i))
        (n + 2 + j) (by omega) (by omega)
      change val C (n + 2 + j) x ≤ val C (n + 2 + j) (oneVec n) at hle
      rw [h] at hle
      cases hx' : val C (n + 2 + j) x
      · rfl
      · rw [hx'] at hle; exact False.elim ((by decide : ¬ (true ≤ false)) hle)
    · rfl
  exact ⟨hab_eq, hne, ha_lt, hb_lt, han, han1, hbn, hbn1, hv0, hv1⟩

private def reachFuel {n : Nat} (bop : GateOp) (C : Circuit) (ch : Nat → Bool) :
    Nat → Nat → Finset (Fin n) × Finset Nat
  | 0, _ => (∅, ∅)
  | fuel + 1, w =>
    if h1 : w < n then ({⟨w, h1⟩}, ∅)
    else if h2 : w < n + 2 then (∅, ∅)
    else
      let j := w - (n + 2)
      let g := gateAt C j
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      if g.op = bop then
        let ra := reachFuel bop C ch fuel a
        let rb := reachFuel bop C ch fuel b
        (ra.1 ∪ rb.1, insert j (ra.2 ∪ rb.2))
      else
        if ch j = false then reachFuel bop C ch fuel a
        else reachFuel bop C ch fuel b

private lemma reachFuel_eq {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) :
    ∀ w < n + 2 + C.gates.length, ∀ f1 f2, w < f1 → w < f2 →
      reachFuel (n := n) bop C ch f1 w = reachFuel (n := n) bop C ch f2 w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
    simp only [reachFuel]
    split_ifs with h1 h2 h3 h4
    · rfl
    · rfl
    · have hj : w - (n + 2) < C.gates.length := by omega
      have hp := reduced_gate_props hred (w - (n + 2)) hj
      have ha_lt : (gateAt C (w - (n + 2))).inputs.getD 0 0 < w := by omega
      have hb_lt : (gateAt C (w - (n + 2))).inputs.getD 1 0 < w := by omega
      rw [ih _ ha_lt (by omega) f1' f2' (by omega) (by omega),
          ih _ hb_lt (by omega) f1' f2' (by omega) (by omega)]
    · have hj : w - (n + 2) < C.gates.length := by omega
      have hp := reduced_gate_props hred (w - (n + 2)) hj
      have ha_lt : (gateAt C (w - (n + 2))).inputs.getD 0 0 < w := by omega
      exact ih _ ha_lt (by omega) f1' f2' (by omega) (by omega)
    · have hj : w - (n + 2) < C.gates.length := by omega
      have hp := reduced_gate_props hred (w - (n + 2)) hj
      have hb_lt : (gateAt C (w - (n + 2))).inputs.getD 1 0 < w := by omega
      exact ih _ hb_lt (by omega) f1' f2' (by omega) (by omega)

private def reachS {n : Nat} (bop : GateOp) (C : Circuit) (ch : Nat → Bool) (w : Nat) : Finset (Fin n) :=
  (reachFuel (n := n) bop C ch (w + 1) w).1

private def reachB {n : Nat} (bop : GateOp) (C : Circuit) (ch : Nat → Bool) (w : Nat) : Finset Nat :=
  (reachFuel (n := n) bop C ch (w + 1) w).2

private lemma reach_unfold_var {n : Nat} (bop : GateOp) (C : Circuit) (ch : Nat → Bool)
    (w : Nat) (hw : w < n) :
    reachS (n := n) bop C ch w = {⟨w, hw⟩} ∧ reachB (n := n) bop C ch w = ∅ := by
  simp [reachS, reachB, reachFuel, hw]

private lemma reach_unfold_gate {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) (j : Nat) (hj : j < C.gates.length) :
    let g := gateAt C j
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    (g.op = bop →
      reachS (n := n) bop C ch (n + 2 + j) = reachS (n := n) bop C ch a ∪ reachS (n := n) bop C ch b ∧
      reachB (n := n) bop C ch (n + 2 + j) = insert j (reachB (n := n) bop C ch a ∪ reachB (n := n) bop C ch b)) ∧
    (g.op ≠ bop →
      reachS (n := n) bop C ch (n + 2 + j) = (if ch j = false then reachS (n := n) bop C ch a else reachS (n := n) bop C ch b) ∧
      reachB (n := n) bop C ch (n + 2 + j) = (if ch j = false then reachB (n := n) bop C ch a else reachB (n := n) bop C ch b)) := by
  dsimp only
  have hp := reduced_gate_props hred j hj
  have ha_lt : (gateAt C j).inputs.getD 0 0 < n + 2 + j := hp.2.2.1
  have hb_lt : (gateAt C j).inputs.getD 1 0 < n + 2 + j := hp.2.2.2.1
  have hsub : n + 2 + j - (n + 2) = j := by omega
  have hnot1 : ¬ n + 2 + j < n := by omega
  have hnot2 : ¬ n + 2 + j < n + 2 := by omega
  have hfa := reachFuel_eq bop hred ch ((gateAt C j).inputs.getD 0 0) (by omega) (n + 2 + j) ((gateAt C j).inputs.getD 0 0 + 1) (by omega) (by omega)
  have hfb := reachFuel_eq bop hred ch ((gateAt C j).inputs.getD 1 0) (by omega) (n + 2 + j) ((gateAt C j).inputs.getD 1 0 + 1) (by omega) (by omega)
  constructor
  · intro hop
    unfold reachS reachB
    simp only [reachFuel, hnot1, hnot2, ↓reduceDIte, hsub, hop, ↓reduceIte]
    rw [hfa, hfb]
    exact ⟨rfl, rfl⟩
  · intro hop
    cases hch : ch j
    · unfold reachS reachB
      simp only [reachFuel, hnot1, hnot2, ↓reduceDIte, hsub, hop, hch, ↓reduceIte]
      rw [hfa]
      exact ⟨rfl, rfl⟩
    · unfold reachS reachB
      simp only [reachFuel, hnot1, hnot2, ↓reduceDIte, hsub, hop, hch, ↓reduceIte]
      rw [hfb]
      exact ⟨rfl, rfl⟩

private lemma reachB_mem_props {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) :
    ∀ w < n + 2 + C.gates.length, ∀ j ∈ reachB (n := n) bop C ch w,
      j < C.gates.length ∧ n + 2 + j ≤ w ∧ (gateAt C j).op = bop := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw j hj
    by_cases h1 : w < n
    · rw [(reach_unfold_var bop C ch w h1).2] at hj; exact False.elim (notMem_empty j hj)
    · by_cases h2 : w < n + 2
      · simp [reachB, reachFuel, h1, h2] at hj
      · set m := w - (n + 2)
        have hm_eq : w = n + 2 + m := by omega
        have hm_lt : m < C.gates.length := by omega
        have hp := reduced_gate_props hred m hm_lt
        rw [hm_eq] at hj
        by_cases hop : (gateAt C m).op = bop
        · rw [((reach_unfold_gate bop hred ch m hm_lt).1 hop).2] at hj
          rcases mem_insert.mp hj with rfl | h
          · exact ⟨hm_lt, by omega, hop⟩
          · rcases mem_union.mp h with ha | hb
            · have r := ih _ (by omega) (by omega) j ha; exact ⟨r.1, by omega, r.2.2⟩
            · have r := ih _ (by omega) (by omega) j hb; exact ⟨r.1, by omega, r.2.2⟩
        · rw [((reach_unfold_gate bop hred ch m hm_lt).2 hop).2] at hj
          split_ifs at hj
          · have r := ih _ (by omega) (by omega) j hj; exact ⟨r.1, by omega, r.2.2⟩
          · have r := ih _ (by omega) (by omega) j hj; exact ⟨r.1, by omega, r.2.2⟩

private lemma reachS_sound_and {n : Nat} {C : Circuit} (hred : IsReducedMono n C) (ch : Nat → Bool) :
    ∀ w < n + 2 + C.gates.length, w ≠ n →
      ∀ x : Fin n → Bool, (∀ i ∈ reachS (n := n) GateOp.and C ch w, x i = true) → val C w x = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hwn x hx
    by_cases h1 : w < n
    · rw [(reach_unfold_var GateOp.and C ch w h1).1] at hx
      rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var]
      exact hx _ (mem_singleton_self _)
    · by_cases h2 : w = n + 1
      · subst h2; exact val_true C x
      · set m := w - (n + 2)
        have hm_eq : w = n + 2 + m := by omega
        have hm_lt : m < C.gates.length := by omega
        have hp := reduced_gate_props hred m hm_lt
        rw [hm_eq] at hx ⊢
        rw [val_gate C hred.2.1 m hm_lt x, hp.1]
        rcases hred.2.2.1 m hm_lt with hand | hor
        · rw [hand]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          have hu := ((reach_unfold_gate GateOp.and hred ch m hm_lt).1 hand).1
          rw [hu] at hx
          have hva := ih _ (by omega) (by omega) hp.2.2.2.2.1 x (fun i hi => hx i (mem_union_left _ hi))
          have hvb := ih _ (by omega) (by omega) hp.2.2.2.2.2.2.1 x (fun i hi => hx i (mem_union_right _ hi))
          rw [hva, hvb]; rfl
        · rw [hor]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          have hne : (gateAt C m).op ≠ GateOp.and := by rw [hor]; intro h; exact GateOp.noConfusion h
          have hu := ((reach_unfold_gate GateOp.and hred ch m hm_lt).2 hne).1
          rw [hu] at hx
          cases hch : ch m
          · rw [hch] at hx; simp only [↓reduceIte] at hx
            have hva := ih _ (by omega) (by omega) hp.2.2.2.2.1 x hx
            rw [hva]; rfl
          · rw [hch] at hx; simp only [Bool.true_eq_false, ↓reduceIte] at hx
            have hvb := ih _ (by omega) (by omega) hp.2.2.2.2.2.2.1 x hx
            rw [hvb, Bool.or_true]

private lemma reachS_sound_or {n : Nat} {C : Circuit} (hred : IsReducedMono n C) (ch : Nat → Bool) :
    ∀ w < n + 2 + C.gates.length, w ≠ n + 1 →
      ∀ x : Fin n → Bool, (∀ i ∈ reachS (n := n) GateOp.or C ch w, x i = false) → val C w x = false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hwn1 x hx
    by_cases h1 : w < n
    · rw [(reach_unfold_var GateOp.or C ch w h1).1] at hx
      rw [show w = (⟨w, h1⟩ : Fin n).val from rfl, val_var]
      exact hx _ (mem_singleton_self _)
    · by_cases h2 : w = n
      · subst h2; exact val_false C x
      · set m := w - (n + 2)
        have hm_eq : w = n + 2 + m := by omega
        have hm_lt : m < C.gates.length := by omega
        have hp := reduced_gate_props hred m hm_lt
        rw [hm_eq] at hx ⊢
        rw [val_gate C hred.2.1 m hm_lt x, hp.1]
        rcases hred.2.2.1 m hm_lt with hand | hor
        · rw [hand]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          have hne : (gateAt C m).op ≠ GateOp.or := by rw [hand]; intro h; exact GateOp.noConfusion h
          have hu := ((reach_unfold_gate GateOp.or hred ch m hm_lt).2 hne).1
          rw [hu] at hx
          cases hch : ch m
          · rw [hch] at hx; simp only [↓reduceIte] at hx
            have hva := ih _ (by omega) (by omega) hp.2.2.2.2.2.1 x hx
            rw [hva]; rfl
          · rw [hch] at hx; simp only [Bool.true_eq_false, ↓reduceIte] at hx
            have hvb := ih _ (by omega) (by omega) hp.2.2.2.2.2.2.2.1 x hx
            rw [hvb, Bool.and_false]
        · rw [hor]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          have hu := ((reach_unfold_gate GateOp.or hred ch m hm_lt).1 hor).1
          rw [hu] at hx
          have hva := ih _ (by omega) (by omega) hp.2.2.2.2.2.1 x (fun i hi => hx i (mem_union_left _ hi))
          have hvb := ih _ (by omega) (by omega) hp.2.2.2.2.2.2.2.1 x (fun i hi => hx i (mem_union_right _ hi))
          rw [hva, hvb]; rfl

private lemma reach_set_bound {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) :
    ∀ k : Nat, ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
      (W.biUnion (reachS (n := n) bop C ch)).card ≤ W.card + (W.biUnion (reachB (n := n) bop C ch)).card := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have hsub : (W.biUnion (reachS (n := n) bop C ch)).image Fin.val ⊆ W := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨u, huW, hiS⟩ := mem_biUnion.mp hi
      have hult := (hW u huW).1
      by_cases h1 : u < n
      · rw [(reach_unfold_var bop C ch u h1).1] at hiS
        have heq := mem_singleton.mp hiS
        rw [heq]; exact huW
      · simp [reachS, reachFuel, h1, hult] at hiS
    have hle : (W.biUnion (reachS (n := n) bop C ch)).card ≤ W.card := by
      calc (W.biUnion (reachS (n := n) bop C ch)).card
          = ((W.biUnion (reachS (n := n) bop C ch)).image Fin.val).card :=
            (card_image_of_injective _ Fin.val_injective).symm
        _ ≤ W.card := card_le_card hsub
    omega
  | succ k ih =>
    intro W hW
    set m := n + 2 + k
    by_cases hm : m ∈ W
    · have hk_lt : k < C.gates.length := by have := (hW m hm).2; omega
      have hp := reduced_gate_props hred k hk_lt
      set a := (gateAt C k).inputs.getD 0 0
      set b := (gateAt C k).inputs.getD 1 0
      by_cases hop : (gateAt C k).op = bop
      · let W' := W.erase m ∪ {a, b}
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_union.mp hw with h | h
          · have h1 := hW w (mem_of_mem_erase h); have hne := (mem_erase.mp h).1; omega
          · rcases mem_insert.mp h with rfl | hb2
            · exact ⟨hp.2.2.1, by omega⟩
            · rw [mem_singleton.mp hb2]; exact ⟨hp.2.2.2.1, by omega⟩
        have hS_eq : W'.biUnion (reachS (n := n) bop C ch) = W.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [W', mem_biUnion, mem_union, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hi⟩
            · exact ⟨w, hw, hi⟩
            · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_left _ hi⟩
            · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_right _ hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm
              rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1] at hi
              rcases mem_union.mp hi with ha | hb
              · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
              · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
            · exact ⟨w, Or.inl ⟨hwm, hw⟩, hi⟩
        have hB_eq : W.biUnion (reachB (n := n) bop C ch) = insert k (W'.biUnion (reachB (n := n) bop C ch)) := by
          ext j; simp only [W', mem_insert, mem_biUnion, mem_union, mem_erase, mem_singleton]
          constructor
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm
              rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2] at hj
              rcases mem_insert.mp hj with rfl | h
              · exact Or.inl rfl
              · rcases mem_union.mp h with ha | hb
                · exact Or.inr ⟨a, Or.inr (Or.inl rfl), ha⟩
                · exact Or.inr ⟨b, Or.inr (Or.inr rfl), hb⟩
            · exact Or.inr ⟨w, Or.inl ⟨hwm, hw⟩, hj⟩
          · rintro (hjk | ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hj⟩)
            · rw [hjk]; exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_self k _⟩
            · exact ⟨w, hw, hj⟩
            · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_left _ hj)⟩
            · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_right _ hj)⟩
        have hk_not : k ∉ W'.biUnion (reachB (n := n) bop C ch) := by
          intro h; obtain ⟨w, hw, hkw⟩ := mem_biUnion.mp h
          have h1 := reachB_mem_props bop hred ch w (hW' w hw).2 k hkw
          have h2 := (hW' w hw).1
          omega
        have hih := ih W' hW'
        rw [hS_eq] at hih
        rw [hB_eq, card_insert_of_notMem hk_not]
        have hW'c : W'.card ≤ W.card + 1 := by
          have h1 := card_union_le (W.erase m) {a, b}
          have h2 := card_erase_add_one hm
          have h3 : ({a, b} : Finset Nat).card ≤ 2 := by rw [card_pair hp.2.1]
          dsimp only [W']
          omega
        omega
      · let p := if ch k = false then a else b
        have hp_lt : p < n + 2 + k := by dsimp only [p]; split_ifs; exact hp.2.2.1; exact hp.2.2.2.1
        let W' := insert p (W.erase m)
        have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_insert.mp hw with rfl | h
          · exact ⟨hp_lt, by omega⟩
          · have h1 := hW w (mem_of_mem_erase h); have hne := (mem_erase.mp h).1; omega
        have hS_eq : W'.biUnion (reachS (n := n) bop C ch) = W.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [W', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hi⟩
            · refine ⟨m, hm, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1]
              dsimp only [p] at hi; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, hw, hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1] at hi
              refine ⟨p, Or.inl rfl, ?_⟩
              dsimp only [p]; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hi⟩
        have hB_eq : W'.biUnion (reachB (n := n) bop C ch) = W.biUnion (reachB (n := n) bop C ch) := by
          ext j; simp only [W', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hj⟩
            · refine ⟨m, hm, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2]
              dsimp only [p] at hj; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, hw, hj⟩
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2] at hj
              refine ⟨p, Or.inl rfl, ?_⟩
              dsimp only [p]; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hj⟩
        have hih := ih W' hW'
        rw [hS_eq, hB_eq] at hih
        have hW'c : W'.card ≤ W.card := by
          have h1 := card_insert_le p (W.erase m); have h2 := card_erase_add_one hm; dsimp only [W']; omega
        omega
    · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
        intro w hw; have h1 := hW w hw; have hne : w ≠ m := fun h => hm (h ▸ hw); omega
      exact ih W hW'

private lemma reach_strict_of_inter_S {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) :
    ∀ k : Nat, ∀ W1 W2 : Finset Nat,
      (∀ w ∈ W1 ∪ W2, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
      Disjoint W1 W2 →
      ¬ Disjoint (W1.biUnion (reachS (n := n) bop C ch)) (W2.biUnion (reachS (n := n) bop C ch)) →
      ((W1 ∪ W2).biUnion (reachS (n := n) bop C ch)).card <
        (W1 ∪ W2).card + ((W1 ∪ W2).biUnion (reachB (n := n) bop C ch)).card := by
  intro k
  induction k with
  | zero =>
    intro W1 W2 hW hdisj hinter
    exfalso; apply hinter
    rw [disjoint_left]
    intro i hi1 hi2
    obtain ⟨u1, hu1, h1⟩ := mem_biUnion.mp hi1
    obtain ⟨u2, hu2, h2⟩ := mem_biUnion.mp hi2
    have h1lt := (hW u1 (mem_union_left _ hu1)).1
    have h2lt := (hW u2 (mem_union_right _ hu2)).1
    have hu1n : u1 < n := by
      by_contra hge; simp [reachS, reachFuel, hge, h1lt] at h1
    have hu2n : u2 < n := by
      by_contra hge; simp [reachS, reachFuel, hge, h2lt] at h2
    rw [(reach_unfold_var bop C ch u1 hu1n).1] at h1
    rw [(reach_unfold_var bop C ch u2 hu2n).1] at h2
    have heq1 : i = ⟨u1, hu1n⟩ := mem_singleton.mp h1
    have heq2 : i = ⟨u2, hu2n⟩ := mem_singleton.mp h2
    have hu12 : u1 = u2 := congrArg Fin.val (heq1.symm.trans heq2)
    exact disjoint_left.mp hdisj hu1 (hu12 ▸ hu2)
  | succ k ih =>
    intro W1 W2 hW hdisj hinter
    set m := n + 2 + k
    have hstep_left : ∀ A B : Finset Nat,
        (∀ w ∈ A ∪ B, w < n + 2 + (k + 1) ∧ w < n + 2 + C.gates.length) →
        Disjoint A B → m ∈ A →
        ¬ Disjoint (A.biUnion (reachS (n := n) bop C ch)) (B.biUnion (reachS (n := n) bop C ch)) →
        ((A ∪ B).biUnion (reachS (n := n) bop C ch)).card <
          (A ∪ B).card + ((A ∪ B).biUnion (reachB (n := n) bop C ch)).card := by
      intro A B hAB hAB_disj hmA hAB_int
      have hmB : m ∉ B := disjoint_left.mp hAB_disj hmA
      have hk_lt : k < C.gates.length := by have := (hAB m (mem_union_left _ hmA)).2; omega
      have hp := reduced_gate_props hred k hk_lt
      set a := (gateAt C k).inputs.getD 0 0
      set b := (gateAt C k).inputs.getD 1 0
      by_cases hop : (gateAt C k).op = bop
      · let A' := A.erase m ∪ {a, b}
        have hAB' : ∀ w ∈ A' ∪ B, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_union.mp hw with hA | hB
          · rcases mem_union.mp hA with h | h
            · have h1 := hAB w (mem_union_left _ (mem_of_mem_erase h)); have hne := (mem_erase.mp h).1; omega
            · rcases mem_insert.mp h with rfl | hb2
              · exact ⟨hp.2.2.1, by omega⟩
              · rw [mem_singleton.mp hb2]; exact ⟨hp.2.2.2.1, by omega⟩
          · have h1 := hAB w (mem_union_right _ hB); have hne : w ≠ m := fun h => hmB (h ▸ hB); omega
        have hSA : A'.biUnion (reachS (n := n) bop C ch) = A.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [A', mem_biUnion, mem_union, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hi⟩
            · exact ⟨w, hw, hi⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_left _ hi⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_right _ hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1] at hi
              rcases mem_union.mp hi with ha | hb
              · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
              · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
            · exact ⟨w, Or.inl ⟨hwm, hw⟩, hi⟩
        have hSAB : (A' ∪ B).biUnion (reachS (n := n) bop C ch) = (A ∪ B).biUnion (reachS (n := n) bop C ch) := by
          rw [union_biUnion (s₁ := A') (s₂ := B), union_biUnion (s₁ := A) (s₂ := B), hSA]
        have hBAB : (A ∪ B).biUnion (reachB (n := n) bop C ch) =
            insert k ((A' ∪ B).biUnion (reachB (n := n) bop C ch)) := by
          ext j; simp only [A', mem_insert, mem_biUnion, mem_union, mem_erase, mem_singleton]
          constructor
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2] at hj
              rcases mem_insert.mp hj with rfl | h
              · exact Or.inl rfl
              · rcases mem_union.mp h with ha | hb
                · exact Or.inr ⟨a, Or.inl (Or.inr (Or.inl rfl)), ha⟩
                · exact Or.inr ⟨b, Or.inl (Or.inr (Or.inr rfl)), hb⟩
            · rcases hw with hA | hB
              · exact Or.inr ⟨w, Or.inl (Or.inl ⟨hwm, hA⟩), hj⟩
              · exact Or.inr ⟨w, Or.inr hB, hj⟩
          · rintro (hjk | ⟨w, ((⟨_, hA⟩ | (rfl | rfl)) | hB), hj⟩)
            · rw [hjk]; exact ⟨m, Or.inl hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_self k _⟩
            · exact ⟨w, Or.inl hA, hj⟩
            · exact ⟨m, Or.inl hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_left _ hj)⟩
            · exact ⟨m, Or.inl hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_right _ hj)⟩
            · exact ⟨w, Or.inr hB, hj⟩
        have hk_not : k ∉ (A' ∪ B).biUnion (reachB (n := n) bop C ch) := by
          intro h; obtain ⟨w, hw, hkw⟩ := mem_biUnion.mp h
          have h1 := reachB_mem_props bop hred ch w (hAB' w hw).2 k hkw
          have h2 := (hAB' w hw).1; omega
        rw [hBAB, card_insert_of_notMem hk_not, ← hSAB]
        by_cases hdisj' : Disjoint A' B
        · have hih := ih A' B hAB' hdisj' (by rw [hSA]; exact hAB_int)
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card + 1 := by
            have hu : A' ∪ B = (A ∪ B).erase m ∪ {a, b} := by
              ext x; simp only [A', mem_union, mem_erase, mem_insert, mem_singleton]
              constructor
              · rintro ((⟨h1, h2⟩ | h) | h3)
                · exact Or.inl ⟨h1, Or.inl h2⟩
                · exact Or.inr h
                · exact Or.inl ⟨fun h => hmB (h ▸ h3), Or.inr h3⟩
              · rintro (⟨h1, h2 | h3⟩ | h)
                · exact Or.inl (Or.inl ⟨h1, h2⟩)
                · exact Or.inr h3
                · exact Or.inl (Or.inr h)
            rw [hu]
            have h1 := card_union_le ((A ∪ B).erase m) {a, b}
            have h2 := card_erase_add_one (mem_union_left B hmA)
            have h3 : ({a, b} : Finset Nat).card = 2 := card_pair hp.2.1
            omega
          omega
        · have hle := reach_set_bound bop hred ch k (A' ∪ B) hAB'
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card := by
            obtain ⟨x, hxA', hxB⟩ := not_disjoint_iff.mp hdisj'
            have hxab : x = a ∨ x = b := by
              rcases mem_union.mp hxA' with h | h
              · exact False.elim (disjoint_left.mp hAB_disj (mem_of_mem_erase h) hxB)
              · rcases mem_insert.mp h with rfl | h2
                · exact Or.inl rfl
                · exact Or.inr (mem_singleton.mp h2)
            have hu : A' ∪ B ⊆ (A ∪ B).erase m ∪ (if x = a then {b} else {a}) := by
              intro z hz
              rcases mem_union.mp hz with hA | hB
              · rcases mem_union.mp hA with h | h
                · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp h).1, mem_union_left _ (mem_of_mem_erase h)⟩)
                · rcases mem_insert.mp h with rfl | h2
                  · split_ifs with hxa
                    · subst hxa; exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩)
                    · exact mem_union_right _ (mem_singleton_self _)
                  · rw [mem_singleton.mp h2]
                    split_ifs with hxa
                    · exact mem_union_right _ (mem_singleton_self _)
                    · have hxb : x = b := by rcases hxab with h | h; exact False.elim (hxa h); exact h
                      subst hxb; exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩)
              · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hB), mem_union_right _ hB⟩)
            have h1 := le_trans (card_le_card hu) (card_union_le _ _)
            have h2 := card_erase_add_one (mem_union_left B hmA)
            have h3 : (if x = a then ({b} : Finset Nat) else {a}).card = 1 := by split_ifs <;> simp
            omega
          omega
      · let p := if ch k = false then a else b
        have hp_lt : p < n + 2 + k := by dsimp only [p]; split_ifs; exact hp.2.2.1; exact hp.2.2.2.1
        let A' := insert p (A.erase m)
        have hAB' : ∀ w ∈ A' ∪ B, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_union.mp hw with hA | hB
          · rcases mem_insert.mp hA with rfl | h
            · exact ⟨hp_lt, by omega⟩
            · have h1 := hAB w (mem_union_left _ (mem_of_mem_erase h)); have hne := (mem_erase.mp h).1; omega
          · have h1 := hAB w (mem_union_right _ hB); have hne : w ≠ m := fun h => hmB (h ▸ hB); omega
        have hSA : A'.biUnion (reachS (n := n) bop C ch) = A.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [A', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hi⟩
            · refine ⟨m, hmA, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1]
              dsimp only [p] at hi; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, hw, hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1] at hi
              refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hi⟩
        have hBA : A'.biUnion (reachB (n := n) bop C ch) = A.biUnion (reachB (n := n) bop C ch) := by
          ext j; simp only [A', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hj⟩
            · refine ⟨m, hmA, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2]
              dsimp only [p] at hj; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, hw, hj⟩
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2] at hj
              refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hj⟩
        have hSAB : (A' ∪ B).biUnion (reachS (n := n) bop C ch) = (A ∪ B).biUnion (reachS (n := n) bop C ch) := by
          rw [union_biUnion, union_biUnion, hSA]
        have hBAB : (A' ∪ B).biUnion (reachB (n := n) bop C ch) = (A ∪ B).biUnion (reachB (n := n) bop C ch) := by
          rw [union_biUnion, union_biUnion, hBA]
        rw [← hSAB, ← hBAB]
        by_cases hdisj' : Disjoint A' B
        · have hih := ih A' B hAB' hdisj' (by rw [hSA]; exact hAB_int)
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card := by
            have hu : A' ∪ B = insert p ((A ∪ B).erase m) := by
              ext x; simp only [A', mem_union, mem_insert, mem_erase]
              constructor
              · rintro ((rfl | ⟨h1, h2⟩) | h3)
                · exact Or.inl rfl
                · exact Or.inr ⟨h1, Or.inl h2⟩
                · exact Or.inr ⟨fun h => hmB (h ▸ h3), Or.inr h3⟩
              · rintro (rfl | ⟨h1, h2 | h3⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr ⟨h1, h2⟩)
                · exact Or.inr h3
            rw [hu]
            have h1 := card_insert_le p ((A ∪ B).erase m)
            have h2 := card_erase_add_one (mem_union_left B hmA)
            omega
          omega
        · have hle := reach_set_bound bop hred ch k (A' ∪ B) hAB'
          have hcard_u : (A' ∪ B).card + 1 ≤ (A ∪ B).card := by
            obtain ⟨x, hxA', hxB⟩ := not_disjoint_iff.mp hdisj'
            have hxp : x = p := by
              rcases mem_insert.mp hxA' with rfl | h
              · rfl
              · exact False.elim (disjoint_left.mp hAB_disj (mem_of_mem_erase h) hxB)
            subst hxp
            have hu : A' ∪ B ⊆ (A ∪ B).erase m := by
              intro z hz
              rcases mem_union.mp hz with hA | hB
              · rcases mem_insert.mp hA with rfl | h
                · exact mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩
                · exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_union_left _ (mem_of_mem_erase h)⟩
              · exact mem_erase.mpr ⟨fun h => hmB (h ▸ hB), mem_union_right _ hB⟩
            have h1 := card_le_card hu
            have h2 := card_erase_add_one (mem_union_left B hmA)
            omega
          omega
    by_cases hm1 : m ∈ W1
    · exact hstep_left W1 W2 hW hdisj hm1 hinter
    · by_cases hm2 : m ∈ W2
      · rw [union_comm]
        exact hstep_left W2 W1 (by simpa [union_comm] using hW) hdisj.symm hm2 (fun h => hinter h.symm)
      · have hW' : ∀ w ∈ W1 ∪ W2, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw; have h1 := hW w hw
          have hne : w ≠ m := by
            intro h; subst h; rcases mem_union.mp hw with h1 | h2
            · exact hm1 h1
            · exact hm2 h2
          omega
        exact ih W1 W2 hW' hdisj hinter

private lemma reach_strict_of_inter_B {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) :
    ∀ k : Nat, ∀ W1 W2 : Finset Nat,
      (∀ w ∈ W1 ∪ W2, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
      Disjoint W1 W2 →
      ¬ Disjoint (W1.biUnion (reachB (n := n) bop C ch)) (W2.biUnion (reachB (n := n) bop C ch)) →
      ((W1 ∪ W2).biUnion (reachS (n := n) bop C ch)).card <
        (W1 ∪ W2).card + ((W1 ∪ W2).biUnion (reachB (n := n) bop C ch)).card := by
  intro k
  induction k with
  | zero =>
    intro W1 W2 hW _ hinter
    exfalso; apply hinter
    rw [disjoint_left]
    intro j hj1 _
    obtain ⟨u1, hu1, h1⟩ := mem_biUnion.mp hj1
    have h1lt := (hW u1 (mem_union_left _ hu1)).1
    have h2 := reachB_mem_props bop hred ch u1 (hW u1 (mem_union_left _ hu1)).2 j h1
    omega
  | succ k ih =>
    intro W1 W2 hW hdisj hinter
    set m := n + 2 + k
    have hstep_left : ∀ A B : Finset Nat,
        (∀ w ∈ A ∪ B, w < n + 2 + (k + 1) ∧ w < n + 2 + C.gates.length) →
        Disjoint A B → m ∈ A →
        ¬ Disjoint (A.biUnion (reachB (n := n) bop C ch)) (B.biUnion (reachB (n := n) bop C ch)) →
        ((A ∪ B).biUnion (reachS (n := n) bop C ch)).card <
          (A ∪ B).card + ((A ∪ B).biUnion (reachB (n := n) bop C ch)).card := by
      intro A B hAB hAB_disj hmA hAB_int
      have hmB : m ∉ B := disjoint_left.mp hAB_disj hmA
      have hk_lt : k < C.gates.length := by have := (hAB m (mem_union_left _ hmA)).2; omega
      have hp := reduced_gate_props hred k hk_lt
      set a := (gateAt C k).inputs.getD 0 0
      set b := (gateAt C k).inputs.getD 1 0
      have hk_not_B : k ∉ B.biUnion (reachB (n := n) bop C ch) := by
        intro h; obtain ⟨w, hwB, hkw⟩ := mem_biUnion.mp h
        have h1 := reachB_mem_props bop hred ch w (hAB w (mem_union_right _ hwB)).2 k hkw
        have h2 := (hAB w (mem_union_right _ hwB)).1
        have hne : w ≠ m := fun h => hmB (h ▸ hwB)
        omega
      by_cases hop : (gateAt C k).op = bop
      · let A' := A.erase m ∪ {a, b}
        have hAB' : ∀ w ∈ A' ∪ B, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_union.mp hw with hA | hB
          · rcases mem_union.mp hA with h | h
            · have h1 := hAB w (mem_union_left _ (mem_of_mem_erase h)); have hne := (mem_erase.mp h).1; omega
            · rcases mem_insert.mp h with rfl | hb2
              · exact ⟨hp.2.2.1, by omega⟩
              · rw [mem_singleton.mp hb2]; exact ⟨hp.2.2.2.1, by omega⟩
          · have h1 := hAB w (mem_union_right _ hB); have hne : w ≠ m := fun h => hmB (h ▸ hB); omega
        have hSA : A'.biUnion (reachS (n := n) bop C ch) = A.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [A', mem_biUnion, mem_union, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hi⟩
            · exact ⟨w, hw, hi⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_left _ hi⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_right _ hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1] at hi
              rcases mem_union.mp hi with ha | hb
              · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
              · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
            · exact ⟨w, Or.inl ⟨hwm, hw⟩, hi⟩
        have hBA : A.biUnion (reachB (n := n) bop C ch) = insert k (A'.biUnion (reachB (n := n) bop C ch)) := by
          ext j; simp only [A', mem_insert, mem_biUnion, mem_union, mem_erase, mem_singleton]
          constructor
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2] at hj
              rcases mem_insert.mp hj with rfl | h
              · exact Or.inl rfl
              · rcases mem_union.mp h with ha | hb
                · exact Or.inr ⟨a, Or.inr (Or.inl rfl), ha⟩
                · exact Or.inr ⟨b, Or.inr (Or.inr rfl), hb⟩
            · exact Or.inr ⟨w, Or.inl ⟨hwm, hw⟩, hj⟩
          · rintro (hjk | ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hj⟩)
            · rw [hjk]; exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_self k _⟩
            · exact ⟨w, hw, hj⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_left _ hj)⟩
            · exact ⟨m, hmA, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_right _ hj)⟩
        have hSAB : (A' ∪ B).biUnion (reachS (n := n) bop C ch) = (A ∪ B).biUnion (reachS (n := n) bop C ch) := by
          rw [union_biUnion (s₁ := A') (s₂ := B), union_biUnion (s₁ := A) (s₂ := B), hSA]
        have hBAB : (A ∪ B).biUnion (reachB (n := n) bop C ch) =
            insert k ((A' ∪ B).biUnion (reachB (n := n) bop C ch)) := by
          rw [union_biUnion (s₁ := A) (s₂ := B), union_biUnion (s₁ := A') (s₂ := B), hBA, insert_union]
        have hk_not : k ∉ (A' ∪ B).biUnion (reachB (n := n) bop C ch) := by
          intro h; obtain ⟨w, hw, hkw⟩ := mem_biUnion.mp h
          have h1 := reachB_mem_props bop hred ch w (hAB' w hw).2 k hkw
          have h2 := (hAB' w hw).1; omega
        rw [hBAB, card_insert_of_notMem hk_not, ← hSAB]
        by_cases hdisj' : Disjoint A' B
        · have hint' : ¬ Disjoint (A'.biUnion (reachB (n := n) bop C ch)) (B.biUnion (reachB (n := n) bop C ch)) := by
            obtain ⟨j, hjA, hjB⟩ := not_disjoint_iff.mp hAB_int
            rw [hBA] at hjA
            rcases mem_insert.mp hjA with rfl | hjA'
            · exact False.elim (hk_not_B hjB)
            · exact not_disjoint_iff.mpr ⟨j, hjA', hjB⟩
          have hih := ih A' B hAB' hdisj' hint'
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card + 1 := by
            have hu : A' ∪ B = (A ∪ B).erase m ∪ {a, b} := by
              ext x; simp only [A', mem_union, mem_erase, mem_insert, mem_singleton]
              constructor
              · rintro ((⟨h1, h2⟩ | h) | h3)
                · exact Or.inl ⟨h1, Or.inl h2⟩
                · exact Or.inr h
                · exact Or.inl ⟨fun h => hmB (h ▸ h3), Or.inr h3⟩
              · rintro (⟨h1, h2 | h3⟩ | h)
                · exact Or.inl (Or.inl ⟨h1, h2⟩)
                · exact Or.inr h3
                · exact Or.inl (Or.inr h)
            rw [hu]
            have h1 := card_union_le ((A ∪ B).erase m) {a, b}
            have h2 := card_erase_add_one (mem_union_left B hmA)
            have h3 : ({a, b} : Finset Nat).card = 2 := card_pair hp.2.1
            omega
          omega
        · have hle := reach_set_bound bop hred ch k (A' ∪ B) hAB'
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card := by
            obtain ⟨x, hxA', hxB⟩ := not_disjoint_iff.mp hdisj'
            have hxab : x = a ∨ x = b := by
              rcases mem_union.mp hxA' with h | h
              · exact False.elim (disjoint_left.mp hAB_disj (mem_of_mem_erase h) hxB)
              · rcases mem_insert.mp h with rfl | h2
                · exact Or.inl rfl
                · exact Or.inr (mem_singleton.mp h2)
            have hu : A' ∪ B ⊆ (A ∪ B).erase m ∪ (if x = a then {b} else {a}) := by
              intro z hz
              rcases mem_union.mp hz with hA | hB
              · rcases mem_union.mp hA with h | h
                · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp h).1, mem_union_left _ (mem_of_mem_erase h)⟩)
                · rcases mem_insert.mp h with rfl | h2
                  · split_ifs with hxa
                    · subst hxa; exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩)
                    · exact mem_union_right _ (mem_singleton_self _)
                  · rw [mem_singleton.mp h2]
                    split_ifs with hxa
                    · exact mem_union_right _ (mem_singleton_self _)
                    · have hxb : x = b := by rcases hxab with h | h; exact False.elim (hxa h); exact h
                      subst hxb; exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩)
              · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hmB (h ▸ hB), mem_union_right _ hB⟩)
            have h1 := le_trans (card_le_card hu) (card_union_le _ _)
            have h2 := card_erase_add_one (mem_union_left B hmA)
            have h3 : (if x = a then ({b} : Finset Nat) else {a}).card = 1 := by split_ifs <;> simp
            omega
          omega
      · let p := if ch k = false then a else b
        have hp_lt : p < n + 2 + k := by dsimp only [p]; split_ifs; exact hp.2.2.1; exact hp.2.2.2.1
        let A' := insert p (A.erase m)
        have hAB' : ∀ w ∈ A' ∪ B, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw
          rcases mem_union.mp hw with hA | hB
          · rcases mem_insert.mp hA with rfl | h
            · exact ⟨hp_lt, by omega⟩
            · have h1 := hAB w (mem_union_left _ (mem_of_mem_erase h)); have hne := (mem_erase.mp h).1; omega
          · have h1 := hAB w (mem_union_right _ hB); have hne : w ≠ m := fun h => hmB (h ▸ hB); omega
        have hSA : A'.biUnion (reachS (n := n) bop C ch) = A.biUnion (reachS (n := n) bop C ch) := by
          ext i; simp only [A', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hi⟩
            · refine ⟨m, hmA, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1]
              dsimp only [p] at hi; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, hw, hi⟩
          · rintro ⟨w, hw, hi⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1] at hi
              refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hi ⊢ <;> exact hi
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hi⟩
        have hBA : A'.biUnion (reachB (n := n) bop C ch) = A.biUnion (reachB (n := n) bop C ch) := by
          ext j; simp only [A', mem_biUnion, mem_insert, mem_erase]
          constructor
          · rintro ⟨w, (rfl | ⟨_, hw⟩), hj⟩
            · refine ⟨m, hmA, ?_⟩
              rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2]
              dsimp only [p] at hj; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, hw, hj⟩
          · rintro ⟨w, hw, hj⟩
            by_cases hwm : w = m
            · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2] at hj
              refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hj ⊢ <;> exact hj
            · exact ⟨w, Or.inr ⟨hwm, hw⟩, hj⟩
        have hSAB : (A' ∪ B).biUnion (reachS (n := n) bop C ch) = (A ∪ B).biUnion (reachS (n := n) bop C ch) := by
          rw [union_biUnion, union_biUnion, hSA]
        have hBAB : (A' ∪ B).biUnion (reachB (n := n) bop C ch) = (A ∪ B).biUnion (reachB (n := n) bop C ch) := by
          rw [union_biUnion, union_biUnion, hBA]
        rw [← hSAB, ← hBAB]
        by_cases hdisj' : Disjoint A' B
        · have hih := ih A' B hAB' hdisj' (by rw [hBA]; exact hAB_int)
          have hcard_u : (A' ∪ B).card ≤ (A ∪ B).card := by
            have hu : A' ∪ B = insert p ((A ∪ B).erase m) := by
              ext x; simp only [A', mem_union, mem_insert, mem_erase]
              constructor
              · rintro ((rfl | ⟨h1, h2⟩) | h3)
                · exact Or.inl rfl
                · exact Or.inr ⟨h1, Or.inl h2⟩
                · exact Or.inr ⟨fun h => hmB (h ▸ h3), Or.inr h3⟩
              · rintro (rfl | ⟨h1, h2 | h3⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr ⟨h1, h2⟩)
                · exact Or.inr h3
            rw [hu]
            have h1 := card_insert_le p ((A ∪ B).erase m)
            have h2 := card_erase_add_one (mem_union_left B hmA)
            omega
          omega
        · have hle := reach_set_bound bop hred ch k (A' ∪ B) hAB'
          have hcard_u : (A' ∪ B).card + 1 ≤ (A ∪ B).card := by
            obtain ⟨x, hxA', hxB⟩ := not_disjoint_iff.mp hdisj'
            have hxp : x = p := by
              rcases mem_insert.mp hxA' with rfl | h
              · rfl
              · exact False.elim (disjoint_left.mp hAB_disj (mem_of_mem_erase h) hxB)
            subst hxp
            have hu : A' ∪ B ⊆ (A ∪ B).erase m := by
              intro z hz
              rcases mem_union.mp hz with hA | hB
              · rcases mem_insert.mp hA with rfl | h
                · exact mem_erase.mpr ⟨fun h => hmB (h ▸ hxB), mem_union_right _ hxB⟩
                · exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_union_left _ (mem_of_mem_erase h)⟩
              · exact mem_erase.mpr ⟨fun h => hmB (h ▸ hB), mem_union_right _ hB⟩
            have h1 := card_le_card hu
            have h2 := card_erase_add_one (mem_union_left B hmA)
            omega
          omega
    by_cases hm1 : m ∈ W1
    · exact hstep_left W1 W2 hW hdisj hm1 hinter
    · by_cases hm2 : m ∈ W2
      · rw [union_comm]
        exact hstep_left W2 W1 (by simpa [union_comm] using hW) hdisj.symm hm2 (fun h => hinter h.symm)
      · have hW' : ∀ w ∈ W1 ∪ W2, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw; have h1 := hW w hw
          have hne : w ≠ m := by
            intro h; subst h; rcases mem_union.mp hw with h1 | h2
            · exact hm1 h1
            · exact hm2 h2
          omega
        exact ih W1 W2 hW' hdisj hinter

private def frontierFuel {n : Nat} (bop : GateOp) (C : Circuit) (ch : Nat → Bool)
    (stop : Nat) : Nat → Finset Nat → Finset Nat
  | 0, W => W
  | k + 1, W =>
    if k + 1 ≤ stop then W
    else
      let m := n + 2 + k
      if m ∈ W then
        let g := gateAt C k
        let a := g.inputs.getD 0 0
        let b := g.inputs.getD 1 0
        if g.op = bop then frontierFuel (n := n) bop C ch stop k (W.erase m ∪ {a, b})
        else frontierFuel (n := n) bop C ch stop k (insert (if ch k = false then a else b) (W.erase m))
      else frontierFuel (n := n) bop C ch stop k W

private lemma frontierFuel_props {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch : Nat → Bool) (stop : Nat) :
    ∀ k : Nat, stop ≤ k → ∀ W : Finset Nat,
      (∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
      let F := frontierFuel (n := n) bop C ch stop k W
      (∀ w ∈ F, w < n + 2 + stop ∧ w < n + 2 + C.gates.length) ∧
      F.biUnion (reachS (n := n) bop C ch) = W.biUnion (reachS (n := n) bop C ch) ∧
      (W.biUnion (reachB (n := n) bop C ch) =
        F.biUnion (reachB (n := n) bop C ch) ∪
          ((W.biUnion (reachB (n := n) bop C ch)).filter (fun j => stop ≤ j))) ∧
      F.card ≤ W.card + ((W.biUnion (reachB (n := n) bop C ch)).filter (fun j => stop ≤ j)).card := by
  intro k
  induction k with
  | zero =>
    intro hle W hW
    dsimp only
    have hs0 : stop = 0 := by omega
    subst hs0
    simp only [frontierFuel]
    refine ⟨hW, trivial, ?_, by omega⟩
    ext j; simp
  | succ k ih =>
    intro hle W hW
    dsimp only
    by_cases hstop : k + 1 ≤ stop
    · have heq : stop = k + 1 := by omega
      subst heq
      simp only [frontierFuel, le_refl, ↓reduceIte]
      refine ⟨hW, trivial, ?_, by omega⟩
      ext j; simp only [mem_union, mem_filter]
      exact ⟨fun h => Or.inl h, fun h => by rcases h with h | ⟨h, _⟩ <;> exact h⟩
    · have hslt : stop ≤ k := by omega
      simp only [frontierFuel, hstop, ↓reduceIte]
      set m := n + 2 + k
      by_cases hm : m ∈ W
      · rw [if_pos hm]
        have hk_lt : k < C.gates.length := by have := (hW m hm).2; omega
        have hp := reduced_gate_props hred k hk_lt
        set a := (gateAt C k).inputs.getD 0 0
        set b := (gateAt C k).inputs.getD 1 0
        by_cases hop : (gateAt C k).op = bop
        · rw [if_pos hop]
          let W' := W.erase m ∪ {a, b}
          have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
            intro w hw; rcases mem_union.mp hw with h | h
            · have h1 := hW w (mem_of_mem_erase h); have hne := (mem_erase.mp h).1; omega
            · rcases mem_insert.mp h with rfl | h2
              · exact ⟨hp.2.2.1, by omega⟩
              · rw [mem_singleton.mp h2]; exact ⟨hp.2.2.2.1, by omega⟩
          have hS_eq : W'.biUnion (reachS (n := n) bop C ch) = W.biUnion (reachS (n := n) bop C ch) := by
            ext i; simp only [W', mem_biUnion, mem_union, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hi⟩
              · exact ⟨w, hw, hi⟩
              · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_left _ hi⟩
              · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1]; exact mem_union_right _ hi⟩
            · rintro ⟨w, hw, hi⟩
              by_cases hwm : w = m
              · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).1] at hi
                rcases mem_union.mp hi with ha | hb
                · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
                · exact ⟨b, Or.inr (Or.inr rfl), hb⟩
              · exact ⟨w, Or.inl ⟨hwm, hw⟩, hi⟩
          have hB_eq : W.biUnion (reachB (n := n) bop C ch) = insert k (W'.biUnion (reachB (n := n) bop C ch)) := by
            ext j; simp only [W', mem_insert, mem_biUnion, mem_union, mem_erase, mem_singleton]
            constructor
            · rintro ⟨w, hw, hj⟩
              by_cases hwm : w = m
              · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2] at hj
                rcases mem_insert.mp hj with rfl | h
                · exact Or.inl rfl
                · rcases mem_union.mp h with ha | hb
                  · exact Or.inr ⟨a, Or.inr (Or.inl rfl), ha⟩
                  · exact Or.inr ⟨b, Or.inr (Or.inr rfl), hb⟩
              · exact Or.inr ⟨w, Or.inl ⟨hwm, hw⟩, hj⟩
            · rintro (hjk | ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hj⟩)
              · rw [hjk]; exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_self k _⟩
              · exact ⟨w, hw, hj⟩
              · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_left _ hj)⟩
              · exact ⟨m, hm, by rw [((reach_unfold_gate bop hred ch k hk_lt).1 hop).2]; exact mem_insert_of_mem (mem_union_right _ hj)⟩
          have hk_not : k ∉ W'.biUnion (reachB (n := n) bop C ch) := by
            intro h; obtain ⟨w, hw, hkw⟩ := mem_biUnion.mp h
            have h1 := reachB_mem_props bop hred ch w (hW' w hw).2 k hkw
            have h2 := (hW' w hw).1; omega
          obtain ⟨hF1, hF2, hF3, hF4⟩ := ih hslt W' hW'
          refine ⟨hF1, hF2.trans hS_eq, ?_, ?_⟩
          · rw [hB_eq, filter_insert, if_pos hslt, union_insert, ← hF3]
          · rw [hB_eq, filter_insert, if_pos hslt,
              card_insert_of_notMem (fun h => hk_not (mem_filter.mp h).1)]
            have hW'c : W'.card ≤ W.card + 1 := by
              have h1 := card_union_le (W.erase m) {a, b}
              have h2 := card_erase_add_one hm
              have h3 : ({a, b} : Finset Nat).card = 2 := card_pair hp.2.1
              dsimp only [W']
              omega
            change (frontierFuel (n := n) bop C ch stop k W').card ≤ _
            omega
        · rw [if_neg hop]
          let p := if ch k = false then a else b
          have hp_lt : p < n + 2 + k := by dsimp only [p]; split_ifs; exact hp.2.2.1; exact hp.2.2.2.1
          let W' := insert p (W.erase m)
          have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
            intro w hw; rcases mem_insert.mp hw with rfl | h
            · exact ⟨hp_lt, by omega⟩
            · have h1 := hW w (mem_of_mem_erase h); have hne := (mem_erase.mp h).1; omega
          have hS_eq : W'.biUnion (reachS (n := n) bop C ch) = W.biUnion (reachS (n := n) bop C ch) := by
            ext i; simp only [W', mem_biUnion, mem_insert, mem_erase]
            constructor
            · rintro ⟨w, (rfl | ⟨_, hw⟩), hi⟩
              · refine ⟨m, hm, ?_⟩
                rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1]
                dsimp only [p] at hi; split_ifs at hi ⊢ <;> exact hi
              · exact ⟨w, hw, hi⟩
            · rintro ⟨w, hw, hi⟩
              by_cases hwm : w = m
              · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).1] at hi
                refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hi ⊢ <;> exact hi
              · exact ⟨w, Or.inr ⟨hwm, hw⟩, hi⟩
          have hB_eq : W'.biUnion (reachB (n := n) bop C ch) = W.biUnion (reachB (n := n) bop C ch) := by
            ext j; simp only [W', mem_biUnion, mem_insert, mem_erase]
            constructor
            · rintro ⟨w, (rfl | ⟨_, hw⟩), hj⟩
              · refine ⟨m, hm, ?_⟩
                rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2]
                dsimp only [p] at hj; split_ifs at hj ⊢ <;> exact hj
              · exact ⟨w, hw, hj⟩
            · rintro ⟨w, hw, hj⟩
              by_cases hwm : w = m
              · subst hwm; rw [((reach_unfold_gate bop hred ch k hk_lt).2 hop).2] at hj
                refine ⟨p, Or.inl rfl, ?_⟩; dsimp only [p]; split_ifs at hj ⊢ <;> exact hj
              · exact ⟨w, Or.inr ⟨hwm, hw⟩, hj⟩
          obtain ⟨hF1, hF2, hF3, hF4⟩ := ih hslt W' hW'
          rw [hB_eq] at hF3 hF4
          have hW'c : W'.card ≤ W.card := by
            have h1 := card_insert_le p (W.erase m); have h2 := card_erase_add_one hm; dsimp only [W']; omega
          refine ⟨hF1, hF2.trans hS_eq, hF3, ?_⟩
          change (frontierFuel (n := n) bop C ch stop k W').card ≤ _
          omega
      · rw [if_neg hm]
        have hW' : ∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
          intro w hw; have h1 := hW w hw; have hne : w ≠ m := fun h => hm (h ▸ hw); omega
        exact ih hslt W hW'

private lemma frontierFuel_ch_indep {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C)
    (ch1 ch2 : Nat → Bool) (stop : Nat) (hagree : ∀ j, stop ≤ j → ch1 j = ch2 j) :
    ∀ k : Nat, stop ≤ k → ∀ W : Finset Nat,
      frontierFuel (n := n) bop C ch1 stop k W = frontierFuel (n := n) bop C ch2 stop k W := by
  intro k
  induction k with
  | zero => intro _ W; rfl
  | succ k ih =>
    intro hle W
    by_cases hstop : k + 1 ≤ stop
    · simp [frontierFuel, hstop]
    · have hslt : stop ≤ k := by omega
      simp only [frontierFuel, hstop, ↓reduceIte]
      by_cases hm : n + 2 + k ∈ W
      · rw [if_pos hm, if_pos hm]
        by_cases hop : (gateAt C k).op = bop
        · rw [if_pos hop, if_pos hop]; exact ih hslt _
        · rw [if_neg hop, if_neg hop, hagree k hslt]; exact ih hslt _
      · rw [if_neg hm, if_neg hm]; exact ih hslt _

private def allConeFuel {n : Nat} (C : Circuit) : Nat → Nat → Finset Nat
  | 0, _ => ∅
  | fuel + 1, w =>
    if w < n + 2 then ∅
    else
      let j := w - (n + 2)
      let g := gateAt C j
      insert j (allConeFuel (n := n) C fuel (g.inputs.getD 0 0) ∪
        allConeFuel (n := n) C fuel (g.inputs.getD 1 0))

private lemma allConeFuel_eq {n : Nat} {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, ∀ f1 f2, w < f1 → w < f2 →
      allConeFuel (n := n) C f1 w = allConeFuel (n := n) C f2 w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
    simp only [allConeFuel]
    split_ifs with h1
    · rfl
    · have hj : w - (n + 2) < C.gates.length := by omega
      have hp := reduced_gate_props hred (w - (n + 2)) hj
      rw [ih _ (by omega) (by omega) f1' f2' (by omega) (by omega),
          ih _ (by omega) (by omega) f1' f2' (by omega) (by omega)]

private def allCone {n : Nat} (C : Circuit) (w : Nat) : Finset Nat :=
  allConeFuel (n := n) C (w + 1) w

private lemma allCone_lt {n : Nat} {C : Circuit} (hred : IsReducedMono n C)
    (w : Nat) (hw : w < n + 2) : allCone (n := n) C w = ∅ := by
  simp [allCone, allConeFuel, hw]

private lemma allCone_gate {n : Nat} {C : Circuit} (hred : IsReducedMono n C)
    (j : Nat) (hj : j < C.gates.length) :
    allCone (n := n) C (n + 2 + j) =
      insert j (allCone (n := n) C ((gateAt C j).inputs.getD 0 0) ∪
        allCone (n := n) C ((gateAt C j).inputs.getD 1 0)) := by
  have hp := reduced_gate_props hred j hj
  have hnot : ¬ n + 2 + j < n + 2 := by omega
  have hsub : n + 2 + j - (n + 2) = j := by omega
  have hfa := allConeFuel_eq hred ((gateAt C j).inputs.getD 0 0) (by omega) (n + 2 + j) ((gateAt C j).inputs.getD 0 0 + 1) (by omega) (by omega)
  have hfb := allConeFuel_eq hred ((gateAt C j).inputs.getD 1 0) (by omega) (n + 2 + j) ((gateAt C j).inputs.getD 1 0 + 1) (by omega) (by omega)
  conv_lhs => unfold allCone; simp only [allConeFuel, hnot, ↓reduceIte, hsub]
  rw [hfa, hfb]; rfl

private lemma allCone_mem_le {n : Nat} {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, ∀ j ∈ allCone (n := n) C w,
      j < C.gates.length ∧ n + 2 + j ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw j hj
    by_cases h1 : w < n + 2
    · rw [allCone_lt hred w h1] at hj; exact False.elim (notMem_empty j hj)
    · set m := w - (n + 2)
      have hm_eq : w = n + 2 + m := by omega
      have hm_lt : m < C.gates.length := by omega
      have hp := reduced_gate_props hred m hm_lt
      rw [hm_eq, allCone_gate hred m hm_lt] at hj
      rcases mem_insert.mp hj with rfl | h
      · exact ⟨hm_lt, by omega⟩
      · rcases mem_union.mp h with ha | hb
        · have r := ih _ (by omega) (by omega) j ha; exact ⟨r.1, by omega⟩
        · have r := ih _ (by omega) (by omega) j hb; exact ⟨r.1, by omega⟩

private lemma exists_ch_reaching {n : Nat} (bop : GateOp) {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, ∀ j ∈ allCone (n := n) C w,
      ∃ ch : Nat → Bool, n + 2 + j ∈ frontierFuel (n := n) bop C ch (j + 1) C.gates.length {w} := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw j hj
    have hmem_props := allCone_mem_le hred w hw j hj
    have hj_lt := hmem_props.1
    by_cases heq : w = n + 2 + j
    · subst heq
      refine ⟨fun _ => false, ?_⟩
      have hstay : ∀ k, j + 1 ≤ k → n + 2 + j ∈ frontierFuel (n := n) bop C (fun _ => false) (j + 1) k {n + 2 + j} := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hle
          by_cases hstop : k + 1 ≤ j + 1
          · simp [frontierFuel, hstop]
          · have hne : n + 2 + k ≠ n + 2 + j := by omega
            simp only [frontierFuel, hstop, ↓reduceIte, mem_singleton, hne, ↓reduceIte]
            exact ihk (by omega)
      exact hstay C.gates.length (by omega)
    · have hw_gt : n + 2 + j < w := by omega
      set m := w - (n + 2)
      have hm_eq : w = n + 2 + m := by omega
      have hm_lt : m < C.gates.length := by omega
      have hjm : j < m := by omega
      have hp := reduced_gate_props hred m hm_lt
      set a := (gateAt C m).inputs.getD 0 0
      set b := (gateAt C m).inputs.getD 1 0
      rw [hm_eq, allCone_gate hred m hm_lt] at hj
      have hj_ab : j ∈ allCone (n := n) C a ∨ j ∈ allCone (n := n) C b := by
        rcases mem_insert.mp hj with rfl | h
        · omega
        · exact mem_union.mp h
      have hmono_front : ∀ (ch : Nat → Bool) (k : Nat) (U V : Finset Nat), U ⊆ V →
          frontierFuel (n := n) bop C ch (j + 1) k U ⊆ frontierFuel (n := n) bop C ch (j + 1) k V := by
        intro ch k
        induction k with
        | zero => intro _ _ h; exact h
        | succ k ihk =>
          intro U V hUV
          by_cases hstop : k + 1 ≤ j + 1
          · simp [frontierFuel, hstop, hUV]
          · simp only [frontierFuel, hstop, ↓reduceIte]
            by_cases hmU : n + 2 + k ∈ U
            · have hmV : n + 2 + k ∈ V := hUV hmU
              rw [if_pos hmU, if_pos hmV]
              by_cases hop : (gateAt C k).op = bop
              · rw [if_pos hop, if_pos hop]
                apply ihk; intro z hz; rcases mem_union.mp hz with h | h
                · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp h).1, hUV (mem_of_mem_erase h)⟩)
                · exact mem_union_right _ h
              · rw [if_neg hop, if_neg hop]
                apply ihk; intro z hz; rcases mem_insert.mp hz with rfl | h
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h).1, hUV (mem_of_mem_erase h)⟩)
            · rw [if_neg hmU]
              by_cases hmV : n + 2 + k ∈ V
              · rw [if_pos hmV]
                have hsub : U ⊆ V.erase (n + 2 + k) := fun z hz =>
                  mem_erase.mpr ⟨fun h => hmU (h ▸ hz), hUV hz⟩
                by_cases hop : (gateAt C k).op = bop
                · rw [if_pos hop]; exact ihk _ _ (Subset.trans hsub subset_union_left)
                · rw [if_neg hop]; exact ihk _ _ (Subset.trans hsub (subset_insert _ _))
              · rw [if_neg hmV]; exact ihk _ _ hUV
      have hreach_from_u : ∀ u < n + 2 + m, j ∈ allCone (n := n) C u →
          ∃ ch : Nat → Bool, n + 2 + j ∈ frontierFuel (n := n) bop C ch (j + 1) m {u} := by
        intro u hu hju
        obtain ⟨ch, hch⟩ := ih u (by omega) (by omega) j hju
        have hstay_down : ∀ k, m ≤ k →
            frontierFuel (n := n) bop C ch (j + 1) k {u} = frontierFuel (n := n) bop C ch (j + 1) m {u} := by
          intro k
          induction k with
          | zero =>
            intro h
            have hm0 : m = 0 := by omega
            rw [hm0]
          | succ k ihk =>
            intro hle
            by_cases hkm : k + 1 ≤ m
            · have heq : k + 1 = m := by omega
              rw [heq]
            · have hstop : ¬ k + 1 ≤ j + 1 := by omega
              have hne : n + 2 + k ≠ u := by omega
              simp only [frontierFuel, hstop, ↓reduceIte, mem_singleton, hne, ↓reduceIte]
              exact ihk (by omega)
        rw [hstay_down C.gates.length (by omega)] at hch
        exact ⟨ch, hch⟩
      have hdrop_top : ∀ (ch : Nat → Bool) (k : Nat), m + 1 ≤ k →
          frontierFuel (n := n) bop C ch (j + 1) k {n + 2 + m} =
            frontierFuel (n := n) bop C ch (j + 1) (m + 1) {n + 2 + m} := by
        intro ch k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hle
          by_cases hkm : k + 1 ≤ m + 1
          · have heq : k + 1 = m + 1 := by omega
            rw [heq]
          · have hstop : ¬ k + 1 ≤ j + 1 := by omega
            have hne : n + 2 + k ≠ n + 2 + m := by omega
            conv_lhs => simp only [frontierFuel, hstop, ↓reduceIte, mem_singleton, hne, ↓reduceIte]
            exact ihk (by omega)
      rcases hj_ab with hja | hjb
      · obtain ⟨ch, hch⟩ := hreach_from_u a hp.2.2.1 hja
        let ch' : Nat → Bool := fun r => if r = m then false else ch r
        have hch_eq : frontierFuel (n := n) bop C ch' (j + 1) m {a} =
            frontierFuel (n := n) bop C ch (j + 1) m {a} := by
          have : ∀ k ≤ m, ∀ U, frontierFuel (n := n) bop C ch' (j + 1) k U =
              frontierFuel (n := n) bop C ch (j + 1) k U := by
            intro k
            induction k with
            | zero => intro _ _; rfl
            | succ k ihk =>
              intro hkm U
              by_cases hstop : k + 1 ≤ j + 1
              · simp [frontierFuel, hstop]
              · have hne : k ≠ m := by omega
                simp only [frontierFuel, hstop, ↓reduceIte]
                by_cases hmU : n + 2 + k ∈ U
                · rw [if_pos hmU, if_pos hmU]
                  by_cases hop : (gateAt C k).op = bop
                  · rw [if_pos hop, if_pos hop]; exact ihk (by omega) _
                  · rw [if_neg hop, if_neg hop]; simp only [ch', hne, ↓reduceIte]; exact ihk (by omega) _
                · rw [if_neg hmU, if_neg hmU]; exact ihk (by omega) _
          exact this m le_rfl {a}
        refine ⟨ch', ?_⟩
        rw [hm_eq, hdrop_top ch' C.gates.length (by omega)]
        have hstop : ¬ m + 1 ≤ j + 1 := by omega
        simp only [frontierFuel, hstop, ↓reduceIte, mem_singleton]
        by_cases hop : (gateAt C m).op = bop
        · rw [if_pos hop]
          apply hmono_front ch' m {a}
          · intro z hz; rw [mem_singleton.mp hz]; exact mem_union_right _ (mem_insert_self a _)
          · rw [hch_eq]; exact hch
        · rw [if_neg hop]
          simp only [ch', ↓reduceIte]
          apply hmono_front ch' m {a}
          · intro z hz; rw [mem_singleton.mp hz]; exact mem_insert_self a _
          · rw [hch_eq]; exact hch
      · obtain ⟨ch, hch⟩ := hreach_from_u b hp.2.2.2.1 hjb
        let ch' : Nat → Bool := fun r => if r = m then true else ch r
        have hch_eq : frontierFuel (n := n) bop C ch' (j + 1) m {b} =
            frontierFuel (n := n) bop C ch (j + 1) m {b} := by
          have : ∀ k ≤ m, ∀ U, frontierFuel (n := n) bop C ch' (j + 1) k U =
              frontierFuel (n := n) bop C ch (j + 1) k U := by
            intro k
            induction k with
            | zero => intro _ _; rfl
            | succ k ihk =>
              intro hkm U
              by_cases hstop : k + 1 ≤ j + 1
              · simp [frontierFuel, hstop]
              · have hne : k ≠ m := by omega
                simp only [frontierFuel, hstop, ↓reduceIte]
                by_cases hmU : n + 2 + k ∈ U
                · rw [if_pos hmU, if_pos hmU]
                  by_cases hop : (gateAt C k).op = bop
                  · rw [if_pos hop, if_pos hop]; exact ihk (by omega) _
                  · rw [if_neg hop, if_neg hop]; simp only [ch', hne, ↓reduceIte]; exact ihk (by omega) _
                · rw [if_neg hmU, if_neg hmU]; exact ihk (by omega) _
          exact this m le_rfl {b}
        refine ⟨ch', ?_⟩
        rw [hm_eq, hdrop_top ch' C.gates.length (by omega)]
        have hstop : ¬ m + 1 ≤ j + 1 := by omega
        simp only [frontierFuel, hstop, ↓reduceIte, mem_singleton]
        by_cases hop : (gateAt C m).op = bop
        · rw [if_pos hop]
          apply hmono_front ch' m {b}
          · intro z hz; rw [mem_singleton.mp hz]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))
          · rw [hch_eq]; exact hch
        · rw [if_neg hop]
          simp only [ch', ↓reduceIte, Bool.true_eq_false, ↓reduceIte]
          apply hmono_front ch' m {b}
          · intro z hz; rw [mem_singleton.mp hz]; exact mem_insert_self b _
          · rw [hch_eq]; exact hch

private lemma and_only_eval {n : Nat} {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, w ≠ n → w ≠ n + 1 →
      (∀ j ∈ allCone (n := n) C w, (gateAt C j).op = GateOp.and) →
      ∀ (ch : Nat → Bool) (x : Fin n → Bool),
        val C w x = true ↔ ∀ i ∈ reachS (n := n) GateOp.and C ch w, x i = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hwn hwn1 hcone ch x
    by_cases h1 : w < n
    · rw [(reach_unfold_var GateOp.and C ch w h1).1]
      have hv : val C w x = x ⟨w, h1⟩ := val_var C ⟨w, h1⟩ x
      rw [hv]
      simp
    · set m := w - (n + 2)
      have hm_eq : w = n + 2 + m := by omega
      have hm_lt : m < C.gates.length := by omega
      have hp := reduced_gate_props hred m hm_lt
      rw [hm_eq] at hcone ⊢
      have hand : (gateAt C m).op = GateOp.and := hcone m (by rw [allCone_gate hred m hm_lt]; exact mem_insert_self m _)
      have hcone_a : ∀ j ∈ allCone (n := n) C ((gateAt C m).inputs.getD 0 0), (gateAt C j).op = GateOp.and :=
        fun j hj => hcone j (by rw [allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_left _ hj))
      have hcone_b : ∀ j ∈ allCone (n := n) C ((gateAt C m).inputs.getD 1 0), (gateAt C j).op = GateOp.and :=
        fun j hj => hcone j (by rw [allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_right _ hj))
      rw [((reach_unfold_gate GateOp.and hred ch m hm_lt).1 hand).1]
      rw [val_gate C hred.2.1 m hm_lt x, hp.1, hand]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.and_eq_true]
      rw [ih _ (by omega) (by omega) hp.2.2.2.2.1 hp.2.2.2.2.2.1 hcone_a ch x,
          ih _ (by omega) (by omega) hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hcone_b ch x]
      constructor
      · rintro ⟨ha, hb⟩ i hi
        rcases mem_union.mp hi with h | h
        · exact ha i h
        · exact hb i h
      · intro hall
        exact ⟨fun i hi => hall i (mem_union_left _ hi), fun i hi => hall i (mem_union_right _ hi)⟩

private def orTermsFuel {n : Nat} (C : Circuit) : Nat → Nat → Finset Nat
  | 0, _ => ∅
  | fuel + 1, w =>
    if w < n + 2 then {w}
    else
      let j := w - (n + 2)
      let g := gateAt C j
      if g.op = GateOp.or then
        orTermsFuel (n := n) C fuel (g.inputs.getD 0 0) ∪ orTermsFuel (n := n) C fuel (g.inputs.getD 1 0)
      else {w}

private lemma orTermsFuel_eq {n : Nat} {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, ∀ f1 f2, w < f1 → w < f2 →
      orTermsFuel (n := n) C f1 w = orTermsFuel (n := n) C f2 w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
    simp only [orTermsFuel]
    split_ifs with h1 h2
    · rfl
    · have hj : w - (n + 2) < C.gates.length := by omega
      have hp := reduced_gate_props hred (w - (n + 2)) hj
      rw [ih _ (by omega) (by omega) f1' f2' (by omega) (by omega),
          ih _ (by omega) (by omega) f1' f2' (by omega) (by omega)]
    · rfl

private def orTerms {n : Nat} (C : Circuit) (w : Nat) : Finset Nat :=
  orTermsFuel (n := n) C (w + 1) w

private lemma orTerms_eval {n : Nat} {C : Circuit} (hred : IsReducedMono n C) :
    ∀ w < n + 2 + C.gates.length, w ≠ n → w ≠ n + 1 →
      (∀ u ∈ orTerms (n := n) C w, u < n + 2 + C.gates.length ∧ u ≠ n ∧ u ≠ n + 1 ∧
        (∀ j, u = n + 2 + j → (gateAt C j).op = GateOp.and)) ∧
      (∀ x : Fin n → Bool, val C w x = true ↔ ∃ u ∈ orTerms (n := n) C w, val C u x = true) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hwn hwn1
    by_cases h1 : w < n + 2
    · have hot : orTerms (n := n) C w = {w} := by simp [orTerms, orTermsFuel, h1]
      rw [hot]
      refine ⟨fun u hu => ?_, fun x => by simp⟩
      rw [mem_singleton.mp hu]
      exact ⟨hw, hwn, hwn1, fun j hj => by omega⟩
    · set m := w - (n + 2)
      have hm_eq : w = n + 2 + m := by omega
      have hm_lt : m < C.gates.length := by omega
      have hp := reduced_gate_props hred m hm_lt
      have hsub : n + 2 + m - (n + 2) = m := by omega
      have hnot : ¬ n + 2 + m < n + 2 := by omega
      by_cases hor : (gateAt C m).op = GateOp.or
      · have hfa := orTermsFuel_eq hred ((gateAt C m).inputs.getD 0 0) (by omega) (n + 2 + m) ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
        have hfb := orTermsFuel_eq hred ((gateAt C m).inputs.getD 1 0) (by omega) (n + 2 + m) ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
        have hot : orTerms (n := n) C (n + 2 + m) =
            orTerms (n := n) C ((gateAt C m).inputs.getD 0 0) ∪
            orTerms (n := n) C ((gateAt C m).inputs.getD 1 0) := by
          conv_lhs => unfold orTerms; simp only [orTermsFuel, hnot, ↓reduceIte, hsub, hor]
          rw [hfa, hfb]; rfl
        obtain ⟨ha1, ha2⟩ := ih _ (by omega) (by omega) hp.2.2.2.2.1 hp.2.2.2.2.2.1
        obtain ⟨hb1, hb2⟩ := ih _ (by omega) (by omega) hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
        rw [hm_eq, hot]
        refine ⟨fun u hu => by rcases mem_union.mp hu with h | h; exact ha1 u h; exact hb1 u h, fun x => ?_⟩
        rw [val_gate C hred.2.1 m hm_lt x, hp.1, hor]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
          Bool.or_false, Bool.or_eq_true, ha2 x, hb2 x]
        constructor
        · rintro (⟨u, hu, hv⟩ | ⟨u, hu, hv⟩)
          · exact ⟨u, mem_union_left _ hu, hv⟩
          · exact ⟨u, mem_union_right _ hu, hv⟩
        · rintro ⟨u, hu, hv⟩
          rcases mem_union.mp hu with h | h
          · exact Or.inl ⟨u, h, hv⟩
          · exact Or.inr ⟨u, h, hv⟩
      · have hand : (gateAt C m).op = GateOp.and := by
          rcases hred.2.2.1 m hm_lt with h | h
          · exact h
          · exact False.elim (hor h)
        have hot : orTerms (n := n) C (n + 2 + m) = {n + 2 + m} := by
          simp only [orTerms, orTermsFuel, hnot, ↓reduceIte, hsub, hor, ↓reduceIte]
        rw [hm_eq, hot]
        refine ⟨fun u hu => ?_, fun x => by simp⟩
        rw [mem_singleton.mp hu]
        exact ⟨by omega, by omega, by omega, fun j hj => (show j = m by omega) ▸ hand⟩

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← card_union_of_disjoint (by
    rw [disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)]
  congr 1; ext x; simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hp : p x; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩

private lemma exists_disjoint_dnf_of_tight_and {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true)
    {C : Circuit} (hred : IsReducedMono n C)
    (hand_cnt : ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.and)).card = n - 1)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    ∃ L : Finset (Finset (Fin n)), L.card = c ∧ (∀ P ∈ L, P.Nonempty) ∧
      (∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q) ∧
      ∀ x : Fin n → Bool, g x = true ↔ ∃ P ∈ L, ∀ i ∈ P, x i = true := by
  dsimp only
  set c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  obtain ⟨hn1, hc1, _, hc_lb⟩ := cert_props h0 h1
  set andGates := (Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.and)
  have hfne_n : f.val ≠ n := by
    intro h; have hf1 : val C f.val (oneVec n) = true := by rw [(hft (oneVec n)).1, all_ofFn_eq_true_iff]; intro _; rfl
    rw [h, val_false] at hf1; exact Bool.noConfusion hf1
  have hfne_n1 : f.val ≠ n + 1 := by
    intro h; have hf0 : val C f.val (zeroVec n) = false := by
      rw [(hft (zeroVec n)).1]; apply Bool.eq_false_iff.mpr; intro hall
      rw [all_ofFn_eq_true_iff] at hall; exact Bool.noConfusion (hall ⟨0, by omega⟩)
    rw [h, val_true] at hf0; exact Bool.noConfusion hf0
  have htne_n : t.val ≠ n := by
    intro h; obtain ⟨x, hx⟩ := h1; rw [← (hft x).2, h, val_false] at hx; exact Bool.noConfusion hx
  have htne_n1 : t.val ≠ n + 1 := by
    intro h; have ht0 := (hft (zeroVec n)).2; rw [h, val_true, h0] at ht0; exact Bool.noConfusion ht0
  have hreach_f_univ : ∀ ch : Nat → Bool, reachS (n := n) GateOp.and C ch f.val = Finset.univ := by
    intro ch; ext i; simp only [mem_univ, iff_true]; by_contra hi
    let x : Fin n → Bool := fun j => if j = i then false else true
    have hx : ∀ j ∈ reachS (n := n) GateOp.and C ch f.val, x j = true := fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [x, hne]
    have hv := reachS_sound_and hred ch f.val f.isLt hfne_n x hx
    rw [(hft x).1, all_ofFn_eq_true_iff] at hv
    have := hv i; simp [x] at this
  have hreach_f_B : ∀ ch : Nat → Bool, reachB (n := n) GateOp.and C ch f.val = andGates := by
    intro ch
    have hsub : reachB (n := n) GateOp.and C ch f.val ⊆ andGates := by
      intro j hj
      have hp := reachB_mem_props GateOp.and hred ch f.val f.isLt j hj
      exact mem_filter.mpr ⟨mem_range.mpr hp.1, hp.2.2⟩
    apply eq_of_subset_of_card_le hsub
    have hbd := reach_set_bound GateOp.and hred ch C.gates.length {f.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨f.isLt, f.isLt⟩)
    simp only [singleton_biUnion, hreach_f_univ ch, card_univ, Fintype.card_fin, card_singleton] at hbd
    have hand_c : andGates.card = n - 1 := hand_cnt
    omega
  have hno_or_in_f : ∀ j ∈ allCone (n := n) C f.val, (gateAt C j).op = GateOp.and := by
    by_contra hnot_all
    push Not at hnot_all
    let bad := (allCone (n := n) C f.val).filter (fun j => (gateAt C j).op ≠ GateOp.and)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨j, hj, hne⟩ := hnot_all; exact ⟨j, mem_filter.mpr ⟨hj, hne⟩⟩
    let j0 := bad.min' hbad_ne
    have hj0_mem : j0 ∈ bad := min'_mem bad hbad_ne
    have hj0_cone : j0 ∈ allCone (n := n) C f.val := (mem_filter.mp hj0_mem).1
    have hj0_ne : (gateAt C j0).op ≠ GateOp.and := (mem_filter.mp hj0_mem).2
    have hj0_lt : j0 < C.gates.length := (allCone_mem_le hred f.val f.isLt j0 hj0_cone).1
    have hp0 := reduced_gate_props hred j0 hj0_lt
    set a := (gateAt C j0).inputs.getD 0 0
    set b := (gateAt C j0).inputs.getD 1 0
    have hcone_a : ∀ j ∈ allCone (n := n) C a, (gateAt C j).op = GateOp.and := by
      intro j hj
      by_contra hne
      have hj_le := allCone_mem_le hred a (by omega) j hj
      have hj_cone_f : j ∈ allCone (n := n) C f.val := by
        have htrans : ∀ w < n + 2 + C.gates.length, ∀ r ∈ allCone (n := n) C w,
            ∀ u ∈ allCone (n := n) C (n + 2 + r), u ∈ allCone (n := n) C w := by
          intro w
          induction w using Nat.strongRecOn with
          | ind w ihw =>
            intro hw r hr u hu
            by_cases h1 : w < n + 2
            · rw [allCone_lt hred w h1] at hr; exact False.elim (notMem_empty r hr)
            · set m := w - (n + 2)
              have hm_eq : w = n + 2 + m := by omega
              have hm_lt : m < C.gates.length := by omega
              have hpm := reduced_gate_props hred m hm_lt
              rw [hm_eq, allCone_gate hred m hm_lt] at hr ⊢
              rcases mem_insert.mp hr with rfl | h
              · rw [allCone_gate hred m hm_lt] at hu; exact hu
              · rcases mem_union.mp h with ha | hb
                · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) r ha u hu))
                · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) r hb u hu))
        exact htrans f.val f.isLt j0 hj0_cone j (by rw [allCone_gate hred j0 hj0_lt]; exact mem_insert_of_mem (mem_union_left _ hj))
      have hmin := min'_le bad j (mem_filter.mpr ⟨hj_cone_f, hne⟩)
      have := hp0.2.2.1; omega
    have hcone_b : ∀ j ∈ allCone (n := n) C b, (gateAt C j).op = GateOp.and := by
      intro j hj
      by_contra hne
      have hj_le := allCone_mem_le hred b (by omega) j hj
      have hj_cone_f : j ∈ allCone (n := n) C f.val := by
        have htrans : ∀ w < n + 2 + C.gates.length, ∀ r ∈ allCone (n := n) C w,
            ∀ u ∈ allCone (n := n) C (n + 2 + r), u ∈ allCone (n := n) C w := by
          intro w
          induction w using Nat.strongRecOn with
          | ind w ihw =>
            intro hw r hr u hu
            by_cases h1 : w < n + 2
            · rw [allCone_lt hred w h1] at hr; exact False.elim (notMem_empty r hr)
            · set m := w - (n + 2)
              have hm_eq : w = n + 2 + m := by omega
              have hm_lt : m < C.gates.length := by omega
              have hpm := reduced_gate_props hred m hm_lt
              rw [hm_eq, allCone_gate hred m hm_lt] at hr ⊢
              rcases mem_insert.mp hr with rfl | h
              · rw [allCone_gate hred m hm_lt] at hu; exact hu
              · rcases mem_union.mp h with ha | hb
                · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) r ha u hu))
                · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) r hb u hu))
        exact htrans f.val f.isLt j0 hj0_cone j (by rw [allCone_gate hred j0 hj0_lt]; exact mem_insert_of_mem (mem_union_right _ hj))
      have hmin := min'_le bad j (mem_filter.mpr ⟨hj_cone_f, hne⟩)
      have := hp0.2.2.2.1; omega
    obtain ⟨ch, hch⟩ := exists_ch_reaching GateOp.and hred f.val f.isLt j0 hj0_cone
    let ch0 : Nat → Bool := fun r => if r = j0 then false else ch r
    let ch1 : Nat → Bool := fun r => if r = j0 then true else ch r
    let F := frontierFuel (n := n) GateOp.and C ch (j0 + 1) C.gates.length {f.val}
    have hF_ch0 : frontierFuel (n := n) GateOp.and C ch0 (j0 + 1) C.gates.length {f.val} = F :=
      frontierFuel_ch_indep GateOp.and hred ch0 ch (j0 + 1) (fun r hr => by simp [ch0, show r ≠ j0 by omega]) C.gates.length (by omega) {f.val}
    have hF_ch1 : frontierFuel (n := n) GateOp.and C ch1 (j0 + 1) C.gates.length {f.val} = F :=
      frontierFuel_ch_indep GateOp.and hred ch1 ch (j0 + 1) (fun r hr => by simp [ch1, show r ≠ j0 by omega]) C.gates.length (by omega) {f.val}
    obtain ⟨hF1, hF2_0, hF3_0, hF4_0⟩ := frontierFuel_props GateOp.and hred ch0 (j0 + 1) C.gates.length (by omega) {f.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨f.isLt, f.isLt⟩)
    obtain ⟨_, hF2_1, hF3_1, hF4_1⟩ := frontierFuel_props GateOp.and hred ch1 (j0 + 1) C.gates.length (by omega) {f.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨f.isLt, f.isLt⟩)
    rw [hF_ch0] at hF1 hF2_0 hF3_0 hF4_0
    rw [singleton_biUnion] at hF2_0 hF3_0 hF4_0
    rw [hreach_f_univ ch0] at hF2_0
    rw [hreach_f_B ch0] at hF3_0 hF4_0
    rw [hF_ch1] at hF2_1 hF3_1 hF4_1
    rw [singleton_biUnion] at hF2_1 hF3_1 hF4_1
    rw [hreach_f_univ ch1] at hF2_1
    rw [hreach_f_B ch1] at hF3_1 hF4_1
    let F' := F.erase (n + 2 + j0)
    have hF'_lt : ∀ w ∈ F', w < n + 2 + j0 ∧ w < n + 2 + C.gates.length := by
      intro w hw; have h1 := hF1 w (mem_of_mem_erase hw); have hne := (mem_erase.mp hw).1; omega
    have hF'_same : F'.biUnion (reachS (n := n) GateOp.and C ch0) = F'.biUnion (reachS (n := n) GateOp.and C ch1) := by
      apply biUnion_congr rfl; intro w hw
      have hagree : ∀ u < n + 2 + j0, u < n + 2 + C.gates.length →
          reachFuel (n := n) GateOp.and C ch0 (u + 1) u = reachFuel (n := n) GateOp.and C ch1 (u + 1) u := by
        intro u
        induction u using Nat.strongRecOn with
        | ind u ihu =>
          intro hult huc
          by_cases h1 : u < n
          · simp [reachFuel, h1]
          · by_cases h2 : u < n + 2
            · simp [reachFuel, h1, h2]
            · set m := u - (n + 2)
              have hm_lt : m < C.gates.length := by omega
              have hne : m ≠ j0 := by omega
              have hpm := reduced_gate_props hred m hm_lt
              have hfa0 := reachFuel_eq GateOp.and hred ch0 ((gateAt C m).inputs.getD 0 0) (by omega) u ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
              have hfa1 := reachFuel_eq GateOp.and hred ch1 ((gateAt C m).inputs.getD 0 0) (by omega) u ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
              have hfb0 := reachFuel_eq GateOp.and hred ch0 ((gateAt C m).inputs.getD 1 0) (by omega) u ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
              have hfb1 := reachFuel_eq GateOp.and hred ch1 ((gateAt C m).inputs.getD 1 0) (by omega) u ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
              simp only [reachFuel, h1, h2, ↓reduceDIte]
              have hsub : u - (n + 2) = m := rfl
              rw [hsub, hfa0, hfa1, hfb0, hfb1,
                  ihu ((gateAt C m).inputs.getD 0 0) (by omega) (by omega) (by omega),
                  ihu ((gateAt C m).inputs.getD 1 0) (by omega) (by omega) (by omega)]
              simp [ch0, ch1, hne]
      exact congrArg Prod.fst (hagree w (hF'_lt w hw).1 (hF'_lt w hw).2)
    have hdisj_a : Disjoint F' {a} ∧ Disjoint (F'.biUnion (reachS (n := n) GateOp.and C ch0)) (reachS (n := n) GateOp.and C ch0 a) := by
      have hF_un : F = insert (n + 2 + j0) F' := (insert_erase hch).symm
      have hS_a : (F' ∪ {a}).biUnion (reachS (n := n) GateOp.and C ch0) = Finset.univ := by
        rw [← hF2_0, hF_un, biUnion_insert, union_biUnion, singleton_biUnion]
        rw [((reach_unfold_gate GateOp.and hred ch0 j0 hj0_lt).2 hj0_ne).1]
        have hch0 : ch0 j0 = false := by simp [ch0]
        rw [hch0]; simp only [↓reduceIte]; exact union_comm _ _
      have hB_a : (F' ∪ {a}).biUnion (reachB (n := n) GateOp.and C ch0) ⊆ andGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
        intro j hj
        have hlt : j < j0 := by
          obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
          rcases mem_union.mp hw with hw' | hwa
          · have h1 := reachB_mem_props GateOp.and hred ch0 w (hF'_lt w hw').2 j hjw
            have h2 := (hF'_lt w hw').1; omega
          · rw [mem_singleton.mp hwa] at hjw
            have h1 := reachB_mem_props GateOp.and hred ch0 a (by omega) j hjw
            have h2 := hp0.2.2.1; omega
        have hmem : j ∈ andGates := by
          obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
          have h1 := reachB_mem_props GateOp.and hred ch0 w (by
            rcases mem_union.mp hw with h | h
            · exact (hF'_lt w h).2
            · rw [mem_singleton.mp h]; omega) j hjw
          exact mem_filter.mpr ⟨mem_range.mpr h1.1, h1.2.2⟩
        exact mem_filter.mpr ⟨hmem, by omega⟩
      have hfilt_sum : (andGates.filter (fun j => j0 + 1 ≤ j)).card +
          (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card = n - 1 := by
        rw [card_filter_split, hand_cnt]
      have ha_not : a ∉ F' := by
        intro haF
        have hu : F' ∪ {a} = F' := union_eq_left.mpr (singleton_subset_iff.mpr haF)
        have hbd := reach_set_bound GateOp.and hred ch0 j0 F' hF'_lt
        have hS_a' : F'.biUnion (reachS (n := n) GateOp.and C ch0) = Finset.univ := by rw [← hu]; exact hS_a
        rw [hS_a', card_univ, Fintype.card_fin] at hbd
        have hB_le : ((F' ∪ {a}).biUnion (reachB (n := n) GateOp.and C ch0)).card ≤
            (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card := card_le_card hB_a
        rw [hu] at hB_le
        have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
        rw [card_singleton] at hF4_0
        omega
      have hdisj1 : Disjoint F' {a} := disjoint_singleton_right.mpr ha_not
      refine ⟨hdisj1, ?_⟩
      by_contra hinter
      have hstr := reach_strict_of_inter_S GateOp.and hred ch0 j0 F' {a} (by
        intro w hw; rcases mem_union.mp hw with h | h
        · exact hF'_lt w h
        · rw [mem_singleton.mp h]; exact ⟨hp0.2.2.1, by omega⟩) hdisj1 (by simpa [singleton_biUnion] using hinter)
      rw [hS_a, card_univ, Fintype.card_fin] at hstr
      have hB_le : ((F' ∪ {a}).biUnion (reachB (n := n) GateOp.and C ch0)).card ≤
          (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card := card_le_card hB_a
      have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
      have hu_card : (F' ∪ {a}).card = F'.card + 1 := by rw [card_union_of_disjoint hdisj1, card_singleton]
      rw [card_singleton] at hF4_0
      omega
    have hdisj_b : Disjoint F' {b} ∧ Disjoint (F'.biUnion (reachS (n := n) GateOp.and C ch1)) (reachS (n := n) GateOp.and C ch1 b) := by
      have hF_un : F = insert (n + 2 + j0) F' := (insert_erase hch).symm
      have hS_b : (F' ∪ {b}).biUnion (reachS (n := n) GateOp.and C ch1) = Finset.univ := by
        rw [← hF2_1, hF_un, biUnion_insert, union_biUnion, singleton_biUnion]
        rw [((reach_unfold_gate GateOp.and hred ch1 j0 hj0_lt).2 hj0_ne).1]
        have hch1 : ch1 j0 = true := by simp [ch1]
        rw [hch1]; simp only [Bool.true_eq_false, ↓reduceIte]; exact union_comm _ _
      have hB_b : (F' ∪ {b}).biUnion (reachB (n := n) GateOp.and C ch1) ⊆ andGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
        intro j hj
        have hlt : j < j0 := by
          obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
          rcases mem_union.mp hw with hw' | hwb
          · have h1 := reachB_mem_props GateOp.and hred ch1 w (hF'_lt w hw').2 j hjw
            have h2 := (hF'_lt w hw').1; omega
          · rw [mem_singleton.mp hwb] at hjw
            have h1 := reachB_mem_props GateOp.and hred ch1 b (by omega) j hjw
            have h2 := hp0.2.2.2.1; omega
        have hmem : j ∈ andGates := by
          obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
          have h1 := reachB_mem_props GateOp.and hred ch1 w (by
            rcases mem_union.mp hw with h | h
            · exact (hF'_lt w h).2
            · rw [mem_singleton.mp h]; omega) j hjw
          exact mem_filter.mpr ⟨mem_range.mpr h1.1, h1.2.2⟩
        exact mem_filter.mpr ⟨hmem, by omega⟩
      have hfilt_sum : (andGates.filter (fun j => j0 + 1 ≤ j)).card +
          (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card = n - 1 := by
        rw [card_filter_split, hand_cnt]
      have hb_not : b ∉ F' := by
        intro hbF
        have hu : F' ∪ {b} = F' := union_eq_left.mpr (singleton_subset_iff.mpr hbF)
        have hbd := reach_set_bound GateOp.and hred ch1 j0 F' hF'_lt
        have hS_b' : F'.biUnion (reachS (n := n) GateOp.and C ch1) = Finset.univ := by rw [← hu]; exact hS_b
        rw [hS_b', card_univ, Fintype.card_fin] at hbd
        have hB_le : ((F' ∪ {b}).biUnion (reachB (n := n) GateOp.and C ch1)).card ≤
            (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card := card_le_card hB_b
        rw [hu] at hB_le
        have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
        rw [card_singleton] at hF4_1
        omega
      have hdisj1 : Disjoint F' {b} := disjoint_singleton_right.mpr hb_not
      refine ⟨hdisj1, ?_⟩
      by_contra hinter
      have hstr := reach_strict_of_inter_S GateOp.and hred ch1 j0 F' {b} (by
        intro w hw; rcases mem_union.mp hw with h | h
        · exact hF'_lt w h
        · rw [mem_singleton.mp h]; exact ⟨hp0.2.2.2.1, by omega⟩) hdisj1 (by simpa [singleton_biUnion] using hinter)
      rw [hS_b, card_univ, Fintype.card_fin] at hstr
      have hB_le : ((F' ∪ {b}).biUnion (reachB (n := n) GateOp.and C ch1)).card ≤
          (andGates.filter (fun j => ¬ j0 + 1 ≤ j)).card := card_le_card hB_b
      have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
      have hu_card : (F' ∪ {b}).card = F'.card + 1 := by rw [card_union_of_disjoint hdisj1, card_singleton]
      rw [card_singleton] at hF4_1
      omega
    have hSa_eq_Sb : reachS (n := n) GateOp.and C ch0 a = reachS (n := n) GateOp.and C ch1 b := by
      have hF_un : F = insert (n + 2 + j0) F' := (insert_erase hch).symm
      have hu0 : F'.biUnion (reachS (n := n) GateOp.and C ch0) ∪ reachS (n := n) GateOp.and C ch0 a = Finset.univ := by
        rw [← hF2_0, hF_un, biUnion_insert, ((reach_unfold_gate GateOp.and hred ch0 j0 hj0_lt).2 hj0_ne).1]
        have hch0 : ch0 j0 = false := by simp [ch0]
        rw [hch0]; simp only [↓reduceIte]; exact union_comm _ _
      have hu1 : F'.biUnion (reachS (n := n) GateOp.and C ch1) ∪ reachS (n := n) GateOp.and C ch1 b = Finset.univ := by
        rw [← hF2_1, hF_un, biUnion_insert, ((reach_unfold_gate GateOp.and hred ch1 j0 hj0_lt).2 hj0_ne).1]
        have hch1 : ch1 j0 = true := by simp [ch1]
        rw [hch1]; simp only [Bool.true_eq_false, ↓reduceIte]; exact union_comm _ _
      rw [← hF'_same] at hu1
      have hdb := hdisj_b.2; rw [← hF'_same] at hdb
      ext i
      constructor
      · intro hi
        have hnot : i ∉ F'.biUnion (reachS (n := n) GateOp.and C ch0) := disjoint_right.mp hdisj_a.2 hi
        have hin : i ∈ F'.biUnion (reachS (n := n) GateOp.and C ch0) ∪ reachS (n := n) GateOp.and C ch1 b := by
          rw [hu1]; exact mem_univ i
        rcases mem_union.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
      · intro hi
        have hnot : i ∉ F'.biUnion (reachS (n := n) GateOp.and C ch0) := disjoint_right.mp hdb hi
        have hin : i ∈ F'.biUnion (reachS (n := n) GateOp.and C ch0) ∪ reachS (n := n) GateOp.and C ch0 a := by
          rw [hu0]; exact mem_univ i
        rcases mem_union.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
    obtain ⟨x, hx⟩ := hred.2.2.2 j0 hj0_lt a hp0.2.2.1
    apply hx
    have hab_val : val C a x = val C b x := by
      have hiff : val C a x = true ↔ val C b x = true := by
        rw [and_only_eval hred a (by omega) hp0.2.2.2.2.1 hp0.2.2.2.2.2.1 hcone_a ch0 x,
            and_only_eval hred b (by omega) hp0.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.1 hcone_b ch1 x, hSa_eq_Sb]
      exact Bool.eq_iff_iff.mpr hiff
    have hor0 : (gateAt C j0).op = GateOp.or := by
      rcases hred.2.2.1 j0 hj0_lt with h | h
      · exact False.elim (hj0_ne h)
      · exact h
    rw [val_gate C hred.2.1 j0 hj0_lt x, hp0.1, hor0]
    change GateOp.or.eval [val C a x, val C b x] = val C a x
    rw [hab_val]
    simp [GateOp.eval]
  have hB_all : allCone (n := n) C f.val = andGates := by
    have hsub : andGates ⊆ allCone (n := n) C f.val := by
      rw [← hreach_f_B (fun _ => false)]
      have hrb_sub : ∀ w < n + 2 + C.gates.length,
          reachB (n := n) GateOp.and C (fun _ => false) w ⊆ allCone (n := n) C w := by
        intro w
        induction w using Nat.strongRecOn with
        | ind w ihw =>
          intro hw j hj
          by_cases h1 : w < n
          · rw [(reach_unfold_var GateOp.and C _ w h1).2] at hj; exact False.elim (notMem_empty j hj)
          · by_cases h2 : w < n + 2
            · simp [reachB, reachFuel, h1, h2] at hj
            · set m := w - (n + 2)
              have hm_eq : w = n + 2 + m := by omega
              have hm_lt : m < C.gates.length := by omega
              have hpm := reduced_gate_props hred m hm_lt
              rw [hm_eq, allCone_gate hred m hm_lt]
              rw [hm_eq] at hj
              by_cases hop : (gateAt C m).op = GateOp.and
              · rw [((reach_unfold_gate GateOp.and hred _ m hm_lt).1 hop).2] at hj
                rcases mem_insert.mp hj with rfl | h
                · exact mem_insert_self m _
                · rcases mem_union.mp h with ha | hb
                  · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) ha))
                  · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) hb))
              · rw [((reach_unfold_gate GateOp.and hred _ m hm_lt).2 hop).2] at hj
                simp only [↓reduceIte] at hj
                exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) hj))
      exact hrb_sub f.val f.isLt
    apply Subset.antisymm _ hsub
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (allCone_mem_le hred f.val f.isLt j hj).1, hno_or_in_f j hj⟩
  have htrans_cone : ∀ w < n + 2 + C.gates.length, ∀ r ∈ allCone (n := n) C w,
      ∀ u ∈ allCone (n := n) C (n + 2 + r), u ∈ allCone (n := n) C w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro hw r hr u hu
      by_cases h1 : w < n + 2
      · rw [allCone_lt hred w h1] at hr; exact False.elim (notMem_empty r hr)
      · set m := w - (n + 2)
        have hm_eq : w = n + 2 + m := by omega
        have hm_lt : m < C.gates.length := by omega
        have hpm := reduced_gate_props hred m hm_lt
        rw [hm_eq, allCone_gate hred m hm_lt] at hr ⊢
        rcases mem_insert.mp hr with rfl | h
        · rw [allCone_gate hred m hm_lt] at hu; exact hu
        · rcases mem_union.mp h with ha | hb
          · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) r ha u hu))
          · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) r hb u hu))
  have hand_or_free : ∀ u < n + 2 + C.gates.length,
      (u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
      ∀ j ∈ allCone (n := n) C u, (gateAt C j).op = GateOp.and := by
    intro u hu hu_ok j hj
    rcases hu_ok with hlt | ⟨m, hm, rfl, handm⟩
    · rw [allCone_lt hred u (by omega)] at hj; exact False.elim (notMem_empty j hj)
    · have hm_in : m ∈ allCone (n := n) C f.val := by rw [hB_all]; exact mem_filter.mpr ⟨mem_range.mpr hm, handm⟩
      exact hno_or_in_f j (htrans_cone f.val f.isLt m hm_in j hj)
  let lf : Nat → Finset (Fin n) := reachS (n := n) GateOp.and C (fun _ => false)
  have htight_node : ∀ u < n + 2 + C.gates.length,
      (u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
      (lf u).card = (reachB (n := n) GateOp.and C (fun _ => false) u).card + 1 := by
    intro u hu hu_ok
    have hle_u := reach_set_bound GateOp.and hred (fun _ => false) C.gates.length {u} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨hu, hu⟩)
    simp only [singleton_biUnion, card_singleton] at hle_u
    change (lf u).card ≤ 1 + (reachB (n := n) GateOp.and C (fun _ => false) u).card at hle_u
    by_contra hne_u
    have hlt_u : (lf u).card < (reachB (n := n) GateOp.and C (fun _ => false) u).card + 1 := by omega
    rcases hu_ok with h1 | ⟨m, hm, rfl, handm⟩
    · dsimp only [lf] at hlt_u
      rw [(reach_unfold_var GateOp.and C _ u h1).1, (reach_unfold_var GateOp.and C _ u h1).2] at hlt_u
      simp at hlt_u
    · have hm_in : m ∈ allCone (n := n) C f.val := by rw [hB_all]; exact mem_filter.mpr ⟨mem_range.mpr hm, handm⟩
      obtain ⟨ch, hch⟩ := exists_ch_reaching GateOp.and hred f.val f.isLt m hm_in
      have hch_same : ∀ w < n + 2 + C.gates.length,
          (∀ j ∈ allCone (n := n) C w, (gateAt C j).op = GateOp.and) →
          reachS (n := n) GateOp.and C ch w = lf w ∧
          reachB (n := n) GateOp.and C ch w = reachB (n := n) GateOp.and C (fun _ => false) w := by
        intro w
        induction w using Nat.strongRecOn with
        | ind w ihw =>
          intro hw hcw
          by_cases h1 : w < n
          · dsimp only [lf]
            rw [(reach_unfold_var GateOp.and C ch w h1).1, (reach_unfold_var GateOp.and C ch w h1).2,
                (reach_unfold_var GateOp.and C _ w h1).1, (reach_unfold_var GateOp.and C _ w h1).2]
            exact ⟨rfl, rfl⟩
          · by_cases h2 : w < n + 2
            · simp [lf, reachS, reachB, reachFuel, h1, h2]
            · set r := w - (n + 2)
              have hr_eq : w = n + 2 + r := by omega
              have hr_lt : r < C.gates.length := by omega
              have hpr := reduced_gate_props hred r hr_lt
              rw [hr_eq] at hcw ⊢
              have handr := hcw r (by rw [allCone_gate hred r hr_lt]; exact mem_insert_self r _)
              have ha := ihw ((gateAt C r).inputs.getD 0 0) (by omega) (by omega)
                (fun j hj => hcw j (by rw [allCone_gate hred r hr_lt]; exact mem_insert_of_mem (mem_union_left _ hj)))
              have hb := ihw ((gateAt C r).inputs.getD 1 0) (by omega) (by omega)
                (fun j hj => hcw j (by rw [allCone_gate hred r hr_lt]; exact mem_insert_of_mem (mem_union_right _ hj)))
              rw [((reach_unfold_gate GateOp.and hred ch r hr_lt).1 handr).1,
                  ((reach_unfold_gate GateOp.and hred ch r hr_lt).1 handr).2]
              dsimp only [lf]
              rw [((reach_unfold_gate GateOp.and hred _ r hr_lt).1 handr).1,
                  ((reach_unfold_gate GateOp.and hred _ r hr_lt).1 handr).2, ha.1, ha.2, hb.1, hb.2]
              exact ⟨rfl, rfl⟩
      obtain ⟨hF1, hF2, hF3, hF4⟩ := frontierFuel_props GateOp.and hred ch (m + 1) C.gates.length (by omega) {f.val} (by
        intro w hw; rw [mem_singleton.mp hw]; exact ⟨f.isLt, f.isLt⟩)
      set F := frontierFuel (n := n) GateOp.and C ch (m + 1) C.gates.length {f.val}
      rw [singleton_biUnion] at hF2 hF3 hF4
      rw [hreach_f_univ ch] at hF2
      rw [hreach_f_B ch] at hF3 hF4
      let F' := F.erase (n + 2 + m)
      have hF'_lt : ∀ w ∈ F', w < n + 2 + m ∧ w < n + 2 + C.gates.length := by
        intro w hw; have h1 := hF1 w (mem_of_mem_erase hw); have hne := (mem_erase.mp hw).1; omega
      have hF_un : F = insert (n + 2 + m) F' := (insert_erase hch).symm
      have hbd' := reach_set_bound GateOp.and hred ch m F' hF'_lt
      have hsm := hch_same (n + 2 + m) (by omega) (hand_or_free _ (by omega) (Or.inr ⟨m, hm, rfl, handm⟩))
      have hS_le : n ≤ (F'.biUnion (reachS (n := n) GateOp.and C ch)).card + (lf (n + 2 + m)).card := by
        have h1 : Finset.univ = F'.biUnion (reachS (n := n) GateOp.and C ch) ∪ reachS (n := n) GateOp.and C ch (n + 2 + m) := by
          rw [← hF2, hF_un, biUnion_insert, union_comm]
        rw [hsm.1] at h1
        have h2 := card_union_le (F'.biUnion (reachS (n := n) GateOp.and C ch)) (lf (n + 2 + m))
        rw [← h1, card_univ, Fintype.card_fin] at h2
        exact h2
      have hdisj_B : Disjoint (F'.biUnion (reachB (n := n) GateOp.and C ch))
          (reachB (n := n) GateOp.and C ch (n + 2 + m)) := by
        by_contra hint
        have hstr := reach_strict_of_inter_B GateOp.and hred ch (m + 1) F' {n + 2 + m} (by
          intro w hw; rcases mem_union.mp hw with h | h
          · have := hF'_lt w h; omega
          · rw [mem_singleton.mp h]; omega) (disjoint_singleton_right.mpr (notMem_erase _ _))
          (by simpa [singleton_biUnion] using hint)
        have hu : F' ∪ {n + 2 + m} = F := by rw [union_comm, ← insert_eq, ← hF_un]
        rw [hu, hF2, card_univ, Fintype.card_fin] at hstr
        have hB_sub : F.biUnion (reachB (n := n) GateOp.and C ch) ⊆ andGates.filter (fun j => ¬ m + 1 ≤ j) := by
          intro j hj; obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
          have h1 := reachB_mem_props GateOp.and hred ch w (hF1 w hw).2 j hjw
          have h2 := (hF1 w hw).1
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h1.1, h1.2.2⟩, by omega⟩
        have hfilt_sum : (andGates.filter (fun j => m + 1 ≤ j)).card +
            (andGates.filter (fun j => ¬ m + 1 ≤ j)).card = n - 1 := by
          rw [card_filter_split, hand_cnt]
        have hB_le := card_le_card hB_sub
        rw [card_singleton] at hF4
        omega
      have hB_sub_all : F'.biUnion (reachB (n := n) GateOp.and C ch) ∪ reachB (n := n) GateOp.and C ch (n + 2 + m) ⊆
          andGates.filter (fun j => ¬ m + 1 ≤ j) := by
        intro j hj
        have : j ∈ F.biUnion (reachB (n := n) GateOp.and C ch) := by
          rw [hF_un, biUnion_insert, union_comm]; exact hj
        obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp this
        have h1 := reachB_mem_props GateOp.and hred ch w (hF1 w hw).2 j hjw
        have h2 := (hF1 w hw).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h1.1, h1.2.2⟩, by omega⟩
      have hB_sum_le : (F'.biUnion (reachB (n := n) GateOp.and C ch)).card +
          (reachB (n := n) GateOp.and C (fun _ => false) (n + 2 + m)).card ≤
          (andGates.filter (fun j => ¬ m + 1 ≤ j)).card := by
        rw [← hsm.2, ← card_union_of_disjoint hdisj_B]
        exact card_le_card hB_sub_all
      have hfilt_sum : (andGates.filter (fun j => m + 1 ≤ j)).card +
          (andGates.filter (fun j => ¬ m + 1 ≤ j)).card = n - 1 := by
        rw [card_filter_split, hand_cnt]
      have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
      rw [card_singleton] at hF4
      omega
  have hlaminar : ∀ u1 u2 : Nat, u1 < n + 2 + C.gates.length → u2 < n + 2 + C.gates.length →
      (u1 < n ∨ ∃ j < C.gates.length, u1 = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
      (u2 < n ∨ ∃ j < C.gates.length, u2 = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
      lf u1 ⊆ lf u2 ∨ lf u2 ⊆ lf u1 ∨ Disjoint (lf u1) (lf u2) := by
    have hsplit_disj : ∀ j ∈ andGates,
        Disjoint (lf ((gateAt C j).inputs.getD 0 0)) (lf ((gateAt C j).inputs.getD 1 0)) := by
      intro j hj
      have hj_lt : j < C.gates.length := mem_range.mp (mem_filter.mp hj).1
      have handj : (gateAt C j).op = GateOp.and := (mem_filter.mp hj).2
      have hpj := reduced_gate_props hred j hj_lt
      set a := (gateAt C j).inputs.getD 0 0
      set b := (gateAt C j).inputs.getD 1 0
      have ht_j := htight_node (n + 2 + j) (by omega) (Or.inr ⟨j, hj_lt, rfl, handj⟩)
      have hun := reach_unfold_gate GateOp.and hred (fun _ => false) j hj_lt
      have hS_j := (hun.1 handj).1
      have hB_j := (hun.1 handj).2
      by_contra hinter
      have hstr := reach_strict_of_inter_S GateOp.and hred (fun _ => false) j {a} {b} (by
        intro w hw; rcases mem_union.mp hw with h1 | h2
        · rw [mem_singleton.mp h1]; exact ⟨hpj.2.2.1, by omega⟩
        · rw [mem_singleton.mp h2]; exact ⟨hpj.2.2.2.1, by omega⟩)
        (disjoint_singleton.mpr hpj.2.1) (by simpa [singleton_biUnion] using hinter)
      rw [union_biUnion, singleton_biUnion, singleton_biUnion,
          union_biUnion, singleton_biUnion, singleton_biUnion,
          card_union_of_disjoint (disjoint_singleton.mpr hpj.2.1), card_singleton] at hstr
      have hj_not : j ∉ reachB (n := n) GateOp.and C (fun _ => false) a ∪ reachB (n := n) GateOp.and C (fun _ => false) b := by
        intro h; rcases mem_union.mp h with h1 | h2
        · have := reachB_mem_props GateOp.and hred _ a (by omega) j h1; have := hpj.2.2.1; omega
        · have := reachB_mem_props GateOp.and hred _ b (by omega) j h2; have := hpj.2.2.2.1; omega
      have hBc : (reachB (n := n) GateOp.and C (fun _ => false) (n + 2 + j)).card =
          (reachB (n := n) GateOp.and C (fun _ => false) a ∪ reachB (n := n) GateOp.and C (fun _ => false) b).card + 1 := by
        rw [hB_j, card_insert_of_notMem hj_not]
      change lf (n + 2 + j) = lf a ∪ lf b at hS_j
      rw [hS_j] at ht_j
      change (lf a ∪ lf b).card < 1 + 1 + _ at hstr
      omega
    have hlam_sub : ∀ w < n + 2 + C.gates.length,
        (w < n ∨ ∃ j < C.gates.length, w = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
        ∀ u1 u2, (u1 = w ∨ ∃ r ∈ allCone (n := n) C w, u1 = n + 2 + r ∨ (u1 < n ∧ u1 ∈ (gateAt C r).inputs)) →
        (u2 = w ∨ ∃ r ∈ allCone (n := n) C w, u2 = n + 2 + r ∨ (u2 < n ∧ u2 ∈ (gateAt C r).inputs)) →
        lf u1 ⊆ lf u2 ∨ lf u2 ⊆ lf u1 ∨ Disjoint (lf u1) (lf u2) := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ihw =>
        intro hw hw_ok u1 u2 hu1 hu2
        have hlf_sub : ∀ u, (u = w ∨ ∃ r ∈ allCone (n := n) C w, u = n + 2 + r ∨ (u < n ∧ u ∈ (gateAt C r).inputs)) →
            lf u ⊆ lf w := by
          intro u hu
          have hmem_sub : ∀ v < n + 2 + C.gates.length,
              (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
              ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v ∧
                ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
            intro v
            induction v using Nat.strongRecOn with
            | ind v ihv =>
              intro hv hcv r hr
              by_cases h1 : v < n + 2
              · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
              · set m := v - (n + 2)
                have hm_eq : v = n + 2 + m := by omega
                have hm_lt : m < C.gates.length := by omega
                have hpm := reduced_gate_props hred m hm_lt
                rw [hm_eq] at hcv hr ⊢
                have handm := hcv m (by rw [allCone_gate hred m hm_lt]; exact mem_insert_self m _)
                have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) m hm_lt).1 handm).1
                change lf (n + 2 + m) = lf ((gateAt C m).inputs.getD 0 0) ∪ lf ((gateAt C m).inputs.getD 1 0) at hun
                rw [allCone_gate hred m hm_lt] at hr
                rcases mem_insert.mp hr with rfl | h
                · refine ⟨Subset.rfl, fun z hz hzm => ?_⟩
                  rw [hpm.1] at hzm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzm
                  rw [hun]
                  rcases hzm with rfl | rfl
                  · exact subset_union_left
                  · exact subset_union_right
                · rcases mem_union.mp h with ha | hb
                  · have hca := fun j hj => hcv j (by rw [allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_left _ hj))
                    obtain ⟨h1, h2⟩ := ihv _ (by omega) (by omega) hca r ha
                    rw [hun]; exact ⟨Subset.trans h1 subset_union_left, fun z hz hzr => Subset.trans (h2 z hz hzr) subset_union_left⟩
                  · have hcb := fun j hj => hcv j (by rw [allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_right _ hj))
                    obtain ⟨h1, h2⟩ := ihv _ (by omega) (by omega) hcb r hb
                    rw [hun]; exact ⟨Subset.trans h1 subset_union_right, fun z hz hzr => Subset.trans (h2 z hz hzr) subset_union_right⟩
          rcases hu with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
          · exact Subset.rfl
          · subst hru; exact (hmem_sub w hw (hand_or_free w hw hw_ok) r hr).1
          · exact (hmem_sub w hw (hand_or_free w hw hw_ok) r hr).2 u hzu hzr
        rcases hu1 with rfl | hu1'
        · exact Or.inr (Or.inl (hlf_sub u2 hu2))
        · rcases hu2 with rfl | hu2'
          · exact Or.inl (hlf_sub u1 (Or.inr hu1'))
          · by_cases h1 : w < n + 2
            · obtain ⟨r, hr, _⟩ := hu1'; rw [allCone_lt hred w h1] at hr; exact False.elim (notMem_empty r hr)
            · set m := w - (n + 2)
              have hm_eq : w = n + 2 + m := by omega
              have hm_lt : m < C.gates.length := by omega
              have hpm := reduced_gate_props hred m hm_lt
              have handm : (gateAt C m).op = GateOp.and :=
                hand_or_free w hw hw_ok m (by rw [hm_eq, allCone_gate hred m hm_lt]; exact mem_insert_self m _)
              set a := (gateAt C m).inputs.getD 0 0
              set b := (gateAt C m).inputs.getD 1 0
              have ha_ok : a < n ∨ ∃ r < C.gates.length, a = n + 2 + r ∧ (gateAt C r).op = GateOp.and := by
                by_cases ha1 : a < n
                · exact Or.inl ha1
                · have ha_eq : a = n + 2 + (a - (n + 2)) := by omega
                  have ha_in : a - (n + 2) ∈ allCone (n := n) C a := by
                    rw [show allCone (n := n) C a = allCone (n := n) C (n + 2 + (a - (n + 2))) from congrArg (allCone (n := n) C) ha_eq,
                      allCone_gate hred _ (by omega)]
                    exact mem_insert_self _ _
                  right; refine ⟨a - (n + 2), by omega, ha_eq, hand_or_free w hw hw_ok (a - (n + 2)) (by
                    rw [hm_eq, allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_left _ ha_in))⟩
              have hb_ok : b < n ∨ ∃ r < C.gates.length, b = n + 2 + r ∧ (gateAt C r).op = GateOp.and := by
                by_cases hb1 : b < n
                · exact Or.inl hb1
                · have hb_eq : b = n + 2 + (b - (n + 2)) := by omega
                  have hb_in : b - (n + 2) ∈ allCone (n := n) C b := by
                    rw [show allCone (n := n) C b = allCone (n := n) C (n + 2 + (b - (n + 2))) from congrArg (allCone (n := n) C) hb_eq,
                      allCone_gate hred _ (by omega)]
                    exact mem_insert_self _ _
                  right; refine ⟨b - (n + 2), by omega, hb_eq, hand_or_free w hw hw_ok (b - (n + 2)) (by
                    rw [hm_eq, allCone_gate hred m hm_lt]; exact mem_insert_of_mem (mem_union_right _ hb_in))⟩
              have hsplit_u : ∀ u, (∃ r ∈ allCone (n := n) C w, u = n + 2 + r ∨ (u < n ∧ u ∈ (gateAt C r).inputs)) →
                  u = w ∨
                  (u = a ∨ ∃ r ∈ allCone (n := n) C a, u = n + 2 + r ∨ (u < n ∧ u ∈ (gateAt C r).inputs)) ∨
                  (u = b ∨ ∃ r ∈ allCone (n := n) C b, u = n + 2 + r ∨ (u < n ∧ u ∈ (gateAt C r).inputs)) := by
                rintro u ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                · rw [hm_eq, allCone_gate hred m hm_lt] at hr
                  rcases mem_insert.mp hr with rfl | h
                  · exact Or.inl (by omega)
                  · rcases mem_union.mp h with ha | hb
                    · exact Or.inr (Or.inl (Or.inr ⟨r, ha, Or.inl hru⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨r, hb, Or.inl hru⟩))
                · rw [hm_eq, allCone_gate hred m hm_lt] at hr
                  rcases mem_insert.mp hr with rfl | h
                  · rw [hpm.1] at hzr
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                    rcases hzr with rfl | rfl
                    · exact Or.inr (Or.inl (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inl rfl))
                  · rcases mem_union.mp h with ha | hb
                    · exact Or.inr (Or.inl (Or.inr ⟨r, ha, Or.inr ⟨hzu, hzr⟩⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨r, hb, Or.inr ⟨hzu, hzr⟩⟩))
              have hdisj_ab : Disjoint (lf a) (lf b) := hsplit_disj m (mem_filter.mpr ⟨mem_range.mpr hm_lt, handm⟩)
              rcases hsplit_u u1 hu1' with rfl | hu1a | hu1b
              · exact Or.inr (Or.inl (hlf_sub u2 (Or.inr hu2')))
              · rcases hsplit_u u2 hu2' with rfl | hu2a | hu2b
                · exact Or.inl (hlf_sub u1 (Or.inr hu1'))
                · exact ihw a (by omega) (by omega) ha_ok u1 u2 hu1a hu2a
                · have hsub1 : lf u1 ⊆ lf a := by
                    have := ihw a (by omega) (by omega) ha_ok u1 a hu1a (Or.inl rfl)
                    rcases this with h | h | h
                    · exact h
                    · have hle_u1 : lf u1 ⊆ lf a := by
                        rcases hu1a with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                        · exact Subset.rfl
                        · subst hru
                          have hmem_sub : ∀ v < n + 2 + C.gates.length,
                              (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                              ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v := by
                            intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                            intro hv hcv r hr
                            by_cases h1 : v < n + 2
                            · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                            · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                              have hq_lt : q < C.gates.length := by omega
                              have hpq := reduced_gate_props hred q hq_lt
                              rw [hq_eq] at hcv hr ⊢
                              have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                              have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                              change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                              rw [allCone_gate hred q hq_lt] at hr
                              rcases mem_insert.mp hr with rfl | h
                              · exact Subset.rfl
                              · rcases mem_union.mp h with ha' | hb'
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha') subset_union_left
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb') subset_union_right
                          exact hmem_sub a (by omega) (hand_or_free a (by omega) ha_ok) r hr
                        · have hmem_sub2 : ∀ v < n + 2 + C.gates.length,
                              (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                              ∀ r ∈ allCone (n := n) C v, ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
                            intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                            intro hv hcv r hr z hz hzr
                            by_cases h1 : v < n + 2
                            · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                            · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                              have hq_lt : q < C.gates.length := by omega
                              have hpq := reduced_gate_props hred q hq_lt
                              rw [hq_eq] at hcv hr ⊢
                              have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                              have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                              change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                              rw [allCone_gate hred q hq_lt] at hr
                              rcases mem_insert.mp hr with rfl | h
                              · rw [hpq.1] at hzr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                                rw [hun]; rcases hzr with rfl | rfl; exact subset_union_left; exact subset_union_right
                              · rcases mem_union.mp h with ha' | hb'
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha' z hz hzr) subset_union_left
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb' z hz hzr) subset_union_right
                          exact hmem_sub2 a (by omega) (hand_or_free a (by omega) ha_ok) r hr u1 hzu hzr
                      exact hle_u1
                    · exfalso
                      have hne_u1 : (lf u1).Nonempty := by
                        rcases hu1a with rfl | ⟨r, hr, hru | ⟨hzu, _⟩⟩
                        · have := htight_node a (by omega) ha_ok; exact Finset.card_pos.mp (by omega)
                        · subst hru; have hrl := allCone_mem_le hred a (by omega) r hr
                          have := htight_node (n + 2 + r) (by omega) (Or.inr ⟨r, hrl.1, rfl, hand_or_free a (by omega) ha_ok r hr⟩)
                          exact Finset.card_pos.mp (by omega)
                        · rw [show lf u1 = {⟨u1, hzu⟩} from (reach_unfold_var GateOp.and C _ u1 hzu).1]; exact singleton_nonempty _
                      have hsub_a : lf u1 ⊆ lf a := by
                        rcases hu1a with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                        · exact Subset.rfl
                        · subst hru
                          have hmem_sub : ∀ v < n + 2 + C.gates.length,
                              (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                              ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v := by
                            intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                            intro hv hcv r hr
                            by_cases h1 : v < n + 2
                            · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                            · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                              have hq_lt : q < C.gates.length := by omega
                              have hpq := reduced_gate_props hred q hq_lt
                              rw [hq_eq] at hcv hr ⊢
                              have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                              have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                              change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                              rw [allCone_gate hred q hq_lt] at hr
                              rcases mem_insert.mp hr with rfl | h
                              · exact Subset.rfl
                              · rcases mem_union.mp h with ha' | hb'
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha') subset_union_left
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb') subset_union_right
                          exact hmem_sub a (by omega) (hand_or_free a (by omega) ha_ok) r hr
                        · have hmem_sub2 : ∀ v < n + 2 + C.gates.length,
                              (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                              ∀ r ∈ allCone (n := n) C v, ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
                            intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                            intro hv hcv r hr z hz hzr
                            by_cases h1 : v < n + 2
                            · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                            · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                              have hq_lt : q < C.gates.length := by omega
                              have hpq := reduced_gate_props hred q hq_lt
                              rw [hq_eq] at hcv hr ⊢
                              have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                              have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                              change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                              rw [allCone_gate hred q hq_lt] at hr
                              rcases mem_insert.mp hr with rfl | h
                              · rw [hpq.1] at hzr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                                rw [hun]; rcases hzr with rfl | rfl; exact subset_union_left; exact subset_union_right
                              · rcases mem_union.mp h with ha' | hb'
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha' z hz hzr) subset_union_left
                                · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb' z hz hzr) subset_union_right
                          exact hmem_sub2 a (by omega) (hand_or_free a (by omega) ha_ok) r hr u1 hzu hzr
                      obtain ⟨x, hx⟩ := hne_u1
                      exact disjoint_left.mp h hx (hsub_a hx)
                  have hsub2 : lf u2 ⊆ lf b := by
                    rcases hu2b with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                    · exact Subset.rfl
                    · subst hru
                      have hmem_sub : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · exact Subset.rfl
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha') subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb') subset_union_right
                      exact hmem_sub b (by omega) (hand_or_free b (by omega) hb_ok) r hr
                    · have hmem_sub2 : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr z hz hzr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · rw [hpq.1] at hzr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                            rw [hun]; rcases hzr with rfl | rfl; exact subset_union_left; exact subset_union_right
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha' z hz hzr) subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb' z hz hzr) subset_union_right
                      exact hmem_sub2 b (by omega) (hand_or_free b (by omega) hb_ok) r hr u2 hzu hzr
                  exact Or.inr (Or.inr (Disjoint.mono hsub1 hsub2 hdisj_ab))
              · rcases hsplit_u u2 hu2' with rfl | hu2a | hu2b
                · exact Or.inl (hlf_sub u1 (Or.inr hu1'))
                · have hsub1 : lf u1 ⊆ lf b := by
                    rcases hu1b with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                    · exact Subset.rfl
                    · subst hru
                      have hmem_sub : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · exact Subset.rfl
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha') subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb') subset_union_right
                      exact hmem_sub b (by omega) (hand_or_free b (by omega) hb_ok) r hr
                    · have hmem_sub2 : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr z hz hzr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · rw [hpq.1] at hzr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                            rw [hun]; rcases hzr with rfl | rfl; exact subset_union_left; exact subset_union_right
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha' z hz hzr) subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb' z hz hzr) subset_union_right
                      exact hmem_sub2 b (by omega) (hand_or_free b (by omega) hb_ok) r hr u1 hzu hzr
                  have hsub2 : lf u2 ⊆ lf a := by
                    rcases hu2a with rfl | ⟨r, hr, hru | ⟨hzu, hzr⟩⟩
                    · exact Subset.rfl
                    · subst hru
                      have hmem_sub : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, lf (n + 2 + r) ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · exact Subset.rfl
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha') subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb') subset_union_right
                      exact hmem_sub a (by omega) (hand_or_free a (by omega) ha_ok) r hr
                    · have hmem_sub2 : ∀ v < n + 2 + C.gates.length,
                          (∀ j ∈ allCone (n := n) C v, (gateAt C j).op = GateOp.and) →
                          ∀ r ∈ allCone (n := n) C v, ∀ z < n, z ∈ (gateAt C r).inputs → lf z ⊆ lf v := by
                        intro v; induction v using Nat.strongRecOn with | ind v ihv =>
                        intro hv hcv r hr z hz hzr
                        by_cases h1 : v < n + 2
                        · rw [allCone_lt hred v h1] at hr; exact False.elim (notMem_empty r hr)
                        · set q := v - (n + 2); have hq_eq : v = n + 2 + q := by omega
                          have hq_lt : q < C.gates.length := by omega
                          have hpq := reduced_gate_props hred q hq_lt
                          rw [hq_eq] at hcv hr ⊢
                          have handq := hcv q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                          have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                          change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                          rw [allCone_gate hred q hq_lt] at hr
                          rcases mem_insert.mp hr with rfl | h
                          · rw [hpq.1] at hzr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
                            rw [hun]; rcases hzr with rfl | rfl; exact subset_union_left; exact subset_union_right
                          · rcases mem_union.mp h with ha' | hb'
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) r ha' z hz hzr) subset_union_left
                            · rw [hun]; exact Subset.trans (ihv _ (by omega) (by omega) (fun j hj => hcv j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) r hb' z hz hzr) subset_union_right
                      exact hmem_sub2 a (by omega) (hand_or_free a (by omega) ha_ok) r hr u2 hzu hzr
                  exact Or.inr (Or.inr (Disjoint.mono hsub1 hsub2 hdisj_ab.symm))
                · exact ihw b (by omega) (by omega) hb_ok u1 u2 hu1b hu2b
    intro u1 u2 hu1 hu2 hok1 hok2
    have hf_ok : f.val < n ∨ ∃ j < C.gates.length, f.val = n + 2 + j ∧ (gateAt C j).op = GateOp.and := by
      by_cases h1 : f.val < n
      · exact Or.inl h1
      · have hf_ge : n + 2 ≤ f.val :=
          Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) hfne_n.symm) hfne_n1.symm
        have hf_eq : f.val = n + 2 + (f.val - (n + 2)) := (Nat.add_sub_of_le hf_ge).symm
        have hf_lt : f.val - (n + 2) < C.gates.length := by
          have := f.isLt; change f.val < n + 2 + C.gates.length at this; omega
        have hf_in : f.val - (n + 2) ∈ allCone (n := n) C f.val := by
          rw [show allCone (n := n) C f.val = allCone (n := n) C (n + 2 + (f.val - (n + 2))) from congrArg (allCone (n := n) C) hf_eq,
            allCone_gate hred _ hf_lt]
          exact mem_insert_self _ _
        right; exact ⟨f.val - (n + 2), hf_lt, hf_eq, hno_or_in_f _ hf_in⟩
    have hin_f : ∀ u < n + 2 + C.gates.length,
        (u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and) →
        u = f.val ∨ ∃ r ∈ allCone (n := n) C f.val, u = n + 2 + r ∨ (u < n ∧ u ∈ (gateAt C r).inputs) := by
      intro u hu hu_ok
      rcases hu_ok with h1 | ⟨r, hr, rfl, handr⟩
      · by_cases huf : u = f.val
        · exact Or.inl huf
        · right
          have hmem_lf : (⟨u, h1⟩ : Fin n) ∈ lf f.val := by
            dsimp only [lf]; rw [hreach_f_univ]; exact mem_univ _
          have hfind : ∀ w < n + 2 + C.gates.length,
              (∀ j ∈ allCone (n := n) C w, (gateAt C j).op = GateOp.and) →
              w ≠ u → (⟨u, h1⟩ : Fin n) ∈ lf w →
              ∃ r ∈ allCone (n := n) C w, u ∈ (gateAt C r).inputs := by
            intro w
            induction w using Nat.strongRecOn with
            | ind w ihw =>
              intro hw hcw hwne hmem
              by_cases hw1 : w < n
              · dsimp only [lf] at hmem; rw [(reach_unfold_var GateOp.and C _ w hw1).1] at hmem
                have h1' := congrArg Fin.val (mem_singleton.mp hmem); dsimp at h1'; omega
              · by_cases hw2 : w < n + 2
                · simp [lf, reachS, reachFuel, hw1, hw2] at hmem
                · set q := w - (n + 2); have hq_eq : w = n + 2 + q := by omega
                  have hq_lt : q < C.gates.length := by omega
                  have hpq := reduced_gate_props hred q hq_lt
                  rw [hq_eq] at hcw hmem ⊢
                  have handq := hcw q (by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _)
                  have hun := ((reach_unfold_gate GateOp.and hred (fun _ => false) q hq_lt).1 handq).1
                  change lf (n + 2 + q) = lf _ ∪ lf _ at hun
                  rw [hun] at hmem
                  rcases mem_union.mp hmem with ha | hb
                  · by_cases hqa : (gateAt C q).inputs.getD 0 0 = u
                    · refine ⟨q, by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _, ?_⟩
                      rw [hpq.1, hqa]; simp
                    · obtain ⟨r, hr, hru⟩ := ihw _ (by omega) (by omega)
                        (fun j hj => hcw j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hj))) hqa ha
                      exact ⟨r, by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_left _ hr), hru⟩
                  · by_cases hqb : (gateAt C q).inputs.getD 1 0 = u
                    · refine ⟨q, by rw [allCone_gate hred q hq_lt]; exact mem_insert_self q _, ?_⟩
                      rw [hpq.1, hqb]; simp
                    · obtain ⟨r, hr, hru⟩ := ihw _ (by omega) (by omega)
                        (fun j hj => hcw j (by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hj))) hqb hb
                      exact ⟨r, by rw [allCone_gate hred q hq_lt]; exact mem_insert_of_mem (mem_union_right _ hr), hru⟩
          obtain ⟨r, hr, hru⟩ := hfind f.val f.isLt hno_or_in_f (Ne.symm huf) hmem_lf
          exact ⟨r, hr, Or.inr ⟨h1, hru⟩⟩
      · right; refine ⟨r, by rw [hB_all]; exact mem_filter.mpr ⟨mem_range.mpr hr, handr⟩, Or.inl rfl⟩
    exact hlam_sub f.val f.isLt hf_ok u1 u2 (hin_f u1 hu1 hok1) (hin_f u2 hu2 hok2)
  obtain ⟨ht_ok, ht_ev⟩ := orTerms_eval hred t.val t.isLt htne_n htne_n1
  let allSets : Finset (Finset (Fin n)) := (orTerms (n := n) C t.val).image lf
  let L : Finset (Finset (Fin n)) := allSets.filter (fun P => ∀ Q ∈ allSets, Q ⊆ P → Q = P)
  have hall_props : ∀ P ∈ allSets, P.Nonempty ∧
      ∀ Q ∈ allSets, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q := by
    intro P hP
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hP
    have hu1 := ht_ok u hu
    have hu_ok : u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and := by
      by_cases h1 : u < n
      · exact Or.inl h1
      · right; exact ⟨u - (n + 2), by omega, by omega, hu1.2.2.2 _ (by omega)⟩
    refine ⟨Finset.card_pos.mp (by have := htight_node u hu1.1 hu_ok; omega), fun Q hQ => ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hQ
    have hv1 := ht_ok v hv
    have hv_ok : v < n ∨ ∃ j < C.gates.length, v = n + 2 + j ∧ (gateAt C j).op = GateOp.and := by
      by_cases h1 : v < n
      · exact Or.inl h1
      · right; exact ⟨v - (n + 2), by omega, by omega, hv1.2.2.2 _ (by omega)⟩
    exact hlaminar u v hu1.1 hv1.1 hu_ok hv_ok
  have hmin_ex : ∀ P ∈ allSets, ∃ Q ∈ L, Q ⊆ P := by
    intro P hP
    let below := allSets.filter (fun Q => Q ⊆ P)
    have hne : below.Nonempty := ⟨P, mem_filter.mpr ⟨hP, Subset.rfl⟩⟩
    obtain ⟨Q, hQ, hQmin⟩ := exists_min_image below Finset.card hne
    have ⟨hQall, hQsub⟩ := mem_filter.mp hQ
    refine ⟨Q, mem_filter.mpr ⟨hQall, fun R hR hRQ => ?_⟩, hQsub⟩
    have hRbel : R ∈ below := mem_filter.mpr ⟨hR, Subset.trans hRQ hQsub⟩
    exact eq_of_subset_of_card_le hRQ (hQmin R hRbel)
  have hL_disj : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hne
    have ⟨hPall, hPmin⟩ := mem_filter.mp hP
    have ⟨hQall, hQmin⟩ := mem_filter.mp hQ
    rcases (hall_props P hPall).2 Q hQall with h1 | h2 | h3
    · exact False.elim (hne (hQmin P hPall h1))
    · exact False.elim (hne (hPmin Q hQall h2).symm)
    · exact h3
  have hL_ne : ∀ P ∈ L, P.Nonempty := fun P hP => (hall_props P (mem_filter.mp hP).1).1
  have hL_ev : ∀ x : Fin n → Bool, g x = true ↔ ∃ P ∈ L, ∀ i ∈ P, x i = true := by
    intro x
    rw [← (hft x).2, ht_ev x]
    constructor
    · rintro ⟨u, hu, hvu⟩
      have hu1 := ht_ok u hu
      have hu_ok : u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and := by
        by_cases h1 : u < n
        · exact Or.inl h1
        · right; exact ⟨u - (n + 2), by omega, by omega, hu1.2.2.2 _ (by omega)⟩
      have hev := (and_only_eval hred u hu1.1 hu1.2.1 hu1.2.2.1 (hand_or_free u hu1.1 hu_ok) (fun _ => false) x).mp hvu
      obtain ⟨Q, hQL, hQsub⟩ := hmin_ex (lf u) (mem_image_of_mem lf hu)
      exact ⟨Q, hQL, fun i hi => hev i (hQsub hi)⟩
    · rintro ⟨Q, hQL, hQx⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_filter.mp hQL).1
      have hu1 := ht_ok u hu
      have hu_ok : u < n ∨ ∃ j < C.gates.length, u = n + 2 + j ∧ (gateAt C j).op = GateOp.and := by
        by_cases h1 : u < n
        · exact Or.inl h1
        · right; exact ⟨u - (n + 2), by omega, by omega, hu1.2.2.2 _ (by omega)⟩
      exact ⟨u, hu, (and_only_eval hred u hu1.1 hu1.2.1 hu1.2.2.1 (hand_or_free u hu1.1 hu_ok) (fun _ => false) x).mpr hQx⟩
  have hL_card : L.card = c := by
    have hle1 : c ≤ L.card := by
      let pick : Finset (Fin n) → Fin n := fun P => if h : P.Nonempty then h.choose else ⟨0, by omega⟩
      let S : Finset (Fin n) := L.image pick
      have hSc : S.card ≤ L.card := card_image_le
      have hS_cert : ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false := by
        intro x hx
        apply Bool.eq_false_iff.mpr
        intro hgt
        rw [hL_ev x] at hgt
        obtain ⟨P, hPL, hPx⟩ := hgt
        have hPne := hL_ne P hPL
        have hmem_pick : pick P ∈ P := by dsimp only [pick]; split_ifs; exact hPne.choose_spec
        have h1 := hPx (pick P) hmem_pick
        have h2 := hx (pick P) (mem_image_of_mem pick hPL)
        rw [h1] at h2; exact Bool.noConfusion h2
      exact le_trans (hc_lb S hS_cert) hSc
    have hle2 : L.card ≤ c := by
      have hmem_c : c ∈ {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
          ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} := by
        apply Nat.sInf_mem
        refine ⟨n, Finset.univ, by simp, fun x hx => ?_⟩
        have hx0 : x = zeroVec n := by funext i; exact hx i (mem_univ i)
        rw [hx0]; exact h0
      obtain ⟨S, hSc, hS⟩ := hmem_c
      have hhit : ∀ P ∈ L, ∃ i ∈ P, i ∈ S := by
        intro P hPL
        by_contra hno
        push Not at hno
        let x : Fin n → Bool := fun i => decide (i ∈ P)
        have hxS : ∀ i ∈ S, x i = false := fun i hi => by
          have hnotP : i ∉ P := fun hP => hno i hP hi
          simp [x, hnotP]
        have hgx := hS x hxS
        have hgt : g x = true := (hL_ev x).mpr ⟨P, hPL, fun i hi => by simp [x, hi]⟩
        rw [hgt] at hgx; exact Bool.noConfusion hgx
      let fhit : Finset (Fin n) → Fin n := fun P =>
        if h : P ∈ L then Classical.choose (hhit P h) else ⟨0, by omega⟩
      have hfhit_mem : ∀ P ∈ L, fhit P ∈ P ∧ fhit P ∈ S := by
        intro P hPL
        dsimp only [fhit]; split_ifs
        exact Classical.choose_spec (hhit P hPL)
      have hfhit_inj : Set.InjOn fhit (L : Set (Finset (Fin n))) := by
        intro P hP Q hQ heq
        by_contra hne
        have hdisj := hL_disj P hP Q hQ hne
        have h1 := (hfhit_mem P hP).1
        have h2 := (hfhit_mem Q hQ).1
        rw [heq] at h1
        exact disjoint_left.mp hdisj h1 h2
      have hsub : L.image fhit ⊆ S := by
        intro i hi; obtain ⟨P, hPL, rfl⟩ := mem_image.mp hi; exact (hfhit_mem P hPL).2
      have := card_le_card hsub
      rw [card_image_of_injOn hfhit_inj, hSc] at this
      exact this
    omega
  exact ⟨L, hL_card, hL_ne, hL_disj, hL_ev⟩

private lemma exists_disjoint_dnf_of_tight_or {n : Nat} {g : (Fin n → Bool) → Bool}
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true)
    {C : Circuit} (hred : IsReducedMono n C)
    (hor_cnt : ((Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.or)).card =
      sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
        ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false} - 1)
    (f t : Fin (n + 2 + C.size))
    (hft : ∀ x : Fin n → Bool, val C f.val x = (List.ofFn x).all id ∧ val C t.val x = g x) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    ∃ L : Finset (Finset (Fin n)), L.card = c ∧ (∀ P ∈ L, P.Nonempty) ∧
      (∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q) ∧
      ∀ x : Fin n → Bool, g x = true ↔ ∃ P ∈ L, ∀ i ∈ P, x i = true := by
  dsimp only
  set c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  obtain ⟨hn1, hc1, _, hc_lb⟩ := cert_props h0 h1
  set orGates := (Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.or)
  have htne_n : t.val ≠ n := by
    intro h; obtain ⟨x, hx⟩ := h1; rw [← (hft x).2, h, val_false] at hx; exact Bool.noConfusion hx
  have htne_n1 : t.val ≠ n + 1 := by
    intro h; have ht0 := (hft (zeroVec n)).2; rw [h, val_true, h0] at ht0; exact Bool.noConfusion ht0
  have hreach_t_card : ∀ ch : Nat → Bool, c ≤ (reachS (n := n) GateOp.or C ch t.val).card := by
    intro ch
    apply hc_lb (reachS (n := n) GateOp.or C ch t.val)
    intro x hx
    rw [← (hft x).2]
    exact reachS_sound_or hred ch t.val t.isLt htne_n1 x hx
  have hreach_t_B : ∀ ch : Nat → Bool, reachB (n := n) GateOp.or C ch t.val = orGates := by
    intro ch
    have hsub : reachB (n := n) GateOp.or C ch t.val ⊆ orGates := by
      intro j hj
      have hp := reachB_mem_props GateOp.or hred ch t.val t.isLt j hj
      exact mem_filter.mpr ⟨mem_range.mpr hp.1, hp.2.2⟩
    apply eq_of_subset_of_card_le hsub
    have hbd := reach_set_bound GateOp.or hred ch C.gates.length {t.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt⟩)
    simp only [singleton_biUnion, card_singleton] at hbd
    have h1 := hreach_t_card ch
    omega
  have hno_and_above_or : ∀ j ∈ allCone (n := n) C t.val, (gateAt C j).op = GateOp.and →
      ∀ r ∈ allCone (n := n) C (n + 2 + j), (gateAt C r).op = GateOp.and := by
    by_contra hbad
    push Not at hbad
    let bad := (allCone (n := n) C t.val).filter (fun j => (gateAt C j).op = GateOp.and ∧
      ((allCone (n := n) C (n + 2 + j)).filter (fun r => (gateAt C r).op ≠ GateOp.and)).card ≠ 0)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨j, hj, handj, r, hr, hner⟩ := hbad
      refine ⟨j, mem_filter.mpr ⟨hj, handj, ?_⟩⟩
      exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hner⟩⟩)
    let j0 := bad.min' hbad_ne
    have hj0_mem : j0 ∈ bad := min'_mem bad hbad_ne
    have ⟨hj0_cone, hj0_and, hj0_bad_pos⟩ := mem_filter.mp hj0_mem
    obtain ⟨r0, hr0_filt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hj0_bad_pos)
    have ⟨hr0_cone, hr0_ne⟩ := mem_filter.mp hr0_filt
    have hj0_ne_or : (gateAt C j0).op ≠ GateOp.or := by rw [hj0_and]; intro h; exact GateOp.noConfusion h
    have hj0_lt : j0 < C.gates.length := (allCone_mem_le hred t.val t.isLt j0 hj0_cone).1
    have hp0 := reduced_gate_props hred j0 hj0_lt
    set a := (gateAt C j0).inputs.getD 0 0
    set b := (gateAt C j0).inputs.getD 1 0
    have htrans_cone : ∀ w < n + 2 + C.gates.length, ∀ r ∈ allCone (n := n) C w,
        ∀ u ∈ allCone (n := n) C (n + 2 + r), u ∈ allCone (n := n) C w := by
      intro w; induction w using Nat.strongRecOn with | ind w ihw =>
      intro hw r hr u hu
      by_cases h1 : w < n + 2
      · rw [allCone_lt hred w h1] at hr; exact False.elim (notMem_empty r hr)
      · set m := w - (n + 2); have hm_eq : w = n + 2 + m := by omega
        have hm_lt : m < C.gates.length := by omega
        have hpm := reduced_gate_props hred m hm_lt
        rw [hm_eq, allCone_gate hred m hm_lt] at hr ⊢
        rcases mem_insert.mp hr with rfl | h
        · rw [allCone_gate hred m hm_lt] at hu; exact hu
        · rcases mem_union.mp h with ha | hb
          · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) r ha u hu))
          · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) r hb u hu))
    obtain ⟨ch, hch⟩ := exists_ch_reaching GateOp.or hred t.val t.isLt j0 hj0_cone
    have hr0_ab : r0 ∈ allCone (n := n) C a ∨ r0 ∈ allCone (n := n) C b := by
      rw [allCone_gate hred j0 hj0_lt] at hr0_cone
      rcases mem_insert.mp hr0_cone with rfl | h
      · exact False.elim (hr0_ne hj0_and)
      · exact mem_union.mp h
    have hex_chU : ∃ chU : Nat → Bool,
        (reachB (n := n) GateOp.or C chU a).Nonempty ∨ (reachB (n := n) GateOp.or C chU b).Nonempty := by
      have hmk : ∀ u < n + 2 + j0, r0 ∈ allCone (n := n) C u →
          ∃ chU : Nat → Bool, (reachB (n := n) GateOp.or C chU u).Nonempty := by
        intro u hu hr0u
        have hr0_lt := (allCone_mem_le hred u (by omega) r0 hr0u).1
        have hor_r0 : (gateAt C r0).op = GateOp.or := by
          rcases hred.2.2.1 r0 hr0_lt with h | h
          · exact False.elim (hr0_ne h)
          · exact h
        obtain ⟨chU, hchU⟩ := exists_ch_reaching GateOp.or hred u (by omega) r0 hr0u
        obtain ⟨_, _, hU3, _⟩ := frontierFuel_props GateOp.or hred chU (r0 + 1) C.gates.length (by omega) {u} (by
          intro w hw; rw [mem_singleton.mp hw]; exact ⟨by omega, by omega⟩)
        refine ⟨chU, r0, ?_⟩
        have hsu : ({u} : Finset Nat).biUnion (reachB (n := n) GateOp.or C chU) = reachB (n := n) GateOp.or C chU u :=
          singleton_biUnion
        rw [← hsu, hU3]
        apply mem_union_left
        exact mem_biUnion.mpr ⟨n + 2 + r0, hchU, by
          rw [((reach_unfold_gate GateOp.or hred chU r0 hr0_lt).1 hor_r0).2]
          exact mem_insert_self r0 _⟩
      rcases hr0_ab with hra | hrb
      · obtain ⟨chU, hne⟩ := hmk a hp0.2.2.1 hra; exact ⟨chU, Or.inl hne⟩
      · obtain ⟨chU, hne⟩ := hmk b hp0.2.2.2.1 hrb; exact ⟨chU, Or.inr hne⟩
    obtain ⟨chU, hchU_ne⟩ := hex_chU
    let ch0 : Nat → Bool := fun r => if j0 + 1 ≤ r then ch r else if r = j0 then false else chU r
    let ch1 : Nat → Bool := fun r => if j0 + 1 ≤ r then ch r else if r = j0 then true else chU r
    let F := frontierFuel (n := n) GateOp.or C ch (j0 + 1) C.gates.length {t.val}
    have hF_ch0 : frontierFuel (n := n) GateOp.or C ch0 (j0 + 1) C.gates.length {t.val} = F :=
      frontierFuel_ch_indep GateOp.or hred ch0 ch (j0 + 1) (fun r hr => by dsimp only [ch0]; rw [if_pos hr]) C.gates.length (by omega) {t.val}
    have hF_ch1 : frontierFuel (n := n) GateOp.or C ch1 (j0 + 1) C.gates.length {t.val} = F :=
      frontierFuel_ch_indep GateOp.or hred ch1 ch (j0 + 1) (fun r hr => by dsimp only [ch1]; rw [if_pos hr]) C.gates.length (by omega) {t.val}
    obtain ⟨hF1, hF2_0, hF3_0, hF4_0⟩ := frontierFuel_props GateOp.or hred ch0 (j0 + 1) C.gates.length (by omega) {t.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt⟩)
    obtain ⟨_, hF2_1, hF3_1, hF4_1⟩ := frontierFuel_props GateOp.or hred ch1 (j0 + 1) C.gates.length (by omega) {t.val} (by
      intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt⟩)
    rw [hF_ch0] at hF1 hF2_0 hF3_0 hF4_0
    rw [singleton_biUnion] at hF2_0 hF3_0 hF4_0
    rw [hreach_t_B ch0] at hF3_0 hF4_0
    rw [hF_ch1] at hF2_1 hF3_1 hF4_1
    rw [singleton_biUnion] at hF2_1 hF3_1 hF4_1
    rw [hreach_t_B ch1] at hF3_1 hF4_1
    let F' := F.erase (n + 2 + j0)
    have hF'_lt : ∀ w ∈ F', w < n + 2 + j0 ∧ w < n + 2 + C.gates.length := by
      intro w hw; have h1 := hF1 w (mem_of_mem_erase hw); have hne := (mem_erase.mp hw).1; omega
    have hagree_below : ∀ (c1 c2 : Nat → Bool), (∀ r < j0, c1 r = c2 r) →
        ∀ u < n + 2 + j0, u < n + 2 + C.gates.length →
          reachFuel (n := n) GateOp.or C c1 (u + 1) u = reachFuel (n := n) GateOp.or C c2 (u + 1) u := by
      intro c1 c2 hag u
      induction u using Nat.strongRecOn with
      | ind u ihu =>
        intro hult huc
        by_cases h1 : u < n
        · simp [reachFuel, h1]
        · by_cases h2 : u < n + 2
          · simp [reachFuel, h1, h2]
          · set m := u - (n + 2); have hm_lt : m < C.gates.length := by omega
            have hm_lt0 : m < j0 := by omega
            have hpm := reduced_gate_props hred m hm_lt
            have hfa0 := reachFuel_eq GateOp.or hred c1 ((gateAt C m).inputs.getD 0 0) (by omega) u ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
            have hfa1 := reachFuel_eq GateOp.or hred c2 ((gateAt C m).inputs.getD 0 0) (by omega) u ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
            have hfb0 := reachFuel_eq GateOp.or hred c1 ((gateAt C m).inputs.getD 1 0) (by omega) u ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
            have hfb1 := reachFuel_eq GateOp.or hred c2 ((gateAt C m).inputs.getD 1 0) (by omega) u ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
            simp only [reachFuel, h1, h2, ↓reduceDIte]
            have hsub : u - (n + 2) = m := rfl
            rw [hsub, hfa0, hfa1, hfb0, hfb1,
                ihu ((gateAt C m).inputs.getD 0 0) (by omega) (by omega) (by omega),
                ihu ((gateAt C m).inputs.getD 1 0) (by omega) (by omega) (by omega), hag m hm_lt0]
    have hF'_same : F'.biUnion (reachB (n := n) GateOp.or C ch0) = F'.biUnion (reachB (n := n) GateOp.or C ch1) := by
      apply biUnion_congr rfl; intro w hw
      exact congrArg Prod.snd (hagree_below ch0 ch1 (fun r hr => by dsimp only [ch0, ch1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]) w (hF'_lt w hw).1 (hF'_lt w hw).2)
    have hB_side : ∀ (chX : Nat → Bool) (u : Nat), u < n + 2 + j0 →
        (chX j0 = false ∧ u = a ∨ chX j0 = true ∧ u = b) →
        frontierFuel (n := n) GateOp.or C chX (j0 + 1) C.gates.length {t.val} = F →
        Disjoint (F'.biUnion (reachB (n := n) GateOp.or C chX)) (reachB (n := n) GateOp.or C chX u) ∧
        F'.biUnion (reachB (n := n) GateOp.or C chX) ∪ reachB (n := n) GateOp.or C chX u =
          orGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
      intro chX u hu_lt hchu hFX
      obtain ⟨_, hFX2, hFX3, hFX4⟩ := frontierFuel_props GateOp.or hred chX (j0 + 1) C.gates.length (by omega) {t.val} (by
        intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt⟩)
      rw [hFX] at hFX2 hFX3 hFX4
      rw [singleton_biUnion] at hFX2 hFX3 hFX4
      rw [hreach_t_B chX] at hFX3 hFX4
      have hF_un : F = insert (n + 2 + j0) F' := (insert_erase hch).symm
      have hS_u : (F' ∪ {u}).biUnion (reachS (n := n) GateOp.or C chX) = reachS (n := n) GateOp.or C chX t.val := by
        rw [← hFX2, hF_un, biUnion_insert, union_biUnion, singleton_biUnion]
        rw [((reach_unfold_gate GateOp.or hred chX j0 hj0_lt).2 hj0_ne_or).1]
        rcases hchu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rw [h1]; simp only [↓reduceIte]; exact union_comm _ _
        · rw [h1]; simp only [Bool.true_eq_false, ↓reduceIte]; exact union_comm _ _
      have hB_u_eq : (F' ∪ {u}).biUnion (reachB (n := n) GateOp.or C chX) = F.biUnion (reachB (n := n) GateOp.or C chX) := by
        rw [hF_un, biUnion_insert, union_biUnion, singleton_biUnion]
        rw [((reach_unfold_gate GateOp.or hred chX j0 hj0_lt).2 hj0_ne_or).2]
        rcases hchu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rw [h1]; simp only [↓reduceIte]; exact union_comm _ _
        · rw [h1]; simp only [Bool.true_eq_false, ↓reduceIte]; exact union_comm _ _
      have hB_sub : F.biUnion (reachB (n := n) GateOp.or C chX) ⊆ orGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
        intro j hj; obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
        have h1 := reachB_mem_props GateOp.or hred chX w (hF1 w hw).2 j hjw
        have h2 := (hF1 w hw).1
        have hne_j : j ≠ j0 := fun h => by subst h; exact hj0_ne_or h1.2.2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h1.1, h1.2.2⟩, by omega⟩
      have hB_eq : F.biUnion (reachB (n := n) GateOp.or C chX) = orGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
        apply Subset.antisymm hB_sub
        intro j hj
        have ⟨hjo, hlt⟩ := mem_filter.mp hj
        rw [hFX3] at hjo
        rcases mem_union.mp hjo with h | h
        · exact h
        · exfalso; exact hlt (mem_filter.mp h).2
      have hfilt_sum : (orGates.filter (fun j => j0 + 1 ≤ j)).card +
          (orGates.filter (fun j => ¬ j0 + 1 ≤ j)).card = c - 1 := by
        rw [card_filter_split, hor_cnt]
      have hu_not : u ∉ F' := by
        intro huF
        have hu : F' ∪ {u} = F' := union_eq_left.mpr (singleton_subset_iff.mpr huF)
        have hbd := reach_set_bound GateOp.or hred chX j0 F' hF'_lt
        have hS_u' : F'.biUnion (reachS (n := n) GateOp.or C chX) = reachS (n := n) GateOp.or C chX t.val := by
          rw [← hu]; exact hS_u
        have hB_u' : F'.biUnion (reachB (n := n) GateOp.or C chX) = orGates.filter (fun j => ¬ j0 + 1 ≤ j) := by
          rw [← hu, hB_u_eq, hB_eq]
        rw [hS_u', hB_u'] at hbd
        have hcard_t := hreach_t_card chX
        have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
        rw [card_singleton] at hFX4
        omega
      have hdisj_u : Disjoint F' {u} := disjoint_singleton_right.mpr hu_not
      refine ⟨?_, by
        have hbu := hB_u_eq.trans hB_eq
        rw [union_biUnion, singleton_biUnion] at hbu
        exact hbu⟩
      by_contra hint
      have hstr := reach_strict_of_inter_B GateOp.or hred chX j0 F' {u} (by
        intro w hw; rcases mem_union.mp hw with h | h
        · exact hF'_lt w h
        · rw [mem_singleton.mp h]; exact ⟨hu_lt, by omega⟩) hdisj_u (by simpa [singleton_biUnion] using hint)
      rw [hS_u, hB_u_eq, hB_eq] at hstr
      have hcard_t := hreach_t_card chX
      have hF'_card : F'.card + 1 = F.card := card_erase_add_one hch
      have hu_card : (F' ∪ {u}).card = F'.card + 1 := by rw [card_union_of_disjoint hdisj_u, card_singleton]
      rw [card_singleton] at hFX4
      omega
    obtain ⟨hdisj_a, hun_a⟩ := hB_side ch0 a hp0.2.2.1 (Or.inl ⟨by simp [ch0], rfl⟩) hF_ch0
    obtain ⟨hdisj_b, hun_b⟩ := hB_side ch1 b hp0.2.2.2.1 (Or.inr ⟨by simp [ch1], rfl⟩) hF_ch1
    have hBa_eq_Bb : reachB (n := n) GateOp.or C ch0 a = reachB (n := n) GateOp.or C ch1 b := by
      rw [← hF'_same] at hdisj_b hun_b
      ext j
      constructor
      · intro hj
        have hnot : j ∉ F'.biUnion (reachB (n := n) GateOp.or C ch0) := disjoint_right.mp hdisj_a hj
        have hin : j ∈ orGates.filter (fun r => ¬ j0 + 1 ≤ r) := by rw [← hun_a]; exact mem_union_right _ hj
        rw [← hun_b] at hin
        rcases mem_union.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
      · intro hj
        have hnot : j ∉ F'.biUnion (reachB (n := n) GateOp.or C ch0) := disjoint_right.mp hdisj_b hj
        have hin : j ∈ orGates.filter (fun r => ¬ j0 + 1 ≤ r) := by rw [← hun_b]; exact mem_union_right _ hj
        rw [← hun_a] at hin
        rcases mem_union.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
    have hBa_nonempty : (reachB (n := n) GateOp.or C ch0 a).Nonempty := by
      have ha_eqU : reachB (n := n) GateOp.or C ch0 a = reachB (n := n) GateOp.or C chU a :=
        congrArg Prod.snd (hagree_below ch0 chU (fun r hr => by dsimp only [ch0]; rw [if_neg (by omega), if_neg (by omega)]) a hp0.2.2.1 (by omega))
      have hb_eqU : reachB (n := n) GateOp.or C ch1 b = reachB (n := n) GateOp.or C chU b :=
        congrArg Prod.snd (hagree_below ch1 chU (fun r hr => by dsimp only [ch1]; rw [if_neg (by omega), if_neg (by omega)]) b hp0.2.2.2.1 (by omega))
      rcases hchU_ne with hnea | hneb
      · rw [ha_eqU]; exact hnea
      · rw [hBa_eq_Bb, hb_eqU]; exact hneb
    have ha_is_or : ∃ ja < C.gates.length, a = n + 2 + ja ∧ (gateAt C ja).op = GateOp.or ∧
        ja ∈ reachB (n := n) GateOp.or C ch0 a := by
      by_cases ha1 : a < n
      · rw [(reach_unfold_var GateOp.or C ch0 a ha1).2] at hBa_nonempty
        exact False.elim (Finset.not_nonempty_empty hBa_nonempty)
      · have hja_lt : a - (n + 2) < C.gates.length := by omega
        have ha_eq : a = n + 2 + (a - (n + 2)) := by omega
        rcases hred.2.2.1 (a - (n + 2)) hja_lt with handa | hora
        · exfalso
          obtain ⟨r, hrB⟩ := hBa_nonempty
          have hr_props := reachB_mem_props GateOp.or hred ch0 a (by omega) r hrB
          have hr_cone : r ∈ allCone (n := n) C (n + 2 + (a - (n + 2))) := by
            have hsub : ∀ w < n + 2 + C.gates.length,
                reachB (n := n) GateOp.or C ch0 w ⊆ allCone (n := n) C w := by
              intro w; induction w using Nat.strongRecOn with | ind w ihw =>
              intro hw j hj
              by_cases h1 : w < n
              · rw [(reach_unfold_var GateOp.or C ch0 w h1).2] at hj; exact False.elim (notMem_empty j hj)
              · by_cases h2 : w < n + 2
                · simp [reachB, reachFuel, h1, h2] at hj
                · set q := w - (n + 2); have hq_eq : w = n + 2 + q := by omega
                  have hq_lt : q < C.gates.length := by omega
                  have hpq := reduced_gate_props hred q hq_lt
                  rw [hq_eq, allCone_gate hred q hq_lt]; rw [hq_eq] at hj
                  by_cases hop : (gateAt C q).op = GateOp.or
                  · rw [((reach_unfold_gate GateOp.or hred ch0 q hq_lt).1 hop).2] at hj
                    rcases mem_insert.mp hj with rfl | h
                    · exact mem_insert_self q _
                    · rcases mem_union.mp h with h1 | h2
                      · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) h1))
                      · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) h2))
                  · rw [((reach_unfold_gate GateOp.or hred ch0 q hq_lt).2 hop).2] at hj
                    split_ifs at hj
                    · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) hj))
                    · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) hj))
            rw [← ha_eq]; exact hsub a (by omega) hrB
          have ha_in_cone : a - (n + 2) ∈ allCone (n := n) C a := by
            rw [show allCone (n := n) C a = allCone (n := n) C (n + 2 + (a - (n + 2))) from congrArg (allCone (n := n) C) ha_eq,
              allCone_gate hred _ hja_lt]
            exact mem_insert_self _ _
          have hja_cone : a - (n + 2) ∈ allCone (n := n) C t.val :=
            htrans_cone t.val t.isLt j0 hj0_cone (a - (n + 2)) (by
              rw [allCone_gate hred j0 hj0_lt]; exact mem_insert_of_mem (mem_union_left _ ha_in_cone))
          have hja_bad : a - (n + 2) ∈ bad :=
            mem_filter.mpr ⟨hja_cone, handa, Nat.ne_of_gt (Finset.card_pos.mpr ⟨r,
              mem_filter.mpr ⟨hr_cone, by rw [hr_props.2.2]; intro h; exact GateOp.noConfusion h⟩⟩)⟩
          have hmin := min'_le bad (a - (n + 2)) hja_bad
          have := hp0.2.2.1; omega
        · refine ⟨a - (n + 2), hja_lt, ha_eq, hora, ?_⟩
          rw [show reachB (n := n) GateOp.or C ch0 a = reachB (n := n) GateOp.or C ch0 (n + 2 + (a - (n + 2))) from congrArg _ ha_eq,
            ((reach_unfold_gate GateOp.or hred ch0 (a - (n + 2)) hja_lt).1 hora).2]
          exact mem_insert_self _ _
    have hb_is_or : ∃ jb < C.gates.length, b = n + 2 + jb ∧ (gateAt C jb).op = GateOp.or ∧
        jb ∈ reachB (n := n) GateOp.or C ch1 b := by
      have hBb_nonempty : (reachB (n := n) GateOp.or C ch1 b).Nonempty := hBa_eq_Bb ▸ hBa_nonempty
      by_cases hb1 : b < n
      · rw [(reach_unfold_var GateOp.or C ch1 b hb1).2] at hBb_nonempty
        exact False.elim (Finset.not_nonempty_empty hBb_nonempty)
      · have hjb_lt : b - (n + 2) < C.gates.length := by omega
        have hb_eq : b = n + 2 + (b - (n + 2)) := by omega
        rcases hred.2.2.1 (b - (n + 2)) hjb_lt with handb | horb
        · exfalso
          obtain ⟨r, hrB⟩ := hBb_nonempty
          have hr_props := reachB_mem_props GateOp.or hred ch1 b (by omega) r hrB
          have hr_cone : r ∈ allCone (n := n) C (n + 2 + (b - (n + 2))) := by
            have hsub : ∀ w < n + 2 + C.gates.length,
                reachB (n := n) GateOp.or C ch1 w ⊆ allCone (n := n) C w := by
              intro w; induction w using Nat.strongRecOn with | ind w ihw =>
              intro hw j hj
              by_cases h1 : w < n
              · rw [(reach_unfold_var GateOp.or C ch1 w h1).2] at hj; exact False.elim (notMem_empty j hj)
              · by_cases h2 : w < n + 2
                · simp [reachB, reachFuel, h1, h2] at hj
                · set q := w - (n + 2); have hq_eq : w = n + 2 + q := by omega
                  have hq_lt : q < C.gates.length := by omega
                  have hpq := reduced_gate_props hred q hq_lt
                  rw [hq_eq, allCone_gate hred q hq_lt]; rw [hq_eq] at hj
                  by_cases hop : (gateAt C q).op = GateOp.or
                  · rw [((reach_unfold_gate GateOp.or hred ch1 q hq_lt).1 hop).2] at hj
                    rcases mem_insert.mp hj with rfl | h
                    · exact mem_insert_self q _
                    · rcases mem_union.mp h with h1 | h2
                      · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) h1))
                      · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) h2))
                  · rw [((reach_unfold_gate GateOp.or hred ch1 q hq_lt).2 hop).2] at hj
                    split_ifs at hj
                    · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) hj))
                    · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) hj))
            rw [← hb_eq]; exact hsub b (by omega) hrB
          have hb_in_cone : b - (n + 2) ∈ allCone (n := n) C b := by
            rw [show allCone (n := n) C b = allCone (n := n) C (n + 2 + (b - (n + 2))) from congrArg (allCone (n := n) C) hb_eq,
              allCone_gate hred _ hjb_lt]
            exact mem_insert_self _ _
          have hjb_cone : b - (n + 2) ∈ allCone (n := n) C t.val :=
            htrans_cone t.val t.isLt j0 hj0_cone (b - (n + 2)) (by
              rw [allCone_gate hred j0 hj0_lt]; exact mem_insert_of_mem (mem_union_right _ hb_in_cone))
          have hjb_bad : b - (n + 2) ∈ bad :=
            mem_filter.mpr ⟨hjb_cone, handb, Nat.ne_of_gt (Finset.card_pos.mpr ⟨r,
              mem_filter.mpr ⟨hr_cone, by rw [hr_props.2.2]; intro h; exact GateOp.noConfusion h⟩⟩)⟩
          have hmin := min'_le bad (b - (n + 2)) hjb_bad
          have := hp0.2.2.2.1; omega
        · refine ⟨b - (n + 2), hjb_lt, hb_eq, horb, ?_⟩
          rw [show reachB (n := n) GateOp.or C ch1 b = reachB (n := n) GateOp.or C ch1 (n + 2 + (b - (n + 2))) from congrArg _ hb_eq,
            ((reach_unfold_gate GateOp.or hred ch1 (b - (n + 2)) hjb_lt).1 horb).2]
          exact mem_insert_self _ _
    obtain ⟨ja, _, ha_eq, _, hja_mem⟩ := ha_is_or
    obtain ⟨jb, _, hb_eq, _, hjb_mem⟩ := hb_is_or
    have hja_in_b : ja ∈ reachB (n := n) GateOp.or C ch1 b := hBa_eq_Bb ▸ hja_mem
    have hjb_in_a : jb ∈ reachB (n := n) GateOp.or C ch0 a := hBa_eq_Bb.symm ▸ hjb_mem
    have hle1 := (reachB_mem_props GateOp.or hred ch1 b (by omega) ja hja_in_b).2.1
    have hle2 := (reachB_mem_props GateOp.or hred ch0 a (by omega) jb hjb_in_a).2.1
    have hab_eq : a = b := by omega
    exact hp0.2.1 hab_eq
  obtain ⟨ht_ok, ht_ev⟩ := orTerms_eval hred t.val t.isLt htne_n htne_n1
  have horTerms_in_cone : ∀ w < n + 2 + C.gates.length, ∀ u ∈ orTerms (n := n) C w,
      ∀ j, u = n + 2 + j → j ∈ allCone (n := n) C w := by
    intro w; induction w using Nat.strongRecOn with | ind w ihw =>
    intro hw u hu j huj
    by_cases h1 : w < n + 2
    · have : orTerms (n := n) C w = {w} := by simp [orTerms, orTermsFuel, h1]
      rw [this] at hu; rw [mem_singleton.mp hu] at huj; omega
    · set m := w - (n + 2); have hm_eq : w = n + 2 + m := by omega
      have hm_lt : m < C.gates.length := by omega
      have hpm := reduced_gate_props hred m hm_lt
      have hsub : n + 2 + m - (n + 2) = m := by omega
      have hnot : ¬ n + 2 + m < n + 2 := by omega
      rw [hm_eq, allCone_gate hred m hm_lt]
      rw [hm_eq] at hu
      by_cases hor : (gateAt C m).op = GateOp.or
      · have hfa := orTermsFuel_eq hred ((gateAt C m).inputs.getD 0 0) (by omega) (n + 2 + m) ((gateAt C m).inputs.getD 0 0 + 1) (by omega) (by omega)
        have hfb := orTermsFuel_eq hred ((gateAt C m).inputs.getD 1 0) (by omega) (n + 2 + m) ((gateAt C m).inputs.getD 1 0 + 1) (by omega) (by omega)
        have hot : orTerms (n := n) C (n + 2 + m) =
            orTerms (n := n) C ((gateAt C m).inputs.getD 0 0) ∪
            orTerms (n := n) C ((gateAt C m).inputs.getD 1 0) := by
          conv_lhs => unfold orTerms; simp only [orTermsFuel, hnot, ↓reduceIte, hsub, hor]
          rw [hfa, hfb]; rfl
        rw [hot] at hu
        rcases mem_union.mp hu with ha | hb
        · exact mem_insert_of_mem (mem_union_left _ (ihw _ (by omega) (by omega) u ha j huj))
        · exact mem_insert_of_mem (mem_union_right _ (ihw _ (by omega) (by omega) u hb j huj))
      · have hot : orTerms (n := n) C (n + 2 + m) = {n + 2 + m} := by
          simp only [orTerms, orTermsFuel, hnot, ↓reduceIte, hsub, hor, ↓reduceIte]
        rw [hot] at hu
        have heq : j = m := by have := mem_singleton.mp hu; omega
        subst heq; exact mem_insert_self m _
  have horTerms_card : (orTerms (n := n) C t.val).card ≤ c := by
    have hcard_aux : ∀ k : Nat, ∀ W : Finset Nat,
        (∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length) →
        (W.biUnion (orTerms (n := n) C)).card ≤ W.card + ((Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card := by
      intro k; induction k with
      | zero =>
        intro W hW
        have heq : W.biUnion (orTerms (n := n) C) = W := by
          ext u; simp only [mem_biUnion]
          constructor
          · rintro ⟨w, hw, hu⟩
            have h1 := (hW w hw).1
            have : orTerms (n := n) C w = {w} := by simp [orTerms, orTermsFuel, h1]
            rw [this] at hu; rw [mem_singleton.mp hu]; exact hw
          · intro hu; refine ⟨u, hu, ?_⟩
            have h1 := (hW u hu).1
            have : orTerms (n := n) C u = {u} := by simp [orTerms, orTermsFuel, h1]
            rw [this]; exact mem_singleton_self u
        rw [heq]; omega
      | succ k ihk =>
        intro W hW
        set m := n + 2 + k
        by_cases hm : m ∈ W
        · have hk_lt : k < C.gates.length := by have := (hW m hm).2; omega
          have hpk := reduced_gate_props hred k hk_lt
          by_cases hor : (gateAt C k).op = GateOp.or
          · let W' := W.erase m ∪ {(gateAt C k).inputs.getD 0 0, (gateAt C k).inputs.getD 1 0}
            have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
              intro w hw; rcases mem_union.mp hw with h | h
              · have h1 := hW w (mem_of_mem_erase h); have hne := (mem_erase.mp h).1; omega
              · rcases mem_insert.mp h with rfl | h2
                · exact ⟨hpk.2.2.1, by omega⟩
                · rw [mem_singleton.mp h2]; exact ⟨hpk.2.2.2.1, by omega⟩
            have hot_m : orTerms (n := n) C m =
                orTerms (n := n) C ((gateAt C k).inputs.getD 0 0) ∪
                orTerms (n := n) C ((gateAt C k).inputs.getD 1 0) := by
              have hfa := orTermsFuel_eq hred ((gateAt C k).inputs.getD 0 0) (by omega) m ((gateAt C k).inputs.getD 0 0 + 1) (by omega) (by omega)
              have hfb := orTermsFuel_eq hred ((gateAt C k).inputs.getD 1 0) (by omega) m ((gateAt C k).inputs.getD 1 0 + 1) (by omega) (by omega)
              have hsub : m - (n + 2) = k := by omega
              have hnot : ¬ m < n + 2 := by omega
              conv_lhs => unfold orTerms; simp only [orTermsFuel, hnot, ↓reduceIte, hsub, hor]
              rw [hfa, hfb]; rfl
            have hun_eq : W'.biUnion (orTerms (n := n) C) = W.biUnion (orTerms (n := n) C) := by
              ext u; simp only [W', mem_biUnion, mem_union, mem_erase, mem_insert, mem_singleton]
              constructor
              · rintro ⟨w, (⟨_, hw⟩ | (rfl | rfl)), hu⟩
                · exact ⟨w, hw, hu⟩
                · exact ⟨m, hm, by rw [hot_m]; exact mem_union_left _ hu⟩
                · exact ⟨m, hm, by rw [hot_m]; exact mem_union_right _ hu⟩
              · rintro ⟨w, hw, hu⟩
                by_cases hwm : w = m
                · subst hwm; rw [hot_m] at hu
                  rcases mem_union.mp hu with h1 | h2
                  · exact ⟨_, Or.inr (Or.inl rfl), h1⟩
                  · exact ⟨_, Or.inr (Or.inr rfl), h2⟩
                · exact ⟨w, Or.inl ⟨hwm, hw⟩, hu⟩
            have hih := ihk W' hW'
            rw [hun_eq] at hih
            have hW'c : W'.card ≤ W.card + 1 := by
              have h1 := card_union_le (W.erase m) {(gateAt C k).inputs.getD 0 0, (gateAt C k).inputs.getD 1 0}
              have h2 := card_erase_add_one hm
              have h3 : ({(gateAt C k).inputs.getD 0 0, (gateAt C k).inputs.getD 1 0} : Finset Nat).card = 2 := card_pair hpk.2.1
              dsimp only [W']
              omega
            have hor_eq : ((Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card + 1 =
                ((Finset.range (k + 1)).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card := by
              have hkn : k ∉ (Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or) := by
                intro h; simp only [mem_filter, mem_range] at h; omega
              have hun : (Finset.range (k + 1)).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or) =
                  insert k ((Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)) := by
                ext j; simp only [mem_filter, mem_range, mem_insert]
                constructor
                · rintro ⟨hlt, h2⟩; by_cases hjk : j = k; exact Or.inl hjk; exact Or.inr ⟨by omega, h2⟩
                · rintro (rfl | ⟨hlt, h2⟩); exact ⟨by omega, hk_lt, hor⟩; exact ⟨by omega, h2⟩
              rw [hun, card_insert_of_notMem hkn]
            omega
          · let W' := W.erase m
            have hW' : ∀ w ∈ W', w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
              intro w hw; have h1 := hW w (mem_of_mem_erase hw); have hne := (mem_erase.mp hw).1; omega
            have hot_m : orTerms (n := n) C m = {m} := by
              have hsub : m - (n + 2) = k := by omega
              have hnot : ¬ m < n + 2 := by omega
              simp only [orTerms, orTermsFuel, hnot, ↓reduceIte, hsub, hor, ↓reduceIte]
            have hun_eq : W.biUnion (orTerms (n := n) C) = insert m (W'.biUnion (orTerms (n := n) C)) := by
              ext u; simp only [W', mem_insert, mem_biUnion, mem_erase]
              constructor
              · rintro ⟨w, hw, hu⟩
                by_cases hwm : w = m
                · subst hwm; rw [hot_m] at hu; exact Or.inl (mem_singleton.mp hu)
                · exact Or.inr ⟨w, ⟨hwm, hw⟩, hu⟩
              · rintro (rfl | ⟨w, ⟨_, hw⟩, hu⟩)
                · exact ⟨m, hm, by rw [hot_m]; exact mem_singleton_self m⟩
                · exact ⟨w, hw, hu⟩
            have hih := ihk W' hW'
            have h1 := card_insert_le m (W'.biUnion (orTerms (n := n) C))
            have h2 := card_erase_add_one hm
            have hor_le : ((Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card ≤
                ((Finset.range (k + 1)).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card := by
              apply card_le_card; intro j hj; simp only [mem_filter, mem_range] at hj ⊢; exact ⟨by omega, hj.2⟩
            have hW'c : W'.card + 1 = W.card := h2
            rw [hun_eq]; omega
        · have hW' : ∀ w ∈ W, w < n + 2 + k ∧ w < n + 2 + C.gates.length := by
            intro w hw; have h1 := hW w hw; have hne : w ≠ m := fun h => hm (h ▸ hw); omega
          have hih := ihk W hW'
          have hor_le : ((Finset.range k).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card ≤
              ((Finset.range (k + 1)).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or)).card := by
            apply card_le_card; intro j hj; simp only [mem_filter, mem_range] at hj ⊢; exact ⟨by omega, hj.2⟩
          omega
    have h1 := hcard_aux C.gates.length {t.val} (by intro w hw; rw [mem_singleton.mp hw]; exact ⟨t.isLt, t.isLt⟩)
    simp only [singleton_biUnion, card_singleton] at h1
    have hfilt_eq : (Finset.range C.gates.length).filter (fun j => j < C.gates.length ∧ (gateAt C j).op = GateOp.or) = orGates := by
      ext j; simp only [orGates, mem_filter, mem_range]; constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩
    rw [hfilt_eq, hor_cnt] at h1
    omega
  let lf : Nat → Finset (Fin n) := reachS (n := n) GateOp.and C (fun _ => false)
  have hu_cone : ∀ u ∈ orTerms (n := n) C t.val,
      ∀ r ∈ allCone (n := n) C u, (gateAt C r).op = GateOp.and := by
    intro u hu r hr
    have hu1 := ht_ok u hu
    by_cases h1 : u < n + 2
    · rw [allCone_lt hred u h1] at hr; exact False.elim (notMem_empty r hr)
    · set j := u - (n + 2)
      have hj_eq : u = n + 2 + j := by omega
      have handj := hu1.2.2.2 j hj_eq
      have hj_in := horTerms_in_cone t.val t.isLt u hu j hj_eq
      rw [hj_eq] at hr
      exact hno_and_above_or j hj_in handj r hr
  let L : Finset (Finset (Fin n)) := (orTerms (n := n) C t.val).image lf
  have hL_ev : ∀ x : Fin n → Bool, g x = true ↔ ∃ P ∈ L, ∀ i ∈ P, x i = true := by
    intro x
    rw [← (hft x).2, ht_ev x]
    constructor
    · rintro ⟨u, hu, hvu⟩
      have hu1 := ht_ok u hu
      exact ⟨lf u, mem_image_of_mem lf hu,
        (and_only_eval hred u hu1.1 hu1.2.1 hu1.2.2.1 (hu_cone u hu) (fun _ => false) x).mp hvu⟩
    · rintro ⟨P, hPL, hPx⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hPL
      have hu1 := ht_ok u hu
      exact ⟨u, hu, (and_only_eval hred u hu1.1 hu1.2.1 hu1.2.2.1 (hu_cone u hu) (fun _ => false) x).mpr hPx⟩
  have hL_ne : ∀ P ∈ L, P.Nonempty := by
    intro P hPL
    by_contra hemp
    have hPe : P = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hgt : g (zeroVec n) = true := (hL_ev (zeroVec n)).mpr ⟨P, hPL, fun i hi => by rw [hPe] at hi; exact False.elim (notMem_empty i hi)⟩
    rw [h0] at hgt; exact Bool.noConfusion hgt
  have hL_le : L.card ≤ c := le_trans card_image_le horTerms_card
  have hL_ge : c ≤ L.card := by
    let pick : Finset (Fin n) → Fin n := fun P => if h : P.Nonempty then h.choose else ⟨0, by omega⟩
    let S : Finset (Fin n) := L.image pick
    have hSc : S.card ≤ L.card := card_image_le
    have hS_cert : ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro hgt
      rw [hL_ev x] at hgt
      obtain ⟨P, hPL, hPx⟩ := hgt
      have hPne := hL_ne P hPL
      have hmem_pick : pick P ∈ P := by dsimp only [pick]; split_ifs; exact hPne.choose_spec
      have h1 := hPx (pick P) hmem_pick
      have h2 := hx (pick P) (mem_image_of_mem pick hPL)
      rw [h1] at h2; exact Bool.noConfusion h2
    exact le_trans (hc_lb S hS_cert) hSc
  have hL_card : L.card = c := by omega
  have hL_disj : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hne
    by_contra hint
    obtain ⟨i0, hi0P, hi0Q⟩ := not_disjoint_iff.mp hint
    let rest := (L.erase P).erase Q
    let pick : Finset (Fin n) → Fin n := fun R => if h : R.Nonempty then h.choose else ⟨0, by omega⟩
    let S : Finset (Fin n) := insert i0 (rest.image pick)
    have hS_cert : ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro hgt
      rw [hL_ev x] at hgt
      obtain ⟨R, hRL, hRx⟩ := hgt
      by_cases hRP : R = P
      · subst hRP; have h1 := hRx i0 hi0P; have h2 := hx i0 (mem_insert_self _ _); rw [h1] at h2; exact Bool.noConfusion h2
      · by_cases hRQ : R = Q
        · subst hRQ; have h1 := hRx i0 hi0Q; have h2 := hx i0 (mem_insert_self _ _); rw [h1] at h2; exact Bool.noConfusion h2
        · have hR_rest : R ∈ rest := mem_erase.mpr ⟨hRQ, mem_erase.mpr ⟨hRP, hRL⟩⟩
          have hRne := hL_ne R hRL
          have hmem_pick : pick R ∈ R := by dsimp only [pick]; split_ifs; exact hRne.choose_spec
          have h1 := hRx (pick R) hmem_pick
          have h2 := hx (pick R) (mem_insert_of_mem (mem_image_of_mem pick hR_rest))
          rw [h1] at h2; exact Bool.noConfusion h2
    have hQ_er : Q ∈ L.erase P := mem_erase.mpr ⟨hne.symm, hQ⟩
    have hrest_c : rest.card + 2 = L.card := by
      have h1 := card_erase_add_one hQ_er
      have h2 := card_erase_add_one hP
      dsimp only [rest]
      omega
    have hSc : S.card ≤ c - 1 := by
      have h1 := card_insert_le i0 (rest.image pick)
      have h2 : (rest.image pick).card ≤ rest.card := card_image_le
      dsimp only [S]
      omega
    have hclb := hc_lb S hS_cert
    omega
  exact ⟨L, hL_card, hL_ne, hL_disj, hL_ev⟩

end BranchTree

section BuildDisjointDnf

private def appendGate (op : GateOp) (n0 : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨op, [a, b]⟩], n0 + gs.length)

private def chainOp (op : GateOp) (n0 : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let p := appendGate op n0 gs acc w
    chainOp op n0 p.1 p.2 ws

private lemma appendGate_spec {n : Nat} {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    (gs : List Gate) (a b : Nat)
    (hf2 : FanInTwo ⟨gs, 0⟩) (hrb : ReadsBack (n + 2) ⟨gs, 0⟩)
    (ha : a < n + 2 + gs.length) (hb : b < n + 2 + gs.length) :
    let p := appendGate op (n + 2) gs a b
    FanInTwo ⟨p.1, 0⟩ ∧ ReadsBack (n + 2) ⟨p.1, 0⟩ ∧ p.1.length = gs.length + 1 ∧
    p.2 < n + 2 + p.1.length ∧ (∃ ext, p.1 = gs ++ ext) ∧
    (∀ x : Fin n → Bool, val ⟨p.1, 0⟩ p.2 x =
      if op = GateOp.and then (val ⟨gs, 0⟩ a x && val ⟨gs, 0⟩ b x)
      else (val ⟨gs, 0⟩ a x || val ⟨gs, 0⟩ b x)) := by
  dsimp only
  refine ⟨?_, ?_, by simp [appendGate], by simp [appendGate], ⟨[⟨op, [a, b]⟩], rfl⟩, ?_⟩
  · intro g hg
    simp only [appendGate, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact hf2 g h
    · exact ⟨by rcases hop with rfl | rfl <;> simp, by simp⟩
  · intro j hj i hi
    simp only [appendGate, gateAt, List.length_append, List.length_singleton] at hj hi
    by_cases hjl : j < gs.length
    · have hget : (gs ++ [(⟨op, [a, b]⟩ : Gate)]).getD j (⟨GateOp.or, []⟩ : Gate) =
          gs.getD j (⟨GateOp.or, []⟩ : Gate) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
      rw [hget] at hi; exact hrb j hjl i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hget : (gs ++ [(⟨op, [a, b]⟩ : Gate)]).getD gs.length (⟨GateOp.or, []⟩ : Gate) =
          (⟨op, [a, b]⟩ : Gate) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      rw [hget] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x
    simp only [appendGate, val, Circuit.wires]
    rw [show n + 2 + gs.length = (inpList x).length + gs.length by rw [inpList_length], foldl_wires_last]
    rcases hop with rfl | rfl <;> simp [GateOp.eval]

private lemma val_prefix_ext {n : Nat} (gs ext : List Gate) (w : Nat) (hw : w < n + 2 + gs.length)
    (x : Fin n → Bool) :
    val ⟨gs ++ ext, 0⟩ w x = val ⟨gs, 0⟩ w x := by
  unfold val Circuit.wires
  exact foldl_wires_prefix gs ext (inpList x) w (by rw [inpList_length]; exact hw)

private lemma chainOp_spec {n : Nat} {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    (ws : List Nat) (gs : List Gate) (acc : Nat)
    (hf2 : FanInTwo ⟨gs, 0⟩) (hrb : ReadsBack (n + 2) ⟨gs, 0⟩)
    (hacc : acc < n + 2 + gs.length) (hws : ∀ w ∈ ws, w < n + 2 + gs.length) :
    let p := chainOp op (n + 2) gs acc ws
    FanInTwo ⟨p.1, 0⟩ ∧ ReadsBack (n + 2) ⟨p.1, 0⟩ ∧ p.1.length = gs.length + ws.length ∧
    p.2 < n + 2 + p.1.length ∧ (∃ ext, p.1 = gs ++ ext) ∧
    (∀ x : Fin n → Bool, val ⟨p.1, 0⟩ p.2 x = true ↔
      if op = GateOp.and then
        (val ⟨gs, 0⟩ acc x = true ∧ ∀ w ∈ ws, val ⟨gs, 0⟩ w x = true)
      else
        (val ⟨gs, 0⟩ acc x = true ∨ ∃ w ∈ ws, val ⟨gs, 0⟩ w x = true)) := by
  dsimp only
  induction ws generalizing gs acc with
  | nil =>
    dsimp only [chainOp]
    refine ⟨hf2, hrb, by simp, hacc, ⟨[], by simp⟩, fun x => ?_⟩
    rcases hop with rfl | rfl <;> simp
  | cons w ws ih =>
    dsimp only [chainOp]
    have hw : w < n + 2 + gs.length := hws w List.mem_cons_self
    obtain ⟨hf1, hrb1, hlen1, hlt1, ⟨ext1, hext1⟩, hev1⟩ := appendGate_spec hop gs acc w hf2 hrb hacc hw
    have hws' : ∀ u ∈ ws, u < n + 2 + (appendGate op (n + 2) gs acc w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); omega
    obtain ⟨hf2', hrb2, hlen2, hlt2, ⟨ext2, hext2⟩, hev2⟩ := ih _ _ hf1 hrb1 hlt1 hws'
    refine ⟨hf2', hrb2, by rw [hlen2, hlen1, List.length_cons]; omega, hlt2,
      ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, fun x => ?_⟩
    rw [hev2 x]
    have hpref : ∀ u < n + 2 + gs.length, val ⟨(appendGate op (n + 2) gs acc w).1, 0⟩ u x = val ⟨gs, 0⟩ u x := by
      intro u hu; rw [hext1]; exact val_prefix_ext gs ext1 u hu x
    rcases hop with rfl | rfl
    · simp only [↓reduceIte, hev1 x, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨ha, hwv⟩, hrest⟩
        refine ⟨ha, fun u hu => ?_⟩
        rcases hu with rfl | hur
        · exact hwv
        · rw [← hpref u (hws u (List.mem_cons_of_mem w hur))]; exact hrest u hur
      · rintro ⟨ha, hall⟩
        refine ⟨⟨ha, hall w (Or.inl rfl)⟩, fun u hu => ?_⟩
        rw [hpref u (hws u (List.mem_cons_of_mem w hu))]; exact hall u (Or.inr hu)
    · simp only [reduceCtorEq, ↓reduceIte, hev1 x, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((ha | hwv) | ⟨u, hu, huv⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨w, Or.inl rfl, hwv⟩
        · exact Or.inr ⟨u, Or.inr hu, by rw [← hpref u (hws u (List.mem_cons_of_mem w hu))]; exact huv⟩
      · rintro (ha | ⟨u, rfl | hu, huv⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr huv)
        · exact Or.inr ⟨u, hu, by rw [hpref u (hws u (List.mem_cons_of_mem w hu))]; exact huv⟩

private noncomputable def buildProducts {n : Nat} : List Gate → List (Finset (Fin n)) → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, P :: rest =>
    match P.toList.map Fin.val with
    | [] => buildProducts gs rest
    | a :: ws =>
      let p := chainOp GateOp.and (n + 2) gs a ws
      let r := buildProducts p.1 rest
      (r.1, p.2 :: r.2)

private lemma buildProducts_spec {n : Nat} (Ps : List (Finset (Fin n))) (gs : List Gate)
    (hf2 : FanInTwo ⟨gs, 0⟩) (hrb : ReadsBack (n + 2) ⟨gs, 0⟩)
    (hne : ∀ P ∈ Ps, P.Nonempty) :
    let res := buildProducts (n := n) gs Ps
    FanInTwo ⟨res.1, 0⟩ ∧ ReadsBack (n + 2) ⟨res.1, 0⟩ ∧
    res.1.length = gs.length + (Ps.map (fun P => P.card - 1)).sum ∧
    res.2.length = Ps.length ∧
    (∀ w ∈ res.2, w < n + 2 + res.1.length) ∧
    (∃ ext, res.1 = gs ++ ext) ∧
    (∀ (k : Nat) (hk : k < Ps.length) (x : Fin n → Bool),
      val ⟨res.1, 0⟩ (res.2.getD k 0) x = true ↔ ∀ i ∈ Ps[k], x i = true) := by
  dsimp only
  induction Ps generalizing gs with
  | nil =>
    dsimp only [buildProducts]
    refine ⟨hf2, hrb, by simp, rfl, by simp, ⟨[], by simp⟩, fun k hk => by simp at hk⟩
  | cons P rest ih =>
    dsimp only [buildProducts]
    have hPne : P.Nonempty := hne P List.mem_cons_self
    have hlen_l : (P.toList.map Fin.val).length = P.card := by simp
    have hPpos : 0 < P.card := Finset.card_pos.mpr hPne
    cases hl : P.toList.map Fin.val with
    | nil => rw [hl] at hlen_l; simp at hlen_l; omega
    | cons a ws =>
      dsimp only
      have hall_lt : ∀ u ∈ a :: ws, u < n + 2 + gs.length := by
        intro u hu
        rw [← hl, List.mem_map] at hu
        obtain ⟨i, _, rfl⟩ := hu
        omega
      have ha_lt : a < n + 2 + gs.length := hall_lt a List.mem_cons_self
      have hws_lt : ∀ u ∈ ws, u < n + 2 + gs.length := fun u hu => hall_lt u (List.mem_cons_of_mem a hu)
      obtain ⟨hf1, hrb1, hlen1, hlt1, ⟨ext1, hext1⟩, hev1⟩ :=
        chainOp_spec (Or.inl rfl) ws gs a hf2 hrb ha_lt hws_lt
      obtain ⟨hf2', hrb2, hlen2, hlen_w, hw_lt, ⟨ext2, hext2⟩, hev2⟩ :=
        ih _ hf1 hrb1 (fun Q hQ => hne Q (List.mem_cons_of_mem P hQ))
      have hws_len : ws.length = P.card - 1 := by rw [hl] at hlen_l; simp at hlen_l; omega
      refine ⟨hf2', hrb2, by rw [hlen2, hlen1, hws_len, List.map_cons, List.sum_cons]; omega,
        by simp [hlen_w], ?_, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · have : (chainOp GateOp.and (n + 2) gs a ws).1.length ≤ (buildProducts (n := n) (chainOp GateOp.and (n + 2) gs a ws).1 rest).1.length := by
            rw [hext2, List.length_append]; omega
          omega
        · exact hw_lt w hwr
      · intro k hk x
        cases k with
        | zero =>
          simp only [List.getD_cons_zero, List.getElem_cons_zero]
          rw [hext2, val_prefix_ext _ ext2 _ hlt1 x, hev1 x]
          simp only [↓reduceIte]
          constructor
          · rintro ⟨hav, hwsv⟩ i hi
            have him : i.val ∈ a :: ws := by rw [← hl]; exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
            rcases List.mem_cons.mp him with hia | hiw
            · rw [← val_var ⟨gs, 0⟩ i x, hia]; exact hav
            · rw [← val_var ⟨gs, 0⟩ i x]; exact hwsv i.val hiw
          · intro hall
            have hmem_P : ∀ u ∈ a :: ws, val ⟨gs, 0⟩ u x = true := by
              intro u hu
              rw [← hl, List.mem_map] at hu
              obtain ⟨i, hi, rfl⟩ := hu
              rw [val_var]; exact hall i (Finset.mem_toList.mp hi)
            exact ⟨hmem_P a List.mem_cons_self, fun u hu => hmem_P u (List.mem_cons_of_mem a hu)⟩
        | succ k' =>
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          exact hev2 k' (by simp at hk; omega) x

private lemma budget_of_disjoint_dnf {n : Nat} {g : (Fin n → Bool) → Bool}
    (c : Nat) (hc1 : 1 ≤ c) (L : Finset (Finset (Fin n)))
    (hL_card : L.card = c) (hL_ne : ∀ P ∈ L, P.Nonempty)
    (hL_disj : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q)
    (hL_ev : ∀ x : Fin n → Bool, g x = true ↔ ∃ P ∈ L, ∀ i ∈ P, x i = true) :
    Budget n g (n + c - 2) := by
  let Ps : List (Finset (Fin n)) := L.toList
  have hPs_len : Ps.length = c := by simp [Ps, hL_card]
  have hPs_nodup : Ps.Nodup := Finset.nodup_toList L
  have hPs_ne : ∀ P ∈ Ps, P.Nonempty := fun P hP => hL_ne P (Finset.mem_toList.mp hP)
  obtain ⟨hf1, hrb1, hlen1, hlen_w, hw_lt, _, hev1⟩ :=
    buildProducts_spec Ps [] (fun _ h => False.elim (List.not_mem_nil h)) (fun j hj => by simp at hj) hPs_ne
  set p1 := buildProducts (n := n) [] Ps
  cases hws : p1.2 with
  | nil => rw [hws] at hlen_w; simp [hPs_len] at hlen_w; omega
  | cons w0 ws =>
    have hw0_lt : w0 < n + 2 + p1.1.length := hw_lt w0 (by rw [hws]; exact List.mem_cons_self)
    have hws_lt : ∀ w ∈ ws, w < n + 2 + p1.1.length := fun w hw => hw_lt w (by rw [hws]; exact List.mem_cons_of_mem w0 hw)
    obtain ⟨hf2, hrb2, hlen2, hlt2, ⟨ext2, hext2⟩, hev2⟩ :=
      chainOp_spec (Or.inr rfl) ws p1.1 w0 hf1 hrb1 hw0_lt hws_lt
    set p2 := chainOp GateOp.or (n + 2) p1.1 w0 ws
    let rem : Finset (Fin n) := Finset.univ \ L.biUnion id
    let remWs : List Nat := rem.toList.map Fin.val
    let allAndWs : List Nat := ws ++ remWs
    have hw0_lt2 : w0 < n + 2 + p2.1.length := by omega
    have hallAnd_lt : ∀ w ∈ allAndWs, w < n + 2 + p2.1.length := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · have := hws_lt w h1; omega
      · rw [List.mem_map] at h2; obtain ⟨i, _, rfl⟩ := h2; omega
    obtain ⟨hf3, hrb3, hlen3, hlt3, ⟨ext3, hext3⟩, hev3⟩ :=
      chainOp_spec (Or.inl rfl) allAndWs p2.1 w0 hf2 hrb2 hw0_lt2 hallAnd_lt
    set p3 := chainOp GateOp.and (n + 2) p2.1 w0 allAndWs
    have hsum_P : (Ps.map (fun P => P.card - 1)).sum + c = (L.biUnion id).card := by
      have hbi : (L.biUnion id).card = ∑ P ∈ L, P.card :=
        card_biUnion (fun P hP Q hQ hne => hL_disj P hP Q hQ hne)
      have hlist_sum : (Ps.map (fun P => P.card - 1)).sum = ∑ P ∈ L, (P.card - 1) := by
        simpa [Ps] using (Finset.sum_toList L (fun P => P.card - 1)).symm
      rw [hbi, hlist_sum, ← hL_card]
      have h1 : (∑ P ∈ L, (P.card - 1)) + L.card = ∑ P ∈ L, P.card := by
        have hsum1 : L.card = ∑ _P ∈ L, 1 := by simp
        rw [hsum1, ← sum_add_distrib]
        apply sum_congr rfl
        intro P hP
        have hpos : 1 ≤ P.card := Finset.card_pos.mpr (hL_ne P hP)
        omega
      exact h1
    have hrem_card : rem.card + (L.biUnion id).card = n := by
      have h1 : rem.card = n - (L.biUnion id).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h2 : (L.biUnion id).card ≤ n := by
        calc (L.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card := card_le_card (subset_univ _)
          _ = n := by simp
      omega
    have hws_len : ws.length = c - 1 := by rw [hws] at hlen_w; simp [hPs_len] at hlen_w; omega
    have hsz_eq : p3.1.length = n + c - 2 := by
      have hrem_len : remWs.length = rem.card := by simp [remWs]
      have hall_len : allAndWs.length = ws.length + remWs.length := List.length_append
      simp only [List.length_nil, Nat.zero_add] at hlen1
      omega
    have ht_lt3 : p2.2 < n + 2 + p3.1.length := by
      have : p2.1.length ≤ p3.1.length := by rw [hlen3]; omega
      omega
    refine ⟨⟨p3.1, 0⟩, hf3, hrb3, le_of_eq hsz_eq, ⟨p3.2, hlt3⟩, ⟨p2.2, ht_lt3⟩, fun x => ?_⟩
    have hmem_w : ∀ k (hk : k < Ps.length), val ⟨p1.1, 0⟩ (p1.2.getD k 0) x = true ↔ ∀ i ∈ Ps[k], x i = true :=
      fun k hk => hev1 k hk x
    have hpref12 : ∀ w ∈ p1.2, val ⟨p2.1, 0⟩ w x = val ⟨p1.1, 0⟩ w x := fun w hw => by
      rw [hext2]; exact val_prefix_ext p1.1 ext2 w (hw_lt w hw) x
    have hpref23 : ∀ w < n + 2 + p2.1.length, val ⟨p3.1, 0⟩ w x = val ⟨p2.1, 0⟩ w x := fun w hw => by
      rw [hext3]; exact val_prefix_ext p2.1 ext3 w hw x
    have ht_ev : val ⟨p3.1, 0⟩ p2.2 x = g x := by
      rw [hpref23 p2.2 hlt2]
      have hiff : val ⟨p2.1, 0⟩ p2.2 x = true ↔ g x = true := by
        rw [hev2 x, hL_ev x]
        simp only [reduceCtorEq, ↓reduceIte]
        constructor
        · rintro (hw0 | ⟨w, hww, hwv⟩)
          · have h0lt : 0 < Ps.length := by omega
            have hget0 : p1.2.getD 0 0 = w0 := by rw [hws]; rfl
            rw [← hget0, hmem_w 0 h0lt] at hw0
            exact ⟨Ps[0], Finset.mem_toList.mp (List.getElem_mem h0lt), hw0⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hww
            have hidx' : idx + 1 < Ps.length := by omega
            have hget : p1.2.getD (idx + 1) 0 = ws[idx] := by
              rw [hws]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            rw [← hget, hmem_w (idx + 1) hidx'] at hwv
            exact ⟨Ps[idx + 1], Finset.mem_toList.mp (List.getElem_mem hidx'), hwv⟩
        · rintro ⟨P, hPL, hPx⟩
          have hP_in : P ∈ Ps := Finset.mem_toList.mpr hPL
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP_in
          have hvk := (hmem_w k hk).mpr hPx
          cases k with
          | zero =>
            rw [hws] at hvk; exact Or.inl hvk
          | succ k' =>
            have hk' : k' < ws.length := by omega
            have hget : p1.2.getD (k' + 1) 0 = ws[k'] := by
              rw [hws]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
            rw [hget] at hvk
            exact Or.inr ⟨ws[k'], List.getElem_mem hk', hvk⟩
      exact Bool.eq_iff_iff.mpr hiff
    have hf_ev : val ⟨p3.1, 0⟩ p3.2 x = (List.ofFn x).all id := by
      have hiff : val ⟨p3.1, 0⟩ p3.2 x = true ↔ (List.ofFn x).all id = true := by
        rw [hev3 x, all_ofFn_eq_true_iff]
        simp only [↓reduceIte]
        constructor
        · rintro ⟨hw0, hall⟩ i
          by_cases hi : i ∈ L.biUnion id
          · obtain ⟨P, hPL, hiP⟩ := mem_biUnion.mp hi
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hPL)
            cases k with
            | zero =>
              rw [hpref12 w0 (by rw [hws]; exact List.mem_cons_self)] at hw0
              have hget0 : p1.2.getD 0 0 = w0 := by rw [hws]; rfl
              rw [← hget0, hmem_w 0 hk] at hw0
              exact hw0 i hiP
            | succ k' =>
              change k' + 1 < Ps.length at hk
              have hk' : k' < ws.length := by omega
              have hvk := hall ws[k'] (List.mem_append_left _ (List.getElem_mem hk'))
              rw [hpref12 ws[k'] (by rw [hws]; exact List.mem_cons_of_mem w0 (List.getElem_mem hk'))] at hvk
              have hget : p1.2.getD (k' + 1) 0 = ws[k'] := by
                rw [hws]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
              rw [← hget, hmem_w (k' + 1) hk] at hvk
              exact hvk i hiP
          · have hirem : i ∈ rem := mem_sdiff.mpr ⟨mem_univ i, hi⟩
            have hvi := hall i.val (List.mem_append_right _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hirem, rfl⟩))
            rw [val_var] at hvi
            exact hvi
        · intro hall
          refine ⟨?_, fun w hw => ?_⟩
          · rw [hpref12 w0 (by rw [hws]; exact List.mem_cons_self)]
            have h0lt : 0 < Ps.length := by omega
            have hget0 : p1.2.getD 0 0 = w0 := by rw [hws]; rfl
            rw [← hget0, hmem_w 0 h0lt]
            intro i _; exact hall i
          · rcases List.mem_append.mp hw with h1 | h2
            · obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem h1
              rw [hpref12 ws[k'] (by rw [hws]; exact List.mem_cons_of_mem w0 (List.getElem_mem hk'))]
              have hk : k' + 1 < Ps.length := by omega
              have hget : p1.2.getD (k' + 1) 0 = ws[k'] := by
                rw [hws]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
              rw [← hget, hmem_w (k' + 1) hk]
              intro i _; exact hall i
            · rw [List.mem_map] at h2
              obtain ⟨i, _, rfl⟩ := h2
              rw [val_var]; exact hall i
      exact Bool.eq_iff_iff.mpr hiff
    exact ⟨hf_ev, ht_ev⟩

end BuildDisjointDnf

private lemma main_iff (n : Nat) (g : (Fin n → Bool) → Bool)
    (h0 : g (zeroVec n) = false) (h1 : ∃ x, g x = true) :
    let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
      ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
    Budget n g (n + c - 1) ↔ Budget n g (n + c - 2) := by
  dsimp only
  set c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  obtain ⟨hn1, hc1, _, _⟩ := cert_props h0 h1
  constructor
  · rintro ⟨C, hf2, hrb, hsz, f, t, hft⟩
    by_cases hle2 : C.size ≤ n + c - 2
    · exact ⟨C, hf2, hrb, hle2, f, t, hft⟩
    · have hsz_eq : C.size = n + c - 1 := by omega
      have hsub_sz : C.size - 1 = n + c - 2 := by omega
      by_cases hnot : ∃ j < C.gates.length, (gateAt C j).op = GateOp.not
      · obtain ⟨j0, hj0, hnot_j0⟩ := hnot
        exact budget_of_has_not h0 h1 hf2 hrb hsz f t hft j0 hj0 hnot_j0
      · push Not at hnot
        by_cases hdup : ∃ j < C.gates.length, ∃ u < n + 2 + j, ∀ x : Fin n → Bool, val C (n + 2 + j) x = val C u x
        · obtain ⟨j, hj, u, hu, heq⟩ := hdup
          have hb := budget_of_redundant hf2 hrb f t hft j hj u hu heq
          rwa [hsub_sz] at hb
        · push Not at hdup
          have hnoNot : ∀ j < C.gates.length, (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
            intro j hj
            have hmem : gateAt C j ∈ C.gates := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact List.getElem_mem hj
            have h := (hf2 _ hmem).1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases h with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hnot j hj h)
          have hred : IsReducedMono n C := ⟨hf2, hrb, hnoNot, hdup⟩
          have hAT := andTrue_lb hf2 hrb (fun j hj h => False.elim (hnot j hj h)) f t hft
          have hOF := orFalse_lb h0 h1 hf2 hrb (fun j hj h => False.elim (hnot j hj h)) f t hft
          set andGates := (Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.and)
          set orGates := (Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.or)
          have hand_ge : n - 1 ≤ andGates.card := by
            have hsub : andTrueBelow (n := n) C C.gates.length ⊆ andGates := fun j hj => by
              have ⟨h1, _, h3, _⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨h1, h3⟩
            exact le_trans hAT (card_le_card hsub)
          have hor_ge : c - 1 ≤ orGates.card := by
            have hsub : orFalseBelow (n := n) C C.gates.length ⊆ orGates := fun j hj => by
              have ⟨h1, _, h3, _⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨h1, h3⟩
            exact le_trans hOF (card_le_card hsub)
          have hsum_ao : andGates.card + orGates.card = n + c - 1 := by
            have hdisj : Disjoint andGates orGates := by
              rw [disjoint_left]; intro j h1 h2
              have ha := (mem_filter.mp h1).2; have ho := (mem_filter.mp h2).2
              rw [ha] at ho; exact GateOp.noConfusion ho
            have hun : andGates ∪ orGates = Finset.range C.gates.length := by
              ext j; simp only [andGates, orGates, mem_union, mem_filter, mem_range]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h; rcases hnoNot j h with ha | ho
                · exact Or.inl ⟨h, ha⟩
                · exact Or.inr ⟨h, ho⟩
            rw [← card_union_of_disjoint hdisj, hun, card_range]
            exact hsz_eq
          by_cases hand_tight : andGates.card = n - 1
          · obtain ⟨L, hLc, hLne, hLdisj, hLev⟩ :=
              exists_disjoint_dnf_of_tight_and h0 h1 hred hand_tight f t hft
            exact budget_of_disjoint_dnf c hc1 L hLc hLne hLdisj hLev
          · have hor_tight : orGates.card = c - 1 := by omega
            obtain ⟨L, hLc, hLne, hLdisj, hLev⟩ :=
              exists_disjoint_dnf_of_tight_or h0 h1 hred hor_tight f t hft
            exact budget_of_disjoint_dnf c hc1 L hLc hLne hLdisj hLev
  · rintro ⟨C, hf2, hrb, hsz, f, t, hft⟩
    exact ⟨C, hf2, hrb, le_trans hsz (by omega), f, t, hft⟩

end PEqualNP.Outside.L_lib_1591

theorem PEqualNP.Outside.L_lib_1591 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n : Nat) (g : (Fin n → Bool) → Bool),
  let zero := fun _ : Fin n => false
  g zero = false → (∃ x, g x = true) →
  let c := sInf {v : Nat | ∃ S : Finset (Fin n), S.card = v ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = false}
  let budget := fun s : Nat => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧
    C.size ≤ s ∧ ∃ f t : Fin (n+2+C.size), ∀ x : Fin n → Bool,
      let values := C.wires (List.ofFn x ++ [false,true])
      values.getD f.val false = (List.ofFn x).all id ∧ values.getD t.val false = g x
  budget (n+c-1) ↔ budget (n+c-2)) := by
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro n g
  dsimp only
  intro h0 h1
  exact PEqualNP.Outside.L_lib_1591.main_iff n g h0 h1

