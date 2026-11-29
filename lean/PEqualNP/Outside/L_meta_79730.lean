import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79730_aux

open PEqualNP.CircuitLowerBounds

def targetFn (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 4277074666 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

def witnessGates : List Gate :=
  [⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 5]⟩,
   ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [7, 8]⟩]

lemma witness_mono :
    ∀ g ∈ witnessGates,
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_eval :
    ∀ x : Fin 5 → Bool,
      Circuit.eval ⟨witnessGates, 9⟩ (List.ofFn x) = targetFn x := by
  decide

lemma targetFn_depends (v : Fin 5) :
    ∃ x y : Fin 5 → Bool, (∀ u : Fin 5, u ≠ v → x u = y u) ∧ targetFn x ≠ targetFn y := by
  fin_cases v
  · exact ⟨![false, false, false, false, false], ![true, false, false, false, false], by decide, by decide⟩
  · exact ⟨![false, false, true, false, false], ![false, true, true, false, false], by decide, by decide⟩
  · exact ⟨![false, false, false, true, false], ![false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![false, false, true, false, false], ![false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![false, true, false, false, false], ![false, true, false, false, true], by decide, by decide⟩

lemma targetFn_nonconst : ∃ x : Fin 5 → Bool, targetFn x = true := by
  exact ⟨![true, false, false, false, false], by decide⟩

def effInputs (j : ℕ) (g : Gate) : Finset ℕ :=
  match g.op with
  | GateOp.not =>
    match g.inputs with
    | [] => ∅
    | i :: _ => if i < 5 + j then {i} else ∅
  | _ => (g.inputs.filter (fun i => decide (i < 5 + j))).toFinset

lemma effInputs_lt {j : ℕ} {g : Gate} {w : ℕ} (hw : w ∈ effInputs j g) : w < 5 + j := by
  unfold effInputs at hw
  cases h : g.op <;> simp only [h] at hw
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  · cases hi : g.inputs with
    | nil => simp [hi] at hw
    | cons i tl =>
      simp only [hi] at hw
      split_ifs at hw with hlt
      · simp only [Finset.mem_singleton] at hw; subst hw; exact hlt
      · simp at hw
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2

lemma effInputs_card_not {j : ℕ} {g : Gate} (h : g.op = GateOp.not) :
    (effInputs j g).card ≤ 1 := by
  unfold effInputs
  rw [h]
  cases hi : g.inputs with
  | nil => simp
  | cons i tl =>
    dsimp only
    split_ifs <;> simp

lemma effInputs_card_le {j : ℕ} {g : Gate} (h : g.inputs.length ≤ 2) :
    (effInputs j g).card ≤ 2 := by
  unfold effInputs
  cases hop : g.op
  · calc ((g.inputs.filter (fun i => decide (i < 5 + j))).toFinset).card
        ≤ (g.inputs.filter (fun i => decide (i < 5 + j))).length := List.toFinset_card_le _
      _ ≤ g.inputs.length := List.length_filter_le _ _
      _ ≤ 2 := h
  · calc ((g.inputs.filter (fun i => decide (i < 5 + j))).toFinset).card
        ≤ (g.inputs.filter (fun i => decide (i < 5 + j))).length := List.toFinset_card_le _
      _ ≤ g.inputs.length := List.length_filter_le _ _
      _ ≤ 2 := h
  · cases hi : g.inputs with
    | nil => simp
    | cons i tl => dsimp only; split_ifs <;> simp
  · calc ((g.inputs.filter (fun i => decide (i < 5 + j))).toFinset).card
        ≤ (g.inputs.filter (fun i => decide (i < 5 + j))).length := List.toFinset_card_le _
      _ ≤ g.inputs.length := List.length_filter_le _ _
      _ ≤ 2 := h
  · calc ((g.inputs.filter (fun i => decide (i < 5 + j))).toFinset).card
        ≤ (g.inputs.filter (fun i => decide (i < 5 + j))).length := List.toFinset_card_le _
      _ ≤ g.inputs.length := List.length_filter_le _ _
      _ ≤ 2 := h

lemma getD_eq_false_of_le (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma eval_eq_of_effInputs {j : ℕ} {g : Gate} {w1 w2 : List Bool}
    (h1 : w1.length = 5 + j) (h2 : w2.length = 5 + j)
    (hag : ∀ i ∈ effInputs j g, w1.getD i false = w2.getD i false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) =
      g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  cases hop : g.op
  · congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < 5 + j
    · apply hag
      unfold effInputs
      rw [hop]
      simp [hi, hlt]
    · rw [getD_eq_false_of_le w1 i (by omega), getD_eq_false_of_le w2 i (by omega)]
  · congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < 5 + j
    · apply hag
      unfold effInputs
      rw [hop]
      simp [hi, hlt]
    · rw [getD_eq_false_of_le w1 i (by omega), getD_eq_false_of_le w2 i (by omega)]
  · simp only [GateOp.eval]
    cases hin : g.inputs with
    | nil => rfl
    | cons i tl =>
      simp only [List.map_cons, List.headD_cons]
      by_cases hlt : i < 5 + j
      · congr 1
        apply hag
        unfold effInputs
        rw [hop, hin]
        simp [hlt]
      · rw [getD_eq_false_of_le w1 i (by omega), getD_eq_false_of_le w2 i (by omega)]
  · congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < 5 + j
    · apply hag
      unfold effInputs
      rw [hop]
      simp [hi, hlt]
    · rw [getD_eq_false_of_le w1 i (by omega), getD_eq_false_of_le w2 i (by omega)]
  · congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < 5 + j
    · apply hag
      unfold effInputs
      rw [hop]
      simp [hi, hlt]
    · rw [getD_eq_false_of_le w1 i (by omega), getD_eq_false_of_le w2 i (by omega)]

def wiresAux (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresAux_nil (x : List Bool) : wiresAux [] x = x := rfl

lemma wiresAux_append (g1 g2 : List Gate) (x : List Bool) :
    wiresAux (g1 ++ g2) x = wiresAux g2 (wiresAux g1 x) := by
  simp [wiresAux, List.foldl_append]

lemma wiresAux_length (gates : List Gate) (x : List Bool) :
    (wiresAux gates x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp [wiresAux]
  | cons g tl ih =>
    simp only [wiresAux, List.foldl_cons]
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    simp only [wiresAux, List.length_append, List.length_singleton] at h
    simp only [List.length_cons]
    omega

lemma wiresAux_isPrefix (gates : List Gate) (x : List Bool) :
    x <+: wiresAux gates x := by
  induction gates generalizing x with
  | nil => exact List.prefix_refl x
  | cons g tl ih =>
    simp only [wiresAux, List.foldl_cons]
    exact List.IsPrefix.trans (List.prefix_append x _) (ih _)

lemma getD_eq_of_isPrefix {l1 l2 : List Bool} (h : l1 <+: l2) {i : ℕ} (hi : i < l1.length) :
    l2.getD i false = l1.getD i false := by
  rcases h with ⟨t, rfl⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wiresAux_getD_input (gates : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (wiresAux gates x).getD i false = x.getD i false :=
  getD_eq_of_isPrefix (wiresAux_isPrefix gates x) hi

lemma wiresAux_getD_take (gates : List Gate) (x : List Bool) (m : ℕ) {i : ℕ}
    (hi : i < (wiresAux (gates.take m) x).length) :
    (wiresAux gates x).getD i false = (wiresAux (gates.take m) x).getD i false := by
  have hsplit : gates = gates.take m ++ gates.drop m := (List.take_append_drop m gates).symm
  conv_lhs => rw [hsplit, wiresAux_append]
  exact getD_eq_of_isPrefix (wiresAux_isPrefix (gates.drop m) (wiresAux (gates.take m) x)) hi

lemma wiresAux_getD_gate (gates : List Gate) (x : List Bool) {j : ℕ} (hj : j < gates.length) :
    (wiresAux gates x).getD (x.length + j) false =
      (gates.getD j ⟨GateOp.or, []⟩).op.eval
        ((gates.getD j ⟨GateOp.or, []⟩).inputs.map fun i =>
          (wiresAux (gates.take j) x).getD i false) := by
  have htake : gates.take (j + 1) = gates.take j ++ [gates.getD j ⟨GateOp.or, []⟩] := by
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD]
  have hlen : (wiresAux (gates.take (j + 1)) x).length = x.length + j + 1 := by
    rw [wiresAux_length, List.length_take, Nat.min_eq_left (by omega)]
    omega
  rw [wiresAux_getD_take gates x (j + 1) (by omega)]
  rw [htake, wiresAux_append]
  have hstep : wiresAux [gates.getD j ⟨GateOp.or, []⟩] (wiresAux (gates.take j) x) =
      wiresAux (gates.take j) x ++
        [(gates.getD j ⟨GateOp.or, []⟩).op.eval
          ((gates.getD j ⟨GateOp.or, []⟩).inputs.map fun i =>
            (wiresAux (gates.take j) x).getD i false)] := rfl
  rw [hstep]
  have hlenj : (wiresAux (gates.take j) x).length = x.length + j := by
    rw [wiresAux_length, List.length_take, Nat.min_eq_left (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlenj, Nat.sub_self]
  rfl

def reachAux (gates : List Gate) : ℕ → Finset ℕ → Finset ℕ
  | 0, acc => acc
  | m + 1, acc =>
    if m ∈ acc then
      let g := gates.getD m ⟨GateOp.or, []⟩
      let preds := ((effInputs m g).filter (fun w => 5 ≤ w)).image (fun w => w - 5)
      reachAux gates m (acc ∪ preds)
    else
      reachAux gates m acc

lemma subset_reachAux (gates : List Gate) (m : ℕ) (acc : Finset ℕ) :
    acc ⊆ reachAux gates m acc := by
  induction m generalizing acc with
  | zero => exact Finset.Subset.refl _
  | succ m ih =>
    unfold reachAux
    split_ifs
    · exact Finset.Subset.trans Finset.subset_union_left (ih _)
    · exact ih _

lemma reachAux_lt (gates : List Gate) (m B : ℕ) (acc : Finset ℕ)
    (hm : m ≤ B) (hacc : ∀ j ∈ acc, j < B) :
    ∀ j ∈ reachAux gates m acc, j < B := by
  induction m generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold reachAux
    split_ifs
    · dsimp only
      apply ih _ (by omega)
      intro j hj
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hj
      rcases hj with hj | ⟨w, ⟨hw, hw5⟩, rfl⟩
      · exact hacc j hj
      · have hlt := effInputs_lt hw
        omega
    · exact ih acc (by omega) hacc

lemma reachAux_ge_iff (gates : List Gate) (m : ℕ) (acc : Finset ℕ) {j : ℕ} (hj : m ≤ j) :
    j ∈ reachAux gates m acc ↔ j ∈ acc := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih =>
    unfold reachAux
    split_ifs
    · rw [ih _ (by omega)]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro (h | ⟨w, ⟨hw, _⟩, rfl⟩)
        · exact h
        · have hlt := effInputs_lt hw
          omega
      · exact Or.inl
    · exact ih _ (by omega)

lemma reachAux_closed (gates : List Gate) (m : ℕ) (acc : Finset ℕ) :
    ∀ j ∈ reachAux gates m acc, j < m →
      ∀ w ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩), 5 ≤ w →
        w - 5 ∈ reachAux gates m acc := by
  induction m generalizing acc with
  | zero => intro j _ hlt; omega
  | succ m ih =>
    unfold reachAux
    split_ifs with hmem
    · intro j hj hlt w hw hw5
      by_cases hjm : j = m
      · subst hjm
        apply subset_reachAux
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inr ⟨w, ⟨hw, hw5⟩, rfl⟩
      · exact ih _ j hj (by omega) w hw hw5
    · intro j hj hlt w hw hw5
      by_cases hjm : j = m
      · have : j ∈ acc := (reachAux_ge_iff gates m acc (by omega)).mp hj
        rw [hjm] at this
        exact False.elim (hmem this)
      · exact ih _ j hj (by omega) w hw hw5

lemma reachAux_has_parent (gates : List Gate) (k m : ℕ) (acc : Finset ℕ)
    (hinv : ∀ i ∈ acc, i = k ∨ ∃ j ∈ acc, 5 + i ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩)) :
    ∀ i ∈ reachAux gates m acc,
      i = k ∨ ∃ j ∈ reachAux gates m acc, 5 + i ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩) := by
  induction m generalizing acc with
  | zero => exact hinv
  | succ m ih =>
    unfold reachAux
    split_ifs with hmem
    · apply ih
      intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hi
      rcases hi with hi | ⟨w, ⟨hw, hw5⟩, rfl⟩
      · rcases hinv i hi with rfl | ⟨j, hj, hje⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, Finset.mem_union_left _ hj, hje⟩
      · right
        refine ⟨m, Finset.mem_union_left _ hmem, ?_⟩
        have heq : 5 + (w - 5) = w := by omega
        rw [heq]
        exact hw
    · exact ih acc hinv

lemma wiresAux_agree_on_closed {gates1 gates2 : List Gate} {x1 x2 : List Bool} {T : Finset ℕ}
    (hlen : gates1.length = gates2.length) (hx1 : x1.length = 5) (hx2 : x2.length = 5)
    (hclosed : ∀ j ∈ T, ∀ w ∈ effInputs j (gates1.getD j ⟨GateOp.or, []⟩), 5 ≤ w → w - 5 ∈ T)
    (hgates : ∀ j ∈ T, j < gates1.length →
      gates1.getD j ⟨GateOp.or, []⟩ = gates2.getD j ⟨GateOp.or, []⟩)
    (hin : ∀ j ∈ T, ∀ w ∈ effInputs j (gates1.getD j ⟨GateOp.or, []⟩),
      w < 5 → x1.getD w false = x2.getD w false) :
    ∀ j, j ∈ T → j < gates1.length →
      (wiresAux gates1 x1).getD (5 + j) false = (wiresAux gates2 x2).getD (5 + j) false := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjT hjlt
    have hjlt2 : j < gates2.length := by omega
    rw [← hx1, wiresAux_getD_gate gates1 x1 hjlt, hx1]
    rw [← hx2, wiresAux_getD_gate gates2 x2 hjlt2]
    rw [← hgates j hjT hjlt]
    apply eval_eq_of_effInputs (j := j)
    · rw [wiresAux_length, hx1, List.length_take, Nat.min_eq_left (by omega)]
    · rw [wiresAux_length, hx2, List.length_take, Nat.min_eq_left (by omega)]
    · intro w hw
      have hwlt := effInputs_lt hw
      have hlen1 : (wiresAux (gates1.take j) x1).length = 5 + j := by
        rw [wiresAux_length, hx1, List.length_take, Nat.min_eq_left (by omega)]
      have hlen2 : (wiresAux (gates2.take j) x2).length = 5 + j := by
        rw [wiresAux_length, hx2, List.length_take, Nat.min_eq_left (by omega)]
      rw [← wiresAux_getD_take gates1 x1 j (by omega)]
      rw [← wiresAux_getD_take gates2 x2 j (by omega)]
      by_cases hw5 : w < 5
      · rw [wiresAux_getD_input gates1 x1 (by omega), wiresAux_getD_input gates2 x2 (by omega)]
        exact hin j hjT w hw hw5
      · have hwge : 5 ≤ w := by omega
        have hsubT : w - 5 ∈ T := hclosed j hjT w hw hwge
        have hsublt : w - 5 < j := by omega
        have heq : 5 + (w - 5) = w := by omega
        rw [← heq]
        exact ih (w - 5) hsublt hsubT (by omega)

end PEqualNP.Outside.L_meta_79730_aux

theorem PEqualNP.Outside.L_meta_79730 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 4277074666 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 4277074666 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_79730_aux in
  intro gates o hbasis _ heval
  by_cases hlen5 : 5 ≤ gates.length
  · exact ⟨witnessGates, 9, witness_mono, hlen5, witness_eval⟩
  · have hlen4 : gates.length ≤ 4 := by omega
    have ho_ge : 5 ≤ o := by
      by_contra hlt
      push Not at hlt
      have hv : ∃ v : Fin 5, v.val ≠ o := by
        by_cases h0 : o = 0
        · exact ⟨⟨1, by omega⟩, by simp [h0]⟩
        · exact ⟨⟨0, by omega⟩, by simp [Ne.symm h0]⟩
      rcases hv with ⟨v, hvne⟩
      rcases targetFn_depends v with ⟨x, y, hxy, hne⟩
      have hx := heval x
      have hy := heval y
      simp only [Circuit.eval, Circuit.wires] at hx hy
      change (wiresAux gates (List.ofFn x)).getD o false = targetFn x at hx
      change (wiresAux gates (List.ofFn y)).getD o false = targetFn y at hy
      rw [wiresAux_getD_input gates (List.ofFn x) (by simp [hlt])] at hx
      rw [wiresAux_getD_input gates (List.ofFn y) (by simp [hlt])] at hy
      have hget : (List.ofFn x).getD o false = (List.ofFn y).getD o false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true]
        congr 2
        exact hxy ⟨o, hlt⟩ (fun h => hvne (congrArg Fin.val h).symm)
      rw [hget] at hx
      exact hne (hx.symm.trans hy)
    have ho_lt : o < 5 + gates.length := by
      by_contra hge
      push Not at hge
      rcases targetFn_nonconst with ⟨x, hx1⟩
      have hx := heval x
      simp only [Circuit.eval, Circuit.wires] at hx
      change (wiresAux gates (List.ofFn x)).getD o false = targetFn x at hx
      have hwl : (wiresAux gates (List.ofFn x)).length = 5 + gates.length := by
        rw [wiresAux_length, List.length_ofFn]
      rw [getD_eq_false_of_le _ o (by omega)] at hx
      rw [hx1] at hx
      exact Bool.false_ne_true hx
    set k := o - 5 with hk_def
    have hk_lt : k < gates.length := by omega
    have ho_eq : o = 5 + k := by omega
    set T := reachAux gates gates.length {k} with hT_def
    have hkT : k ∈ T := subset_reachAux gates gates.length {k} (Finset.mem_singleton_self k)
    have hT_lt : ∀ j ∈ T, j < gates.length :=
      reachAux_lt gates gates.length gates.length {k} (le_refl _) (by
        intro j hj; simp only [Finset.mem_singleton] at hj; omega)
    have hT_closed : ∀ j ∈ T, ∀ w ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩), 5 ≤ w → w - 5 ∈ T := by
      intro j hj w hw hw5
      exact reachAux_closed gates gates.length {k} j hj (hT_lt j hj) w hw hw5
    by_cases hnot : ∃ q ∈ T, (gates.getD q ⟨GateOp.or, []⟩).op = GateOp.not
    · rcases hnot with ⟨q, hqT, hqnot⟩
      exfalso
      have hused : ∀ v : Fin 5, ∃ j ∈ T, v.val ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩) := by
        intro v
        by_contra hno
        push Not at hno
        rcases targetFn_depends v with ⟨x, y, hxy, hne⟩
        have hag := wiresAux_agree_on_closed (gates1 := gates) (gates2 := gates)
          (x1 := List.ofFn x) (x2 := List.ofFn y) (T := T)
          rfl (by simp) (by simp) hT_closed (fun _ _ _ => rfl)
          (by
            intro j hj w hw hw5
            have hne_v : w ≠ v.val := fun h => hno j hj (h ▸ hw)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw5, dite_true]
            congr 2
            exact hxy ⟨w, hw5⟩ (fun h => hne_v (congrArg Fin.val h)))
          k hkT hk_lt
        have hx := heval x
        have hy := heval y
        simp only [Circuit.eval, Circuit.wires] at hx hy
        change (wiresAux gates (List.ofFn x)).getD o false = targetFn x at hx
        change (wiresAux gates (List.ofFn y)).getD o false = targetFn y at hy
        rw [ho_eq] at hx hy
        exact hne (hx.symm.trans (hag.trans hy))
      have hparent : ∀ i ∈ T, i ≠ k → ∃ j ∈ T, 5 + i ∈ effInputs j (gates.getD j ⟨GateOp.or, []⟩) := by
        intro i hi hne
        have h := reachAux_has_parent gates k gates.length {k} (by
          intro a ha; simp only [Finset.mem_singleton] at ha; exact Or.inl ha) i hi
        rcases h with rfl | h2
        · exact False.elim (hne rfl)
        · exact h2
      set W1 : Finset ℕ := Finset.range 5
      set W2 : Finset ℕ := (T.erase k).image (fun i => 5 + i)
      have hdisj : Disjoint W1 W2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [W1, Finset.mem_range] at hw1
        simp only [W2, Finset.mem_image] at hw2
        rcases hw2 with ⟨i, _, rfl⟩
        omega
      have hsub : W1 ∪ W2 ⊆ T.biUnion (fun j => effInputs j (gates.getD j ⟨GateOp.or, []⟩)) := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_biUnion] at hw ⊢
        rcases hw with hw1 | hw2
        · simp only [W1, Finset.mem_range] at hw1
          exact hused ⟨w, hw1⟩
        · simp only [W2, Finset.mem_image, Finset.mem_erase] at hw2
          rcases hw2 with ⟨i, ⟨hne, hiT⟩, rfl⟩
          exact hparent i hiT hne
      have hcard_union : (W1 ∪ W2).card = 5 + (T.card - 1) := by
        rw [Finset.card_union_of_disjoint hdisj]
        have hW1 : W1.card = 5 := Finset.card_range 5
        have hW2 : W2.card = T.card - 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
          exact Finset.card_erase_of_mem hkT
        omega
      have hcard_le_sum :
          (W1 ∪ W2).card ≤ ∑ j ∈ T, (effInputs j (gates.getD j ⟨GateOp.or, []⟩)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hsum_le :
          ∑ j ∈ T, (effInputs j (gates.getD j ⟨GateOp.or, []⟩)).card ≤ 1 + 2 * (T.card - 1) := by
        rw [← Finset.add_sum_erase _ _ hqT]
        have hq1 : (effInputs q (gates.getD q ⟨GateOp.or, []⟩)).card ≤ 1 :=
          effInputs_card_not hqnot
        have hrest : ∑ j ∈ T.erase q, (effInputs j (gates.getD j ⟨GateOp.or, []⟩)).card ≤
            ∑ _j ∈ T.erase q, 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hjT : j ∈ T := Finset.mem_of_mem_erase hj
          have hjlt : j < gates.length := hT_lt j hjT
          have hmem : gates.getD j ⟨GateOp.or, []⟩ ∈ gates := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
            exact List.getElem_mem hjlt
          exact effInputs_card_le (hbasis _ hmem).2
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hqT] at hrest
        omega
      have hT_card_le : T.card ≤ gates.length := by
        have hsubR : T ⊆ Finset.range gates.length := by
          intro j hj
          exact Finset.mem_range.mpr (hT_lt j hj)
        exact le_trans (Finset.card_le_card hsubR) (by simp)
      have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, hkT⟩
      omega
    · push Not at hnot
      set gates' : List Gate :=
        List.ofFn (fun i : Fin gates.length =>
          if i.val ∈ T then gates.get i else ⟨GateOp.or, []⟩)
      have hlen' : gates'.length = gates.length := List.length_ofFn
      refine ⟨gates', o, ?_, by omega, ?_⟩
      · intro g hg
        simp only [gates', List.mem_ofFn] at hg
        rcases hg with ⟨i, rfl⟩
        split_ifs with hiT
        · have hmem : gates.get i ∈ gates := List.get_mem gates i
          have hb := hbasis _ hmem
          have hne : (gates.get i).op ≠ GateOp.not := by
            have h1 := hnot i.val hiT
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt] at h1
            exact h1
          rcases hb.1 with h1 | h2 | h3
          · exact ⟨Or.inl h1, hb.2⟩
          · exact ⟨Or.inr h2, hb.2⟩
          · exact False.elim (hne h3)
        · simp
      · intro x
        have hag := wiresAux_agree_on_closed (gates1 := gates) (gates2 := gates')
          (x1 := List.ofFn x) (x2 := List.ofFn x) (T := T)
          hlen'.symm (by simp) (by simp) hT_closed
          (by
            intro j hjT hjlt
            simp only [gates', List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjlt, dite_true,
              List.getElem?_eq_getElem hjlt, Option.getD_some, hjT, ite_true]
            rfl)
          (fun _ _ _ _ _ => rfl)
          k hkT hk_lt
        have hx := heval x
        simp only [Circuit.eval, Circuit.wires] at hx ⊢
        change (wiresAux gates' (List.ofFn x)).getD o false = targetFn x
        change (wiresAux gates (List.ofFn x)).getD o false = targetFn x at hx
        rw [ho_eq] at hx ⊢
        exact hag.symm.trans hx
