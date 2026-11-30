import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98167

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma run_nil (x : List Bool) : run [] x = x := rfl

lemma run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x =
      run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

lemma run_append (gs hs : List Gate) (x : List Bool) :
    run (gs ++ hs) x = run hs (run gs x) := by
  unfold run
  rw [List.foldl_append]

lemma run_prefix (gs : List Gate) (x : List Bool) :
    ∃ ys, run gs x = x ++ ys ∧ ys.length = gs.length := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
      obtain ⟨ys, heq, hlen⟩ :=
        ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
      refine ⟨g.op.eval (g.inputs.map fun i => x.getD i false) :: ys, ?_, ?_⟩
      · rw [run_cons, heq]
        simp only [List.append_assoc, List.singleton_append]
      · simp [hlen]

lemma run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  obtain ⟨ys, heq, hlen⟩ := run_prefix gs x
  rw [heq, List.length_append, hlen]

lemma run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨ys, heq, _⟩ := run_prefix gs x
  rw [heq, List.getD_append _ _ _ _ hi]

lemma run_invalid (gs : List Gate) (x : List Bool) (i : ℕ)
    (hi : x.length + gs.length ≤ i) : (run gs x).getD i false = false := by
  exact List.getD_eq_default _ _ (by rw [run_length]; exact hi)

lemma run_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (run gs x).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i =>
        if i < x.length + j then (run gs x).getD i false else false) := by
  have hsplit : gs = gs.take j ++ (gs[j] :: gs.drop (j + 1)) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  let v := run (gs.take j) x
  let b := gs[j].op.eval (gs[j].inputs.map fun i => v.getD i false)
  have hlen : v.length = x.length + j := by
    dsimp [v]
    rw [run_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have heq : run gs x = run (gs.drop (j + 1)) (v ++ [b]) := by
    conv_lhs => rw [hsplit]
    rw [run_append, run_cons]
  have hpre : ∀ i < x.length + j + 1,
      (run gs x).getD i false = (v ++ [b]).getD i false := by
    intro i hi
    rw [heq, run_input _ _ _ (by simp [hlen]; omega)]
  have hlookup : ∀ i, v.getD i false =
      if i < x.length + j then (run gs x).getD i false else false := by
    intro i
    by_cases hi : i < x.length + j
    · rw [if_pos hi, hpre i (by omega), List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg hi]
      exact List.getD_eq_default _ _ (by omega)
  calc
    (run gs x).getD (x.length + j) false = b := by
      rw [hpre _ (by omega), ← hlen]
      simp
    _ = _ := by
      dsimp [b]
      congr 1
      exact List.map_congr_left (fun i _ => hlookup i)

def Closed (n : ℕ) (gs : List Gate) (S : Set ℕ) : Prop :=
  ∀ w ∈ S, n ≤ w → ∀ g ∈ gs[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S

def Clean (n k : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ S : Set ℕ, o ∈ S ∧
    (∀ w ∈ S, w < n → w ≠ k) ∧ Closed n gs S

lemma clean_iff (n k : ℕ) (gs : List Gate) (o : ℕ) :
    Clean n k gs o ↔
      ∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S,
        (w < n → w ≠ k) ∧
        (n ≤ w → ∀ g ∈ gs[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  constructor
  · rintro ⟨S, ho, hav, hcl⟩
    exact ⟨S, ho, fun w hw => ⟨hav w hw, hcl w hw⟩⟩
  · rintro ⟨S, ho, hS⟩
    exact ⟨S, ho, fun w hw => (hS w hw).1, fun w hw => (hS w hw).2⟩

lemma run_agree_closed (gs : List Gate) (x y : List Bool)
    (hlen : y.length = x.length) (S : Set ℕ) (hcl : Closed x.length gs S)
    (hin : ∀ i ∈ S, i < x.length → x.getD i false = y.getD i false) :
    ∀ w ∈ S, (run gs x).getD w false = (run gs y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hinput : w < x.length
      · rw [run_input _ _ _ hinput, run_input _ _ _ (by omega)]
        exact hin w hw hinput
      · by_cases hvalid : w < x.length + gs.length
        · let j := w - x.length
          have hj : j < gs.length := by dsimp [j]; omega
          have hxj : x.length + j = w := by dsimp [j]; omega
          have hyj : y.length + j = w := by omega
          have hgate : gs[j] ∈ gs[w - x.length]? := by
            change gs[j] ∈ gs[j]?
            simp [List.getElem?_eq_getElem hj]
          have heqx := run_gate gs x j hj
          have heqy := run_gate gs y j hj
          rw [hxj] at heqx
          rw [hyj] at heqy
          rw [heqx, heqy]
          congr 1
          apply List.map_congr_left
          intro i hi
          by_cases hiw : i < w
          · rw [if_pos hiw, if_pos hiw]
            exact ih i hiw (hcl w hw (by omega) gs[j] hgate i hi hiw)
          · rw [if_neg hiw, if_neg hiw]
        · rw [run_invalid _ _ _ (by omega), run_invalid _ _ _ (by omega)]

lemma run_agree_clean (n k : ℕ) (gs : List Gate) (o : ℕ)
    (hc : Clean n k gs o) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n)
    (hxy : ∀ i < n, i ≠ k → x.getD i false = y.getD i false) :
    (run gs x).getD o false = (run gs y).getD o false := by
  obtain ⟨S, ho, hav, hcl⟩ := hc
  apply run_agree_closed gs x y (by omega) S (by simpa [hx] using hcl) _ o ho
  intro i hi hlt
  exact hxy i (by omega) (hav i hi (by omega))

def MonoGate (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

def MonoList (gs : List Gate) : Prop := ∀ g ∈ gs, MonoGate g

lemma monoList_iff (C : Circuit) : MonoList C.gates ↔ Monotone2 C := by
  simp only [MonoList, MonoGate, Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff]

lemma gate_map_mono (g : Gate) (hg : MonoGate g) (v u : ℕ → Bool)
    (hvu : ∀ i ∈ g.inputs, v i = true → u i = true) :
    g.op.eval (g.inputs.map v) = true → g.op.eval (g.inputs.map u) = true := by
  obtain ⟨hop, _⟩ := hg
  rcases hop with hop | hop
  · simp only [hop, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h i hi
    exact hvu i hi (h i hi)
  · simp only [hop, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, hval⟩
    exact ⟨i, hi, hvu i hi hval⟩

lemma run_mono (gs : List Gate) (hg : MonoList gs) (x y : List Bool)
    (hlen : y.length = x.length)
    (hxy : ∀ i < x.length, x.getD i false = true → y.getD i false = true) :
    ∀ w, (run gs x).getD w false = true → (run gs y).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      by_cases hinput : w < x.length
      · rw [run_input _ _ _ hinput, run_input _ _ _ (by omega)]
        exact hxy w hinput
      · by_cases hvalid : w < x.length + gs.length
        · let j := w - x.length
          have hj : j < gs.length := by dsimp [j]; omega
          have hxj : x.length + j = w := by dsimp [j]; omega
          have hyj : y.length + j = w := by omega
          have heqx := run_gate gs x j hj
          have heqy := run_gate gs y j hj
          rw [hxj] at heqx
          rw [hyj] at heqy
          rw [heqx, heqy]
          apply gate_map_mono gs[j] (hg _ (List.mem_of_getElem? (List.getElem?_eq_getElem hj)))
          intro i hi
          by_cases hiw : i < w
          · simp only [if_pos hiw]
            exact ih i hiw
          · simpa only [if_neg hiw] using
              (id : false = true → false = true)
        · rw [run_invalid _ _ _ (by omega)]
          simp

def normalizeGate (w : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if ∀ i ∈ g.inputs, i < w then g else ⟨.or, []⟩
  | .or => ⟨.or, g.inputs.filter (fun i => decide (i < w))⟩
  | _ => g

def normalizeFrom : ℕ → List Gate → List Gate
  | _, [] => []
  | n, g :: gs => normalizeGate n g :: normalizeFrom (n + 1) gs

lemma normalizeGate_inputs (w : ℕ) (g : Gate) (hg : MonoGate g) :
    ∀ i ∈ (normalizeGate w g).inputs, i ∈ g.inputs ∧ i < w := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop, hlen⟩
  rcases hop with rfl | rfl
  · dsimp [normalizeGate]
    split_ifs with h
    · intro i hi
      exact ⟨hi, h i hi⟩
    · simp
  · intro i hi
    simpa only [normalizeGate, List.mem_filter, decide_eq_true_eq] using hi

lemma normalizeGate_mono (w : ℕ) (g : Gate) (hg : MonoGate g) :
    MonoGate (normalizeGate w g) := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop, hlen⟩
  rcases hop with rfl | rfl
  · dsimp [normalizeGate]
    split_ifs
    · exact ⟨Or.inl rfl, hlen⟩
    · exact ⟨Or.inr rfl, Nat.zero_le _⟩
  · refine ⟨Or.inr rfl, ?_⟩
    exact (List.length_filter_le _ _).trans hlen

lemma any_map_filter_invalid (ins : List ℕ) (x : List Bool) :
    ((ins.filter (fun i => decide (i < x.length))).map
      (fun i => x.getD i false)).any id =
      (ins.map (fun i => x.getD i false)).any id := by
  induction ins with
  | nil => rfl
  | cons i ins ih =>
      by_cases hi : i < x.length
      · simpa only [List.filter_cons, decide_eq_true hi, if_true, List.map_cons, List.any_cons, ih]
      · have hz : x.getD i false = false := List.getD_eq_default _ _ (by omega)
        simpa only [List.filter_cons, decide_eq_false hi, Bool.false_eq_true, if_false, List.map_cons, List.any_cons, ih, hz, id_eq, Bool.false_or]

lemma normalizeGate_eval (x : List Bool) (g : Gate) (hg : MonoGate g) :
    (normalizeGate x.length g).op.eval
      ((normalizeGate x.length g).inputs.map fun i => x.getD i false) =
      g.op.eval (g.inputs.map fun i => x.getD i false) := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop, hlen⟩
  rcases hop with rfl | rfl
  · dsimp [normalizeGate]
    split_ifs with h
    · rfl
    · have hbad : ∃ i ∈ ins, x.length ≤ i := by
        push_neg at h
        exact h
      obtain ⟨i, hi, hbound⟩ := hbad
      have hz : x.getD i false = false := List.getD_eq_default _ _ hbound
      have hall : (ins.map (fun i => x.getD i false)).all id = false := by
        apply List.all_eq_false.mpr
        refine ⟨false, ?_, by simp⟩
        exact List.mem_map.mpr ⟨i, hi, hz⟩
      simpa only [GateOp.eval, List.map_nil, List.any_nil] using hall.symm
  · exact any_map_filter_invalid ins x

lemma normalizeFrom_length (n : ℕ) (gs : List Gate) :
    (normalizeFrom n gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp only [normalizeFrom, List.length_cons, ih]

lemma normalizeFrom_mono (n : ℕ) (gs : List Gate) (hg : MonoList gs) :
    MonoList (normalizeFrom n gs) := by
  revert hg
  induction gs generalizing n with
  | nil => intro hg g h; simp [normalizeFrom] at h
  | cons g gs ih =>
      intro hg
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      intro h hh
      simp only [normalizeFrom, List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact normalizeGate_mono n g hhead
      · exact ih (n + 1) htail h hh

lemma normalizeFrom_run (gs : List Gate) (hg : MonoList gs) (x : List Bool) :
    run (normalizeFrom x.length gs) x = run gs x := by
  revert hg
  induction gs generalizing x with
  | nil => intro hg; rfl
  | cons g gs ih =>
      intro hg
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      simp only [normalizeFrom, run_cons, normalizeGate_eval x g hhead]
      have heq := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) htail
      simpa only [List.length_append, List.length_singleton] using heq

lemma normalizeFrom_lookup (n : ℕ) (gs : List Gate) (j : ℕ) :
    (normalizeFrom n gs)[j]? = gs[j]?.map (normalizeGate (n + j)) := by
  induction gs generalizing n j with
  | nil => simp [normalizeFrom]
  | cons g gs ih =>
      cases j with
      | zero => simp [normalizeFrom]
      | succ j =>
          simpa [normalizeFrom, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using ih (n + 1) j

lemma normalizeFrom_closed (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (S : Set ℕ) (hS : Closed n gs S) : Closed n (normalizeFrom n gs) S := by
  intro w hw hn g hgate i hi hiw
  rw [normalizeFrom_lookup] at hgate
  cases heq : gs[w - n]? with
  | none => simp [heq] at hgate
  | some g₀ =>
      have hgg : normalizeGate (n + (w - n)) g₀ = g := by
        simpa [heq] using hgate
      subst g
      have hm : MonoGate g₀ := hg g₀ (List.mem_of_getElem? heq)
      have horig : i ∈ g₀.inputs := (normalizeGate_inputs _ g₀ hm i hi).1
      exact hS w hw hn g₀ (by simp [heq]) i horig hiw

lemma normalizeFrom_back (n : ℕ) (gs : List Gate) (hg : MonoList gs) :
    ∀ j, ∀ g ∈ (normalizeFrom n gs)[j]?, ∀ i ∈ g.inputs, i < n + j := by
  intro j g hgate i hi
  rw [normalizeFrom_lookup] at hgate
  cases heq : gs[j]? with
  | none => simp [heq] at hgate
  | some g₀ =>
      have hgg : normalizeGate (n + j) g₀ = g := by simpa [heq] using hgate
      subst g
      exact (normalizeGate_inputs _ g₀ (hg g₀ (List.mem_of_getElem? heq)) i hi).2

def normalizeCircuit (n : ℕ) (C : Circuit) : Circuit :=
  ⟨normalizeFrom n C.gates, C.output⟩

lemma normalizeCircuit_spec (n : ℕ) (C : Circuit) (hC : Monotone2 C) :
    Monotone2 (normalizeCircuit n C) ∧
    (normalizeCircuit n C).size = C.size ∧
    (normalizeCircuit n C).output = C.output ∧
    (∀ x : List Bool, x.length = n → (normalizeCircuit n C).wires x = C.wires x) ∧
    (∀ j, ∀ g ∈ (normalizeCircuit n C).gates[j]?, ∀ i ∈ g.inputs, i < n + j) ∧
    (∀ k o, Clean n k C.gates o → Clean n k (normalizeCircuit n C).gates o) := by
  have hm : MonoList C.gates := (monoList_iff C).mpr hC
  refine ⟨(monoList_iff _).mp (normalizeFrom_mono n C.gates hm),
    normalizeFrom_length n C.gates, rfl, ?_, normalizeFrom_back n C.gates hm, ?_⟩
  · intro x hx
    change run (normalizeFrom n C.gates) x = run C.gates x
    rw [← hx]
    exact normalizeFrom_run C.gates hm x
  · rintro k o ⟨S, ho, hav, hcl⟩
    exact ⟨S, ho, hav, normalizeFrom_closed n C.gates hm S hcl⟩

def Cone (n : ℕ) (gs : List Gate) (o : ℕ) : Set ℕ :=
  {w | ∀ S : Set ℕ, o ∈ S → Closed n gs S → w ∈ S}

lemma cone_self (n : ℕ) (gs : List Gate) (o : ℕ) : o ∈ Cone n gs o := by
  intro S ho hS
  exact ho

lemma cone_subset (n : ℕ) (gs : List Gate) (o : ℕ) (S : Set ℕ)
    (ho : o ∈ S) (hS : Closed n gs S) : Cone n gs o ⊆ S := by
  intro w hw
  exact hw S ho hS

lemma cone_closed (n : ℕ) (gs : List Gate) (o : ℕ) : Closed n gs (Cone n gs o) := by
  intro w hw hn g hg i hi hiw S ho hS
  exact hS w (hw S ho hS) hn g hg i hi hiw

lemma cone_bounded (n : ℕ) (gs : List Gate) (o : ℕ) (ho : o < n + gs.length) :
    ∀ w ∈ Cone n gs o, w < n + gs.length := by
  apply cone_subset n gs o {w | w < n + gs.length} ho
  intro w hw hn g hg i hi hiw
  exact Nat.lt_trans hiw hw

lemma clean_iff_cone (n k : ℕ) (gs : List Gate) (o : ℕ) :
    Clean n k gs o ↔ ∀ w ∈ Cone n gs o, w < n → w ≠ k := by
  constructor
  · rintro ⟨S, ho, hav, hcl⟩ w hw hlt
    exact hav w (cone_subset n gs o S ho hcl hw) hlt
  · intro hav
    exact ⟨Cone n gs o, cone_self n gs o, hav, cone_closed n gs o⟩

lemma cone_normalize_subset (n : ℕ) (gs : List Gate) (hg : MonoList gs) (o : ℕ) :
    Cone n (normalizeFrom n gs) o ⊆ Cone n gs o := by
  exact cone_subset n (normalizeFrom n gs) o (Cone n gs o) (cone_self n gs o)
    (normalizeFrom_closed n gs hg _ (cone_closed n gs o))

lemma cone_predecessor (n : ℕ) (gs : List Gate) (o i : ℕ)
    (hi : i ∈ Cone n gs o) (hio : i ≠ o) :
    ∃ w ∈ Cone n gs o, n ≤ w ∧
      ∃ g ∈ gs[w - n]?, i ∈ g.inputs ∧ i < w := by
  by_contra hnone
  have hclosed : Closed n gs {w | w ∈ Cone n gs o ∧ w ≠ i} := by
    intro w hw hn g hg j hj hjw
    refine ⟨cone_closed n gs o w hw.1 hn g hg j hj hjw, ?_⟩
    intro hji
    subst j
    exact hnone ⟨w, hw.1, hn, g, hg, hj, hjw⟩
  have hroot : o ∈ {w | w ∈ Cone n gs o ∧ w ≠ i} :=
    ⟨cone_self n gs o, Ne.symm hio⟩
  exact (cone_subset n gs o _ hroot hclosed hi).2 rfl

lemma run_agree_cone (gs : List Gate) (x y : List Bool) (hlen : y.length = x.length)
    (o : ℕ)
    (hin : ∀ i ∈ Cone x.length gs o, i < x.length → x.getD i false = y.getD i false) :
    (run gs x).getD o false = (run gs y).getD o false := by
  exact run_agree_closed gs x y hlen _ (cone_closed x.length gs o) hin o
    (cone_self x.length gs o)

lemma essential_in_cone (n : ℕ) (gs : List Gate) (o k : ℕ)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hxy : ∀ i < n, i ≠ k → x.getD i false = y.getD i false)
    (hout : (run gs x).getD o false ≠ (run gs y).getD o false) :
    k ∈ Cone n gs o := by
  by_contra hk
  apply hout
  apply run_agree_cone gs x y (by omega) o
  intro i hi hlt
  have hin : i ∈ Cone n gs o := by simpa only [hx] using hi
  have hik : i ≠ k := by
    intro heq
    subst i
    exact hk hin
  exact hxy i (by omega) hik

noncomputable def coneFinset (n : ℕ) (gs : List Gate) (o : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + gs.length)).filter (fun w => w ∈ Cone n gs o)

noncomputable def coneInputs (n : ℕ) (gs : List Gate) (o : ℕ) : Finset ℕ :=
  (coneFinset n gs o).filter (fun w => w < n)

noncomputable def coneGates (n : ℕ) (gs : List Gate) (o : ℕ) : Finset ℕ :=
  (coneFinset n gs o).filter (fun w => n ≤ w)

def portSet (n : ℕ) (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (gs.getD (w - n) ⟨GateOp.or, []⟩).inputs.toFinset

lemma mem_coneFinset (n : ℕ) (gs : List Gate) (o w : ℕ) (ho : o < n + gs.length) :
    w ∈ coneFinset n gs o ↔ w ∈ Cone n gs o := by
  classical
  simp only [coneFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨cone_bounded n gs o ho w h, h⟩⟩

lemma mem_coneInputs (n : ℕ) (gs : List Gate) (o w : ℕ) (ho : o < n + gs.length) :
    w ∈ coneInputs n gs o ↔ w ∈ Cone n gs o ∧ w < n := by
  simp only [coneInputs, Finset.mem_filter, mem_coneFinset n gs o w ho]

lemma mem_coneGates (n : ℕ) (gs : List Gate) (o w : ℕ) (ho : o < n + gs.length) :
    w ∈ coneGates n gs o ↔ w ∈ Cone n gs o ∧ n ≤ w := by
  simp only [coneGates, Finset.mem_filter, mem_coneFinset n gs o w ho]

lemma cone_partition_card (n : ℕ) (gs : List Gate) (o : ℕ) :
    (coneInputs n gs o).card + (coneGates n gs o).card = (coneFinset n gs o).card := by
  classical
  simpa only [coneInputs, coneGates, Nat.not_lt] using
    (Finset.card_filter_add_card_filter_not (s := coneFinset n gs o) (fun w => w < n))

lemma portSet_card_le (n : ℕ) (gs : List Gate) (hg : MonoList gs) (w : ℕ)
    (hw : n ≤ w) (hbound : w < n + gs.length) : (portSet n gs w).card ≤ 2 := by
  have hj : w - n < gs.length := by omega
  have hm : MonoGate gs[w - n] :=
    hg _ (List.mem_of_getElem? (List.getElem?_eq_getElem hj))
  unfold portSet
  rw [List.getD_eq_getElem _ _ hj]
  exact (List.toFinset_card_le _).trans hm.2

lemma cone_erase_covered (n : ℕ) (gs : List Gate) (o : ℕ) (ho : o < n + gs.length) :
    (coneFinset n gs o).erase o ⊆ (coneGates n gs o).biUnion (portSet n gs) := by
  classical
  intro i hi
  obtain ⟨hio, hic⟩ := Finset.mem_erase.mp hi
  have hic' : i ∈ Cone n gs o := (mem_coneFinset n gs o i ho).mp hic
  obtain ⟨w, hw, hn, g, hg, hi, hiw⟩ := cone_predecessor n gs o i hic' hio
  apply Finset.mem_biUnion.mpr
  refine ⟨w, (mem_coneGates n gs o w ho).mpr ⟨hw, hn⟩, ?_⟩
  have hlookup : gs[w - n]? = some g := hg
  simpa only [portSet, List.getD_eq_getElem?_getD, hlookup, Option.getD_some,
    List.mem_toFinset] using hi

lemma cone_card_bound (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length) :
    (coneInputs n gs o).card ≤ (coneGates n gs o).card + 1 := by
  classical
  have hcover := Finset.card_le_card (cone_erase_covered n gs o ho)
  have hports : ((coneGates n gs o).biUnion (portSet n gs)).card ≤
      2 * (coneGates n gs o).card := by
    calc
      _ ≤ ∑ w ∈ coneGates n gs o, (portSet n gs w).card := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ coneGates n gs o, 2 := by
        apply Finset.sum_le_sum
        intro w hw
        have hmem := (mem_coneGates n gs o w ho).mp hw
        exact portSet_card_le n gs hg w hmem.2 (cone_bounded n gs o ho w hmem.1)
      _ = _ := by simp [Nat.mul_comm]
  have hroot : o ∈ coneFinset n gs o :=
    (mem_coneFinset n gs o o ho).mpr (cone_self n gs o)
  have herase := Finset.card_erase_add_one hroot
  have hpartition := cone_partition_card n gs o
  omega

lemma essential_set_bound (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length) (E : Finset ℕ)
    (hE : ∀ k ∈ E, k < n ∧ ∃ x y : List Bool,
      x.length = n ∧ y.length = n ∧
      (∀ i < n, i ≠ k → x.getD i false = y.getD i false) ∧
      (run gs x).getD o false ≠ (run gs y).getD o false) :
    E.card ≤ (coneGates n gs o).card + 1 := by
  have hsub : E ⊆ coneInputs n gs o := by
    intro k hk
    obtain ⟨hkn, x, y, hx, hy, hxy, hout⟩ := hE k hk
    exact (mem_coneInputs n gs o k ho).mpr
      ⟨essential_in_cone n gs o k x y hx hy hxy hout, hkn⟩
  exact (Finset.card_le_card hsub).trans (cone_card_bound n gs hg o ho)

lemma cone_saturation (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1) :
    (∀ w ∈ coneGates n gs o, (portSet n gs w).card = 2) ∧
    (coneGates n gs o).biUnion (portSet n gs) = (coneFinset n gs o).erase o := by
  classical
  have hpoint : ∀ w ∈ coneGates n gs o, (portSet n gs w).card ≤ 2 := by
    intro w hw
    have hmem := (mem_coneGates n gs o w ho).mp hw
    exact portSet_card_le n gs hg w hmem.2 (cone_bounded n gs o ho w hmem.1)
  have hconst : (∑ w ∈ coneGates n gs o, (2 : ℕ)) = 2 * (coneGates n gs o).card := by
    simp [Nat.mul_comm]
  have hupper : (∑ w ∈ coneGates n gs o, (portSet n gs w).card) ≤
      2 * (coneGates n gs o).card := (Finset.sum_le_sum hpoint).trans_eq hconst
  have hcover := cone_erase_covered n gs o ho
  have hcoverCard := Finset.card_le_card hcover
  have hunion : ((coneGates n gs o).biUnion (portSet n gs)).card ≤
      ∑ w ∈ coneGates n gs o, (portSet n gs w).card := Finset.card_biUnion_le
  have hroot : o ∈ coneFinset n gs o :=
    (mem_coneFinset n gs o o ho).mpr (cone_self n gs o)
  have herase := Finset.card_erase_add_one hroot
  have hpartition := cone_partition_card n gs o
  have hsum : (∑ w ∈ coneGates n gs o, (portSet n gs w).card) =
      2 * (coneGates n gs o).card := by omega
  refine ⟨(Finset.sum_eq_sum_iff_of_le hpoint).mp (hsum.trans hconst.symm), ?_⟩
  exact (Finset.eq_of_subset_of_card_le hcover (by omega)).symm

def H (x : List Bool) : Bool :=
  x.getD 0 false && x.getD 1 false &&
    (x.getD 4 false || (x.getD 3 false && x.getD 5 false))

def K (x : List Bool) : Bool :=
  x.getD 0 false && (x.getD 3 false || (x.getD 1 false && x.getD 5 false))

def J (x : List Bool) : Bool :=
  x.getD 0 false &&
    (x.getD 3 false || (x.getD 1 false && (x.getD 4 false || x.getD 5 false)))

def F (x : List Bool) : Bool :=
  x.getD 0 false && ((x.getD 2 false && x.getD 3 false) ||
    (x.getD 1 false && x.getD 4 false) ||
    (x.getD 1 false && x.getD 5 false && (x.getD 2 false || x.getD 3 false)))

lemma essential_of_set (n : ℕ) (gs : List Gate) (o k : ℕ) (f : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (x : List Bool) (hx : x.length = n) (hzero : f x = false)
    (hone : f (x.set k true) = true) : k ∈ Cone n gs o := by
  apply essential_in_cone n gs o k x (x.set k true) hx (by simp [hx])
  · intro i hi hik
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hik)]
  · rw [hf x hx, hf (x.set k true) (by simp [hx]), hzero, hone]
    simp

lemma H_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    ({0, 1, 3, 4, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h0 := essential_of_set 6 gs o 0 H hf
    [false, true, false, false, true, false] rfl rfl rfl
  have h1 := essential_of_set 6 gs o 1 H hf
    [true, false, false, false, true, false] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 H hf
    [true, true, false, false, false, true] rfl rfl rfl
  have h4 := essential_of_set 6 gs o 4 H hf
    [true, true, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 H hf
    [true, true, false, true, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 0 ho).mpr ⟨h0, by omega⟩
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 4 ho).mpr ⟨h4, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma H_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    4 ≤ (coneGates 6 gs o).card := by
  have hcard : 5 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (H_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma H_minimum_inputs (gs : List Gate) (hg : MonoList gs) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    coneInputs 6 gs o = ({0, 1, 3, 4, 5} : Finset ℕ) := by
  have hbound := cone_card_bound 6 gs hg o ho
  apply (Finset.eq_of_subset_of_card_le (H_inputs_subset gs o ho hf) ?_).symm
  simpa [hfour] using hbound

lemma H_minimum_saturation (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    (∀ w ∈ coneGates 6 gs o, (portSet 6 gs w).card = 2) ∧
    (coneGates 6 gs o).biUnion (portSet 6 gs) = (coneFinset 6 gs o).erase o := by
  apply cone_saturation 6 gs hg o ho
  rw [H_minimum_inputs gs hg o ho hf hfour, hfour] <;> simp

lemma cone_le_root (n : ℕ) (gs : List Gate) (o : ℕ) :
    ∀ w ∈ Cone n gs o, w ≤ o := by
  apply cone_subset n gs o {w | w ≤ o} (Nat.le_refl o)
  intro w hw hn g hg i hi hiw
  exact (Nat.le_of_lt hiw).trans hw

lemma cone_trans (n : ℕ) (gs : List Gate) (o w : ℕ)
    (hw : w ∈ Cone n gs o) : Cone n gs w ⊆ Cone n gs o := by
  exact cone_subset n gs w (Cone n gs o) hw (cone_closed n gs o)

lemma portSet_mem (n : ℕ) (gs : List Gate) (w : ℕ) (g : Gate)
    (hg : gs[w - n]? = some g) (i : ℕ) : i ∈ portSet n gs w ↔ i ∈ g.inputs := by
  simp only [portSet, List.getD_eq_getElem?_getD, hg, Option.getD_some,
    List.mem_toFinset]

lemma biUnion_unique_of_card (s : Finset ℕ) (f : ℕ → Finset ℕ)
    (heq : (s.biUnion f).card = ∑ w ∈ s, (f w).card) :
    ∀ u ∈ s, ∀ v ∈ s, ∀ i ∈ f u, i ∈ f v → u = v := by
  classical
  revert heq
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      intro heq
      rw [Finset.biUnion_insert, Finset.sum_insert ha] at heq
      have htail : (s.biUnion f).card ≤ ∑ w ∈ s, (f w).card :=
        Finset.card_biUnion_le
      have hunion := Finset.card_union_le (f a) (s.biUnion f)
      have htailEq : (s.biUnion f).card = ∑ w ∈ s, (f w).card := by omega
      have hdis : Disjoint (f a) (s.biUnion f) :=
        Finset.card_union_eq_card_add_card.mp (by omega)
      intro u hu v hv i hiu hiv
      rcases Finset.mem_insert.mp hu with rfl | hus
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · exact False.elim (Finset.disjoint_left.mp hdis hiu
            (Finset.mem_biUnion.mpr ⟨v, hv, hiv⟩))
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact False.elim (Finset.disjoint_left.mp hdis hiv
            (Finset.mem_biUnion.mpr ⟨u, hus, hiu⟩))
        · exact ih htailEq u hus v hv i hiu hiv

lemma saturated_unique_parent (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1) :
    ∀ u ∈ coneGates n gs o, ∀ v ∈ coneGates n gs o,
      ∀ i ∈ portSet n gs u, i ∈ portSet n gs v → u = v := by
  classical
  obtain ⟨hports, hunion⟩ := cone_saturation n gs hg o ho hsat
  have hsum : (∑ w ∈ coneGates n gs o, (portSet n gs w).card) =
      2 * (coneGates n gs o).card := by
    calc
      _ = ∑ w ∈ coneGates n gs o, 2 := Finset.sum_congr rfl hports
      _ = _ := by simp [Nat.mul_comm]
  have hroot : o ∈ coneFinset n gs o :=
    (mem_coneFinset n gs o o ho).mpr (cone_self n gs o)
  have herase := Finset.card_erase_add_one hroot
  have hpartition := cone_partition_card n gs o
  apply biUnion_unique_of_card
  rw [hunion, hsum]
  omega

lemma saturated_port_lt (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1)
    (w : ℕ) (hw : w ∈ coneGates n gs o) (i : ℕ) (hi : i ∈ portSet n gs w) :
    i < w := by
  classical
  have hunion := (cone_saturation n gs hg o ho hsat).2
  have himem : i ∈ (coneFinset n gs o).erase o := by
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨w, hw, hi⟩
  obtain ⟨hio, hic⟩ := Finset.mem_erase.mp himem
  have hic' := (mem_coneFinset n gs o i ho).mp hic
  obtain ⟨v, hv, hn, g, hgv, hgi, hiv⟩ := cone_predecessor n gs o i hic' hio
  have hv' := (mem_coneGates n gs o v ho).mpr ⟨hv, hn⟩
  have hip : i ∈ portSet n gs v := (portSet_mem n gs v g hgv i).mpr hgi
  have heq := saturated_unique_parent n gs hg o ho hsat w hw v hv' i hi hip
  omega

lemma saturated_binary_gate (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1)
    (w : ℕ) (hw : w ∈ coneGates n gs o) :
    ∃ g : Gate, ∃ u v : ℕ, gs[w - n]? = some g ∧ g.inputs = [u, v] ∧
      u ≠ v ∧ u < w ∧ v < w ∧ (g.op = .and ∨ g.op = .or) := by
  classical
  have hmem := (mem_coneGates n gs o w ho).mp hw
  have hj : w - n < gs.length := by
    have hb := cone_bounded n gs o ho w hmem.1
    omega
  let g := gs[w - n]
  have hlookup : gs[w - n]? = some g := List.getElem?_eq_getElem hj
  have hmono : MonoGate g := hg g (List.mem_of_getElem? hlookup)
  have hcard : g.inputs.toFinset.card = 2 := by
    have hp := (cone_saturation n gs hg o ho hsat).1 w hw
    simpa only [portSet, List.getD_eq_getElem?_getD, hlookup, Option.getD_some] using hp
  have hlen : g.inputs.length ≤ 2 := hmono.2
  have hshape : ∃ u v, g.inputs = [u, v] ∧ u ≠ v := by
    cases he : g.inputs with
    | nil => simp [he] at hcard
    | cons u us =>
        cases hus : us with
        | nil => simp [he, hus] at hcard
        | cons v vs =>
            cases hvs : vs with
            | nil =>
                refine ⟨u, v, by simp [he, hus, hvs], ?_⟩
                intro huv
                simp [he, hus, hvs, huv] at hcard
            | cons z zs => simp [he, hus, hvs] at hlen
  obtain ⟨u, v, hinputs, huv⟩ := hshape
  have hu : u ∈ portSet n gs w := (portSet_mem n gs w g hlookup u).mpr (by simp [hinputs])
  have hv : v ∈ portSet n gs w := (portSet_mem n gs w g hlookup v).mpr (by simp [hinputs])
  exact ⟨g, u, v, hlookup, hinputs, huv,
    saturated_port_lt n gs hg o ho hsat w hw u hu,
    saturated_port_lt n gs hg o ho hsat w hw v hv, hmono.1⟩

lemma saturated_sibling_disjoint (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1)
    (w : ℕ) (hw : w ∈ coneGates n gs o) (u v : ℕ)
    (hu : u ∈ portSet n gs w) (hv : v ∈ portSet n gs w) (huv : u ≠ v) :
    ∀ i ∈ Cone n gs u, i ∉ Cone n gs v := by
  classical
  have hwm := (mem_coneGates n gs o w ho).mp hw
  have hult := saturated_port_lt n gs hg o ho hsat w hw u hu
  have hvlt := saturated_port_lt n gs hg o ho hsat w hw v hv
  have hchild : ∀ z ∈ portSet n gs w, z ∈ Cone n gs o := by
    intro z hz
    have hj : w - n < gs.length := by
      have hb := cone_bounded n gs o ho w hwm.1
      omega
    have hlookup := List.getElem?_eq_getElem hj
    exact cone_closed n gs o w hwm.1 hwm.2 _ hlookup z
      ((portSet_mem n gs w _ hlookup z).mp hz)
      (saturated_port_lt n gs hg o ho hsat w hw z hz)
  have huc := hchild u hu
  have hvc := hchild v hv
  have hparent : ∀ z ∈ Cone n gs u, z ≠ u →
      ∃ p ∈ coneGates n gs o, p ∈ Cone n gs u ∧ z ∈ portSet n gs p := by
    intro z hz hzu
    obtain ⟨p, hp, hpn, g, hgp, hzg, hzp⟩ := cone_predecessor n gs u z hz hzu
    exact ⟨p, (mem_coneGates n gs o p ho).mpr
      ⟨cone_trans n gs o u huc hp, hpn⟩, hp,
      (portSet_mem n gs p g hgp z).mpr hzg⟩
  have hvnot : v ∉ Cone n gs u := by
    intro hvu
    obtain ⟨p, hp, hpu, hvp⟩ := hparent v hvu (Ne.symm huv)
    have heq := saturated_unique_parent n gs hg o ho hsat w hw p hp v hv hvp
    have hle := cone_le_root n gs u p hpu
    omega
  let S : Set ℕ := {z | z ∈ Cone n gs v ∧ z ∉ Cone n gs u}
  have hS : Closed n gs S := by
    intro z hz hzn g hgz j hj hjz
    refine ⟨cone_closed n gs v z hz.1 hzn g hgz j hj hjz, ?_⟩
    intro hju
    have hzg : z ∈ coneGates n gs o := (mem_coneGates n gs o z ho).mpr
      ⟨cone_trans n gs o v hvc hz.1, hzn⟩
    have hjp : j ∈ portSet n gs z := (portSet_mem n gs z g hgz j).mpr hj
    by_cases hju' : j = u
    · subst j
      have heq := saturated_unique_parent n gs hg o ho hsat z hzg w hw u hjp hu
      have hle := cone_le_root n gs v z hz.1
      omega
    · obtain ⟨p, hp, hpu, hjp'⟩ := hparent j hju hju'
      have heq := saturated_unique_parent n gs hg o ho hsat z hzg p hp j hjp hjp'
      exact hz.2 (by simpa only [heq] using hpu)
  have hsub : Cone n gs v ⊆ S := cone_subset n gs v S ⟨cone_self n gs v, hvnot⟩ hS
  intro i hi hiv
  exact (hsub hiv).2 hi

lemma cone_input_eq (n : ℕ) (gs : List Gate) (w : ℕ) (hw : w < n) :
    Cone n gs w = {w} := by
  apply Set.Subset.antisymm
  · apply cone_subset n gs w {w} (by simp)
    intro z hz hzn
    have hzw : z = w := hz
    omega
  · intro z hz
    have hzw : z = w := hz
    subst z
    exact cone_self n gs w

lemma cone_binary_eq (n : ℕ) (gs : List Gate) (w : ℕ) (hw : n ≤ w)
    (g : Gate) (hg : gs[w - n]? = some g) (u v : ℕ)
    (hins : g.inputs = [u, v]) (hu : u < w) (hv : v < w) :
    Cone n gs w = {z | z = w ∨ z ∈ Cone n gs u ∨ z ∈ Cone n gs v} := by
  have huc : u ∈ Cone n gs w :=
    cone_closed n gs w w (cone_self n gs w) hw g hg u (by simp [hins]) hu
  have hvc : v ∈ Cone n gs w :=
    cone_closed n gs w w (cone_self n gs w) hw g hg v (by simp [hins]) hv
  apply Set.Subset.antisymm
  · apply cone_subset n gs w _ (Or.inl rfl)
    intro z hz hzn g' hg' i hi hiz
    rcases hz with rfl | hzu | hzv
    · have hgg : g = g' := Option.some.inj (hg.symm.trans hg')
      subst g'
      simp [hins] at hi
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inl (cone_self n gs _))
      · exact Or.inr (Or.inr (cone_self n gs _))
    · exact Or.inr (Or.inl (cone_closed n gs u z hzu hzn g' hg' i hi hiz))
    · exact Or.inr (Or.inr (cone_closed n gs v z hzv hzn g' hg' i hi hiz))
  · intro z hz
    rcases hz with rfl | hzu | hzv
    · exact cone_self n gs _
    · exact cone_trans n gs w u huc hzu
    · exact cone_trans n gs w v hvc hzv

lemma coneInputs_binary (n : ℕ) (gs : List Gate) (w : ℕ)
    (hw : n ≤ w) (hbound : w < n + gs.length)
    (g : Gate) (hg : gs[w - n]? = some g) (u v : ℕ)
    (hins : g.inputs = [u, v]) (hu : u < w) (hv : v < w) :
    coneInputs n gs w = coneInputs n gs u ∪ coneInputs n gs v := by
  have hub : u < n + gs.length := hu.trans hbound
  have hvb : v < n + gs.length := hv.trans hbound
  have hdecomp := cone_binary_eq n gs w hw g hg u v hins hu hv
  ext i
  simp only [Finset.mem_union, mem_coneInputs n gs w i hbound,
    mem_coneInputs n gs u i hub, mem_coneInputs n gs v i hvb]
  rw [hdecomp]
  constructor
  · rintro ⟨hic, hin⟩
    rcases hic with hiw | hiu | hiv
    · omega
    · exact Or.inl ⟨hiu, hin⟩
    · exact Or.inr ⟨hiv, hin⟩
  · rintro (⟨hiu, hin⟩ | ⟨hiv, hin⟩)
    · exact ⟨Or.inr (Or.inl hiu), hin⟩
    · exact ⟨Or.inr (Or.inr hiv), hin⟩

lemma run_binary_gate (n : ℕ) (gs : List Gate) (w : ℕ)
    (hw : n ≤ w) (hbound : w < n + gs.length)
    (g : Gate) (hg : gs[w - n]? = some g) (u v : ℕ)
    (hins : g.inputs = [u, v]) (hu : u < w) (hv : v < w)
    (x : List Bool) (hx : x.length = n) :
    (run gs x).getD w false =
      g.op.eval [(run gs x).getD u false, (run gs x).getD v false] := by
  have hj : w - n < gs.length := by omega
  have hgg : gs[w - n] = g :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hg)
  have heqw : n + (w - n) = w := by omega
  have heval := run_gate gs x (w - n) hj
  rw [hx, heqw, hgg, hins] at heval
  simpa only [List.map_cons, List.map_nil, if_pos hu, if_pos hv] using heval

def Positive {n : ℕ} : DMFormula n → Prop
  | .lit _ b => b = true
  | .and φ ψ => Positive φ ∧ Positive ψ
  | .or φ ψ => Positive φ ∧ Positive ψ

def formulaInputs {n : ℕ} : DMFormula n → Finset ℕ
  | .lit i _ => {i.val}
  | .and φ ψ => formulaInputs φ ∪ formulaInputs ψ
  | .or φ ψ => formulaInputs φ ∪ formulaInputs ψ

def Follows {n : ℕ} (gs : List Gate) : ℕ → DMFormula n → Prop
  | w, .lit i b => w = i.val ∧ b = true
  | w, .and φ ψ => ∃ g : Gate, ∃ u v : ℕ,
      n ≤ w ∧ gs[w - n]? = some g ∧ g.inputs = [u, v] ∧ g.op = .and ∧
        u < w ∧ v < w ∧ Follows gs u φ ∧ Follows gs v ψ
  | w, .or φ ψ => ∃ g : Gate, ∃ u v : ℕ,
      n ≤ w ∧ gs[w - n]? = some g ∧ g.inputs = [u, v] ∧ g.op = .or ∧
        u < w ∧ v < w ∧ Follows gs u φ ∧ Follows gs v ψ

lemma saturated_unfold (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1)
    (w : ℕ) (hw : w ∈ Cone n gs o) :
    ∃ φ : DMFormula n, Positive φ ∧ formulaInputs φ = coneInputs n gs w ∧
      φ.leaves = (coneInputs n gs w).card ∧ Follows gs w φ ∧
      ∀ x : List Bool, x.length = n →
        φ.eval (fun i => x.getD i.val false) = (run gs x).getD w false := by
  classical
  revert hw
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      have hwb := cone_bounded n gs o ho w hw
      by_cases hwn : w < n
      · have hinputs : coneInputs n gs w = {w} := by
          ext i
          rw [mem_coneInputs n gs w i hwb, cone_input_eq n gs w hwn]
          simp only [Set.mem_singleton_iff, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
        refine ⟨.lit ⟨w, hwn⟩ true, rfl, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
        · exact hinputs.symm
        · simp [DMFormula.leaves, hinputs]
        · intro x hx
          change x.getD w false = (run gs x).getD w false
          exact (run_input gs x w (by omega)).symm
      · have hwn' : n ≤ w := by omega
        have hwg := (mem_coneGates n gs o w ho).mpr ⟨hw, hwn'⟩
        obtain ⟨g, u, v, hlookup, hins, huv, hult, hvlt, hop⟩ :=
          saturated_binary_gate n gs hg o ho hsat w hwg
        have huc : u ∈ Cone n gs o :=
          cone_closed n gs o w hw hwn' g hlookup u (by simp [hins]) hult
        have hvc : v ∈ Cone n gs o :=
          cone_closed n gs o w hw hwn' g hlookup v (by simp [hins]) hvlt
        obtain ⟨φ, hφpos, hφinputs, hφleaves, hφfollow, hφeval⟩ := ih u hult huc
        obtain ⟨ψ, hψpos, hψinputs, hψleaves, hψfollow, hψeval⟩ := ih v hvlt hvc
        have huport : u ∈ portSet n gs w :=
          (portSet_mem n gs w g hlookup u).mpr (by simp [hins])
        have hvport : v ∈ portSet n gs w :=
          (portSet_mem n gs w g hlookup v).mpr (by simp [hins])
        have hdis : Disjoint (coneInputs n gs u) (coneInputs n gs v) := by
          apply Finset.disjoint_left.mpr
          intro i hiu hiv
          exact saturated_sibling_disjoint n gs hg o ho hsat w hwg u v
            huport hvport huv i
            ((mem_coneInputs n gs u i (hult.trans hwb)).mp hiu).1
            ((mem_coneInputs n gs v i (hvlt.trans hwb)).mp hiv).1
        have hinputs := coneInputs_binary n gs w hwn' hwb g hlookup u v hins hult hvlt
        have hcount : φ.leaves + ψ.leaves = (coneInputs n gs w).card := by
          rw [hφleaves, hψleaves, hinputs, Finset.card_union_of_disjoint hdis]
        have heval := run_binary_gate n gs w hwn' hwb g hlookup u v hins hult hvlt
        rcases hop with hop | hop
        · refine ⟨.and φ ψ, ⟨hφpos, hψpos⟩, ?_, hcount,
            ⟨g, u, v, hwn', hlookup, hins, hop, hult, hvlt, hφfollow, hψfollow⟩, ?_⟩
          · change formulaInputs φ ∪ formulaInputs ψ = coneInputs n gs w
            rw [hφinputs, hψinputs, hinputs]
          · intro x hx
            rw [DMFormula.eval, hφeval x hx, hψeval x hx, heval x hx]
            simp [hop, GateOp.eval]
        · refine ⟨.or φ ψ, ⟨hφpos, hψpos⟩, ?_, hcount,
            ⟨g, u, v, hwn', hlookup, hins, hop, hult, hvlt, hφfollow, hψfollow⟩, ?_⟩
          · change formulaInputs φ ∪ formulaInputs ψ = coneInputs n gs w
            rw [hφinputs, hψinputs, hinputs]
          · intro x hx
            rw [DMFormula.eval, hφeval x hx, hψeval x hx, heval x hx]
            simp [hop, GateOp.eval]

lemma H_minimum_formula (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    ∃ φ : DMFormula 6, Positive φ ∧ formulaInputs φ = {0, 1, 3, 4, 5} ∧
      φ.leaves = 5 ∧ Follows gs o φ ∧ ∀ x : List Bool, x.length = 6 →
        φ.eval (fun i => x.getD i.val false) = H x := by
  have hinputs := H_minimum_inputs gs hg o ho hf hfour
  have hsat : (coneInputs 6 gs o).card = (coneGates 6 gs o).card + 1 := by
    rw [hinputs, hfour] <;> simp
  obtain ⟨φ, hp, hi, hl, hfollow, he⟩ :=
    saturated_unfold 6 gs hg o ho hsat o (cone_self 6 gs o)
  refine ⟨φ, hp, hi.trans hinputs, ?_, hfollow, ?_⟩
  · simpa [hinputs] using hl
  · intro x hx
    exact (he x hx).trans (hf x hx)

lemma formulaInputs_card_le {n : ℕ} (φ : DMFormula n) :
    (formulaInputs φ).card ≤ φ.leaves := by
  induction φ with
  | lit i b => simp [formulaInputs, DMFormula.leaves]
  | and φ ψ ihφ ihψ =>
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihφ ihψ)
  | or φ ψ ihφ ihψ =>
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihφ ihψ)

lemma formula_tight_pair {n : ℕ} (φ ψ : DMFormula n)
    (ht : (formulaInputs φ ∪ formulaInputs ψ).card = φ.leaves + ψ.leaves) :
    (formulaInputs φ).card = φ.leaves ∧
    (formulaInputs ψ).card = ψ.leaves ∧ Disjoint (formulaInputs φ) (formulaInputs ψ) := by
  have hφ := formulaInputs_card_le φ
  have hψ := formulaInputs_card_le ψ
  have hu := Finset.card_union_le (formulaInputs φ) (formulaInputs ψ)
  refine ⟨by omega, by omega, ?_⟩
  exact Finset.card_union_eq_card_add_card.mp (by omega)

def formulaTerms {n : ℕ} : DMFormula n → Finset (Finset ℕ)
  | .lit i _ => {{i.val}}
  | .and φ ψ => (formulaTerms φ).biUnion
      (fun s => (formulaTerms ψ).image (fun t => s ∪ t))
  | .or φ ψ => formulaTerms φ ∪ formulaTerms ψ

def ReducedTerms (A : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ⊆ t → s = t

lemma mem_formulaTerms_and {n : ℕ} (φ ψ : DMFormula n) (r : Finset ℕ) :
    r ∈ formulaTerms (.and φ ψ) ↔
      ∃ s ∈ formulaTerms φ, ∃ t ∈ formulaTerms ψ, s ∪ t = r := by
  simp only [formulaTerms, Finset.mem_biUnion, Finset.mem_image]

lemma formulaTerm_subset {n : ℕ} (φ : DMFormula n) (s : Finset ℕ)
    (hs : s ∈ formulaTerms φ) : s ⊆ formulaInputs φ := by
  induction φ generalizing s with
  | lit i b =>
      have heq : s = {i.val} := by simpa only [formulaTerms, Finset.mem_singleton] using hs
      subst s
      exact Finset.Subset.refl _
  | and φ ψ ihφ ihψ =>
      obtain ⟨u, hu, v, hv, rfl⟩ := (mem_formulaTerms_and φ ψ s).mp hs
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union.mpr (Or.inl (ihφ u hu hi))
      · exact Finset.mem_union.mpr (Or.inr (ihψ v hv hi))
  | or φ ψ ihφ ihψ =>
      rcases Finset.mem_union.mp hs with hs | hs
      · exact fun i hi => Finset.mem_union.mpr (Or.inl (ihφ s hs hi))
      · exact fun i hi => Finset.mem_union.mpr (Or.inr (ihψ s hs hi))

lemma formulaTerm_nonempty {n : ℕ} (φ : DMFormula n) (s : Finset ℕ)
    (hs : s ∈ formulaTerms φ) : s.Nonempty := by
  induction φ generalizing s with
  | lit i b =>
      have heq : s = {i.val} := by simpa only [formulaTerms, Finset.mem_singleton] using hs
      exact ⟨i.val, by simp [heq]⟩
  | and φ ψ ihφ ihψ =>
      obtain ⟨u, hu, v, hv, rfl⟩ := (mem_formulaTerms_and φ ψ s).mp hs
      obtain ⟨i, hi⟩ := ihφ u hu
      exact ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩
  | or φ ψ ihφ ihψ =>
      rcases Finset.mem_union.mp hs with hs | hs
      · exact ihφ s hs
      · exact ihψ s hs

lemma separate_union_subset (X Y a b c d : Finset ℕ) (hdis : Disjoint X Y)
    (ha : a ⊆ X) (hb : b ⊆ Y) (hc : c ⊆ X) (hd : d ⊆ Y)
    (hsub : a ∪ b ⊆ c ∪ d) : a ⊆ c ∧ b ⊆ d := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp (hsub (Finset.mem_union.mpr (Or.inl hi))) with hic | hid
    · exact hic
    · exact False.elim (Finset.disjoint_left.mp hdis (ha hi) (hd hid))
  · intro i hi
    rcases Finset.mem_union.mp (hsub (Finset.mem_union.mpr (Or.inr hi))) with hic | hid
    · exact False.elim (Finset.disjoint_left.mp hdis (hc hic) (hb hi))
    · exact hid

lemma formulaTerms_reduced {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) : ReducedTerms (formulaTerms φ) := by
  revert ht
  induction φ with
  | lit i b =>
      intro ht s hs t ht' hst
      have hs' : s = {i.val} := by simpa only [formulaTerms, Finset.mem_singleton] using hs
      have ht'' : t = {i.val} := by simpa only [formulaTerms, Finset.mem_singleton] using ht'
      exact hs'.trans ht''.symm
  | and φ ψ ihφ ihψ =>
      intro ht
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      intro s hs t ht' hst
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_formulaTerms_and φ ψ s).mp hs
      obtain ⟨c, hc, d, hd, rfl⟩ := (mem_formulaTerms_and φ ψ t).mp ht'
      have hparts := separate_union_subset (formulaInputs φ) (formulaInputs ψ)
        a b c d hdis (formulaTerm_subset φ a ha) (formulaTerm_subset ψ b hb)
        (formulaTerm_subset φ c hc) (formulaTerm_subset ψ d hd) hst
      rw [ihφ htφ a ha c hc hparts.1, ihψ htψ b hb d hd hparts.2]
  | or φ ψ ihφ ihψ =>
      intro ht
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      intro s hs t ht' hst
      rcases Finset.mem_union.mp hs with hs | hs
      · rcases Finset.mem_union.mp ht' with ht' | ht'
        · exact ihφ htφ s hs t ht' hst
        · obtain ⟨i, hi⟩ := formulaTerm_nonempty φ s hs
          exact False.elim (Finset.disjoint_left.mp hdis
            (formulaTerm_subset φ s hs hi) (formulaTerm_subset ψ t ht' (hst hi)))
      · rcases Finset.mem_union.mp ht' with ht' | ht'
        · obtain ⟨i, hi⟩ := formulaTerm_nonempty ψ s hs
          exact False.elim (Finset.disjoint_left.mp hdis
            (formulaTerm_subset φ t ht' (hst hi)) (formulaTerm_subset ψ s hs hi))
        · exact ihψ htψ s hs t ht' hst

lemma formulaTerms_eval {n : ℕ} (φ : DMFormula n) (hp : Positive φ) (x : ℕ → Bool) :
    φ.eval (fun i => x i.val) = true ↔
      ∃ s ∈ formulaTerms φ, ∀ i ∈ s, x i = true := by
  revert hp
  induction φ with
  | lit i b =>
      intro hp
      change b = true at hp
      simp [DMFormula.eval, formulaTerms, hp]
  | and φ ψ ihφ ihψ =>
      intro hp
      rw [DMFormula.eval, Bool.and_eq_true, ihφ hp.1, ihψ hp.2]
      constructor
      · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
        refine ⟨s ∪ t, (mem_formulaTerms_and φ ψ _).mpr ⟨s, hs, t, ht, rfl⟩, ?_⟩
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hxs i hi
        · exact hxt i hi
      · rintro ⟨r, hr, hxr⟩
        obtain ⟨s, hs, t, ht, rfl⟩ := (mem_formulaTerms_and φ ψ r).mp hr
        exact ⟨⟨s, hs, fun i hi => hxr i (Finset.mem_union.mpr (Or.inl hi))⟩,
          ⟨t, ht, fun i hi => hxr i (Finset.mem_union.mpr (Or.inr hi))⟩⟩
  | or φ ψ ihφ ihψ =>
      intro hp
      rw [DMFormula.eval, Bool.or_eq_true, ihφ hp.1, ihψ hp.2]
      constructor
      · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
        · exact ⟨s, Finset.mem_union.mpr (Or.inl hs), hxs⟩
        · exact ⟨s, Finset.mem_union.mpr (Or.inr hs), hxs⟩
      · rintro ⟨s, hs, hxs⟩
        rcases Finset.mem_union.mp hs with hs | hs
        · exact Or.inl ⟨s, hs, hxs⟩
        · exact Or.inr ⟨s, hs, hxs⟩

lemma reducedTerms_unique (A B : Finset (Finset ℕ))
    (hA : ReducedTerms A) (hB : ReducedTerms B)
    (hdom : ∀ s : Finset ℕ, (∃ t ∈ A, t ⊆ s) ↔ ∃ t ∈ B, t ⊆ s) : A = B := by
  have hsub : ∀ X Y : Finset (Finset ℕ), ReducedTerms X →
      (∀ s, (∃ t ∈ X, t ⊆ s) ↔ ∃ t ∈ Y, t ⊆ s) → X ⊆ Y := by
    intro X Y hX hdom' s hs
    obtain ⟨t, ht, hts⟩ := (hdom' s).mp ⟨s, hs, fun _ hi => hi⟩
    obtain ⟨u, hu, hut⟩ := (hdom' t).mpr ⟨t, ht, fun _ hi => hi⟩
    have hus : u = s := hX u hu s hs (fun i hi => hts (hut hi))
    have hst : s ⊆ t := by simpa only [hus] using hut
    have hts' : t = s := Finset.Subset.antisymm hts hst
    simpa only [hts'] using ht
  exact Finset.Subset.antisymm (hsub A B hA hdom)
    (hsub B A hB (fun s => (hdom s).symm))

lemma getD_ofFn_at {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi)]
  simp only [List.getElem_ofFn]

def setInput (n : ℕ) (s : Finset ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i.val ∈ s))

lemma formula_eval_setInput {n : ℕ} (φ : DMFormula n) (s : Finset ℕ) :
    φ.eval (fun i => (setInput n s).getD i.val false) =
      φ.eval (fun i => decide (i.val ∈ s)) := by
  congr 1
  funext i
  exact getD_ofFn_at (fun j : Fin n => decide (j.val ∈ s)) i.val i.isLt

lemma H_setInput (s : Finset ℕ) :
    H (setInput 6 s) = true ↔
      ({0, 1, 4} : Finset ℕ) ⊆ s ∨ ({0, 1, 3, 5} : Finset ℕ) ⊆ s := by
  unfold H setInput
  rw [getD_ofFn_at _ 0 (by omega), getD_ofFn_at _ 1 (by omega),
    getD_ofFn_at _ 4 (by omega), getD_ofFn_at _ 3 (by omega),
    getD_ofFn_at _ 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  tauto

lemma H_termFamily_reduced : ReducedTerms
    ({{0, 1, 4}, {0, 1, 3, 5}} : Finset (Finset ℕ)) := by
  intro s hs t ht hst
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl
  · rcases ht with rfl | rfl
    · rfl
    · have h := hst (show 4 ∈ ({0, 1, 4} : Finset ℕ) by simp)
      simp at h
  · rcases ht with rfl | rfl
    · have h := hst (show 3 ∈ ({0, 1, 3, 5} : Finset ℕ) by simp)
      simp at h
    · rfl

lemma H_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = H x) :
    formulaTerms φ = ({{0, 1, 4}, {0, 1, 3, 5}} : Finset (Finset ℕ)) := by
  apply reducedTerms_unique _ _ (formulaTerms_reduced φ ht) H_termFamily_reduced
  intro s
  have hsem : φ.eval (fun i => decide (i.val ∈ s)) = H (setInput 6 s) := by
    rw [← formula_eval_setInput]
    exact hf _ (by simp [setInput])
  have hterms := formulaTerms_eval φ hp (fun i => decide (i ∈ s))
  have hsub : (∃ t ∈ formulaTerms φ, ∀ i ∈ t, decide (i ∈ s) = true) ↔
      ∃ t ∈ formulaTerms φ, t ⊆ s := by
    simp only [decide_eq_true_eq, Finset.subset_iff]
  rw [hsem, H_setInput] at hterms
  rw [← hsub, ← hterms]
  constructor
  · rintro (ha | hb)
    · exact ⟨{0, 1, 4}, by simp, ha⟩
    · exact ⟨{0, 1, 3, 5}, by simp, hb⟩
  · rintro ⟨t, ht, hts⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl hts
    · exact Or.inr hts

lemma separate_union_eq (X Y a b c d : Finset ℕ) (hdis : Disjoint X Y)
    (ha : a ⊆ X) (hb : b ⊆ Y) (hc : c ⊆ X) (hd : d ⊆ Y)
    (heq : a ∪ b = c ∪ d) : a = c ∧ b = d := by
  have hforward := separate_union_subset X Y a b c d hdis ha hb hc hd
    (fun i hi => by simpa only [heq] using hi)
  have hback := separate_union_subset X Y c d a b hdis hc hd ha hb
    (fun i hi => by simpa only [heq] using hi)
  exact ⟨Finset.Subset.antisymm hforward.1 hback.1,
    Finset.Subset.antisymm hforward.2 hback.2⟩

lemma formulaTerms_card_and {n : ℕ} (φ ψ : DMFormula n)
    (hdis : Disjoint (formulaInputs φ) (formulaInputs ψ)) :
    (formulaTerms (.and φ ψ)).card = (formulaTerms φ).card * (formulaTerms ψ).card := by
  have hbij : ((formulaTerms φ) ×ˢ (formulaTerms ψ)).card =
      (formulaTerms (.and φ ψ)).card := by
    apply Finset.card_bij (fun p _ => p.1 ∪ p.2)
    · intro p hp
      have hpm := Finset.mem_product.mp hp
      exact (mem_formulaTerms_and φ ψ _).mpr ⟨p.1, hpm.1, p.2, hpm.2, rfl⟩
    · intro p hp q hq heq
      have hpm := Finset.mem_product.mp hp
      have hqm := Finset.mem_product.mp hq
      have hparts := separate_union_eq (formulaInputs φ) (formulaInputs ψ)
        p.1 p.2 q.1 q.2 hdis (formulaTerm_subset φ p.1 hpm.1)
        (formulaTerm_subset ψ p.2 hpm.2) (formulaTerm_subset φ q.1 hqm.1)
        (formulaTerm_subset ψ q.2 hqm.2) heq
      exact Prod.ext hparts.1 hparts.2
    · intro s hs
      obtain ⟨u, hu, v, hv, heq⟩ := (mem_formulaTerms_and φ ψ s).mp hs
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, heq⟩
  simpa only [Finset.card_product] using hbij.symm

lemma formulaTerms_card_or {n : ℕ} (φ ψ : DMFormula n)
    (hdis : Disjoint (formulaInputs φ) (formulaInputs ψ)) :
    (formulaTerms (.or φ ψ)).card = (formulaTerms φ).card + (formulaTerms ψ).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro s hsφ hsψ
  obtain ⟨i, hi⟩ := formulaTerm_nonempty φ s hsφ
  exact Finset.disjoint_left.mp hdis (formulaTerm_subset φ s hsφ hi)
    (formulaTerm_subset ψ s hsψ hi)

def orNodes {n : ℕ} : DMFormula n → ℕ
  | .lit _ _ => 0
  | .and φ ψ => orNodes φ + orNodes ψ
  | .or φ ψ => orNodes φ + orNodes ψ + 1

lemma orNodes_bound {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) :
    orNodes φ + 1 ≤ (formulaTerms φ).card := by
  revert ht
  induction φ with
  | lit i b => intro ht; simp [orNodes, formulaTerms]
  | and φ ψ ihφ ihψ =>
      intro ht
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      have hφ := ihφ htφ
      have hψ := ihψ htψ
      have hmul := Nat.mul_le_mul hφ hψ
      rw [formulaTerms_card_and φ ψ hdis]
      change orNodes φ + orNodes ψ + 1 ≤ _
      nlinarith
  | or φ ψ ihφ ihψ =>
      intro ht
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      have hφ := ihφ htφ
      have hψ := ihψ htψ
      rw [formulaTerms_card_or φ ψ hdis]
      change orNodes φ + orNodes ψ + 1 + 1 ≤ _
      omega

lemma formulaTerms_card_one_of_zero_or {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) (hz : orNodes φ = 0) :
    (formulaTerms φ).card = 1 := by
  revert ht hz
  induction φ with
  | lit i b => intro ht hz; simp [formulaTerms]
  | and φ ψ ihφ ihψ =>
      intro ht hz
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      change orNodes φ + orNodes ψ = 0 at hz
      rw [formulaTerms_card_and φ ψ hdis, ihφ htφ (by omega), ihψ htψ (by omega)]
  | or φ ψ ihφ ihψ =>
      intro ht hz
      change orNodes φ + orNodes ψ + 1 = 0 at hz
      omega

lemma H_formula_one_or (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = H x) : orNodes φ = 1 := by
  have hne : ({0, 1, 4} : Finset ℕ) ≠ {0, 1, 3, 5} := by
    intro heq
    have h : 4 ∈ ({0, 1, 3, 5} : Finset ℕ) := by
      rw [← heq]
      simp
    simp at h
  have hcard : (formulaTerms φ).card = 2 := by
    rw [H_formulaTerms φ hp ht hf] <;> simp [hne]
  have hupper := orNodes_bound φ ht
  have hnonzero : orNodes φ ≠ 0 := by
    intro hz
    have hone := formulaTerms_card_one_of_zero_or φ ht hz
    omega
  omega

lemma H_minimum_formula_structure (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    ∃ φ : DMFormula 6, Positive φ ∧ Follows gs o φ ∧
      formulaInputs φ = {0, 1, 3, 4, 5} ∧ φ.leaves = 5 ∧ orNodes φ = 1 ∧
      formulaTerms φ = {{0, 1, 4}, {0, 1, 3, 5}} ∧
      ∀ x : List Bool, x.length = 6 → φ.eval (fun i => x.getD i.val false) = H x := by
  obtain ⟨φ, hp, hi, hl, hfollow, heval⟩ := H_minimum_formula gs hg o ho hf hfour
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  exact ⟨φ, hp, hfollow, hi, hl, H_formula_one_or φ hp ht heval,
    H_formulaTerms φ hp ht heval, heval⟩

def Occurs {n : ℕ} (χ : DMFormula n) : DMFormula n → Prop
  | .lit i b => χ = .lit i b
  | .and φ ψ => χ = .and φ ψ ∨ Occurs χ φ ∨ Occurs χ ψ
  | .or φ ψ => χ = .or φ ψ ∨ Occurs χ φ ∨ Occurs χ ψ

lemma occurs_self {n : ℕ} (φ : DMFormula n) : Occurs φ φ := by
  cases φ with
  | lit i b => exact rfl
  | and φ ψ => exact Or.inl rfl
  | or φ ψ => exact Or.inl rfl

lemma occurs_positive {n : ℕ} (χ φ : DMFormula n)
    (hp : Positive φ) (hoc : Occurs χ φ) : Positive χ := by
  revert hp hoc
  induction φ with
  | lit i b =>
      intro hp hoc
      change χ = .lit i b at hoc
      simpa only [hoc] using hp
  | and φ ψ ihφ ihψ =>
      intro hp hoc
      rcases hoc with rfl | hoc | hoc
      · exact hp
      · exact ihφ hp.1 hoc
      · exact ihψ hp.2 hoc
  | or φ ψ ihφ ihψ =>
      intro hp hoc
      rcases hoc with rfl | hoc | hoc
      · exact hp
      · exact ihφ hp.1 hoc
      · exact ihψ hp.2 hoc

lemma occurs_tight {n : ℕ} (χ φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) (hoc : Occurs χ φ) :
    (formulaInputs χ).card = χ.leaves := by
  revert ht hoc
  induction φ with
  | lit i b =>
      intro ht hoc
      change χ = .lit i b at hoc
      simpa only [hoc] using ht
  | and φ ψ ihφ ihψ =>
      intro ht hoc
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      rcases hoc with rfl | hoc | hoc
      · exact ht
      · exact ihφ htφ hoc
      · exact ihψ htψ hoc
  | or φ ψ ihφ ihψ =>
      intro ht hoc
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      rcases hoc with rfl | hoc | hoc
      · exact ht
      · exact ihφ htφ hoc
      · exact ihψ htψ hoc

lemma follows_occurs {n : ℕ} (gs : List Gate) (χ φ : DMFormula n) (w : ℕ)
    (hf : Follows gs w φ) (hoc : Occurs χ φ) :
    ∃ z ∈ Cone n gs w, Follows gs z χ := by
  revert hf hoc
  induction φ generalizing w with
  | lit i b =>
      intro hf hoc
      change χ = .lit i b at hoc
      exact ⟨w, cone_self n gs w, by simpa only [hoc] using hf⟩
  | and φ ψ ihφ ihψ =>
      intro hf hoc
      rcases hoc with rfl | hoc | hoc
      · exact ⟨w, cone_self n gs w, hf⟩
      · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hφ, hψ⟩ := hf
        obtain ⟨z, hz, hχ⟩ := ihφ u hφ hoc
        have huc : u ∈ Cone n gs w :=
          cone_closed n gs w w (cone_self n gs w) hwn g hlookup u (by simp [hins]) hult
        exact ⟨z, cone_trans n gs w u huc hz, hχ⟩
      · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hφ, hψ⟩ := hf
        obtain ⟨z, hz, hχ⟩ := ihψ v hψ hoc
        have hvc : v ∈ Cone n gs w :=
          cone_closed n gs w w (cone_self n gs w) hwn g hlookup v (by simp [hins]) hvlt
        exact ⟨z, cone_trans n gs w v hvc hz, hχ⟩
  | or φ ψ ihφ ihψ =>
      intro hf hoc
      rcases hoc with rfl | hoc | hoc
      · exact ⟨w, cone_self n gs w, hf⟩
      · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hφ, hψ⟩ := hf
        obtain ⟨z, hz, hχ⟩ := ihφ u hφ hoc
        have huc : u ∈ Cone n gs w :=
          cone_closed n gs w w (cone_self n gs w) hwn g hlookup u (by simp [hins]) hult
        exact ⟨z, cone_trans n gs w u huc hz, hχ⟩
      · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hφ, hψ⟩ := hf
        obtain ⟨z, hz, hχ⟩ := ihψ v hψ hoc
        have hvc : v ∈ Cone n gs w :=
          cone_closed n gs w w (cone_self n gs w) hwn g hlookup v (by simp [hins]) hvlt
        exact ⟨z, cone_trans n gs w v hvc hz, hχ⟩

lemma formulaTerms_zero_or {n : ℕ} (φ : DMFormula n) (hz : orNodes φ = 0) :
    formulaTerms φ = {formulaInputs φ} := by
  revert hz
  induction φ with
  | lit i b => intro hz; rfl
  | and φ ψ ihφ ihψ =>
      intro hz
      change orNodes φ + orNodes ψ = 0 at hz
      simp [formulaTerms, ihφ (by omega), ihψ (by omega), formulaInputs]
  | or φ ψ ihφ ihψ =>
      intro hz
      change orNodes φ + orNodes ψ + 1 = 0 at hz
      omega

lemma one_or_core {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) (hone : orNodes φ = 1) :
    ∃ C : Finset ℕ, ∃ p q : DMFormula n,
      Occurs (.or p q) φ ∧ orNodes p = 0 ∧ orNodes q = 0 ∧
      Disjoint C (formulaInputs p ∪ formulaInputs q) ∧
      formulaInputs φ = C ∪ (formulaInputs p ∪ formulaInputs q) ∧
      formulaTerms φ = {C ∪ formulaInputs p, C ∪ formulaInputs q} := by
  revert ht hone
  induction φ with
  | lit i b => intro ht hone; simp [orNodes] at hone
  | and φ ψ ihφ ihψ =>
      intro ht hone
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      change orNodes φ + orNodes ψ = 1 at hone
      by_cases hzero : orNodes φ = 0
      · obtain ⟨C, p, q, hoc, hp, hq, hC, hin, hterms⟩ := ihψ htψ (by omega)
        have hcore : formulaInputs p ∪ formulaInputs q ⊆ formulaInputs ψ := by
          rw [hin]
          exact fun i hi => Finset.mem_union.mpr (Or.inr hi)
        refine ⟨formulaInputs φ ∪ C, p, q, Or.inr (Or.inr hoc), hp, hq, ?_, ?_, ?_⟩
        · apply Finset.disjoint_left.mpr
          intro i hi hicore
          rcases Finset.mem_union.mp hi with hi | hi
          · exact Finset.disjoint_left.mp hdis hi (hcore hicore)
          · exact Finset.disjoint_left.mp hC hi hicore
        · change formulaInputs φ ∪ formulaInputs ψ = _
          rw [hin, Finset.union_assoc]
        · simp [formulaTerms, formulaTerms_zero_or φ hzero, hterms,
            Finset.union_assoc]
      · have hzero' : orNodes ψ = 0 := by omega
        obtain ⟨C, p, q, hoc, hp, hq, hC, hin, hterms⟩ := ihφ htφ (by omega)
        have hcore : formulaInputs p ∪ formulaInputs q ⊆ formulaInputs φ := by
          rw [hin]
          exact fun i hi => Finset.mem_union.mpr (Or.inr hi)
        refine ⟨C ∪ formulaInputs ψ, p, q, Or.inr (Or.inl hoc), hp, hq, ?_, ?_, ?_⟩
        · apply Finset.disjoint_left.mpr
          intro i hi hicore
          rcases Finset.mem_union.mp hi with hi | hi
          · exact Finset.disjoint_left.mp hC hi hicore
          · exact Finset.disjoint_left.mp hdis (hcore hicore) hi
        · change formulaInputs φ ∪ formulaInputs ψ = _
          rw [hin]
          ext i
          simp only [Finset.mem_union]
          tauto
        · simp [formulaTerms, formulaTerms_zero_or ψ hzero', hterms,
            Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  | or φ ψ ihφ ihψ =>
      intro ht hone
      change orNodes φ + orNodes ψ + 1 = 1 at hone
      have hφ : orNodes φ = 0 := by omega
      have hψ : orNodes ψ = 0 := by omega
      refine ⟨∅, φ, ψ, Or.inl rfl, hφ, hψ, by simp, by simp [formulaInputs], ?_⟩
      simp [formulaTerms, formulaTerms_zero_or φ hφ, formulaTerms_zero_or ψ hψ]

lemma pair_term_families (A B U V : Finset ℕ) (hne : U ≠ V)
    (heq : ({A, B} : Finset (Finset ℕ)) = {U, V}) :
    (A = U ∧ B = V) ∨ (A = V ∧ B = U) := by
  have hA : A = U ∨ A = V := by
    have ha : A ∈ ({U, V} : Finset (Finset ℕ)) := by rw [← heq]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
  have hB : B = U ∨ B = V := by
    have hb : B ∈ ({U, V} : Finset (Finset ℕ)) := by rw [← heq]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hb
  have hU : U ∈ ({A, B} : Finset (Finset ℕ)) := by rw [heq]; simp
  have hV : V ∈ ({A, B} : Finset (Finset ℕ)) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU hV
  grind

lemma disjoint_core_inter (C P Q : Finset ℕ) (hdis : Disjoint P Q) :
    (C ∪ P) ∩ (C ∪ Q) = C := by
  ext i
  constructor
  · intro hi
    obtain ⟨hip, hiq⟩ := Finset.mem_inter.mp hi
    rcases Finset.mem_union.mp hip with hic | hip
    · exact hic
    · rcases Finset.mem_union.mp hiq with hic | hiq
      · exact hic
      · exact False.elim (Finset.disjoint_left.mp hdis hip hiq)
  · intro hi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union.mpr (Or.inl hi), Finset.mem_union.mpr (Or.inl hi)⟩

lemma disjoint_core_sdiff (C P : Finset ℕ) (hdis : Disjoint C P) :
    (C ∪ P) \ C = P := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi, hic⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact False.elim (hic hi)
    · exact hi
  · intro hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hi),
      fun hic => Finset.disjoint_left.mp hdis hic hi⟩

lemma H_core_labels (C P Q : Finset ℕ)
    (hC : Disjoint C (P ∪ Q)) (hPQ : Disjoint P Q)
    (hterms : ({C ∪ P, C ∪ Q} : Finset (Finset ℕ)) = {{0, 1, 4}, {0, 1, 3, 5}}) :
    C = {0, 1} ∧ ((P = {4} ∧ Q = {3, 5}) ∨ (P = {3, 5} ∧ Q = {4})) := by
  have hne : ({0, 1, 4} : Finset ℕ) ≠ {0, 1, 3, 5} := by
    intro heq
    have h : 4 ∈ ({0, 1, 3, 5} : Finset ℕ) := by rw [← heq]; simp
    simp at h
  have hinter : ({0, 1, 4} : Finset ℕ) ∩ {0, 1, 3, 5} = {0, 1} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hleft : ({0, 1, 4} : Finset ℕ) \ {0, 1} = {4} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hright : ({0, 1, 3, 5} : Finset ℕ) \ {0, 1} = {3, 5} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hrecover : ∀ P Q : Finset ℕ, Disjoint C (P ∪ Q) → Disjoint P Q →
      C ∪ P = {0, 1, 4} → C ∪ Q = {0, 1, 3, 5} →
      C = {0, 1} ∧ P = {4} ∧ Q = {3, 5} := by
    intro P Q hC hPQ hp hq
    have hc : C = {0, 1} := by
      rw [← hinter, ← hp, ← hq, disjoint_core_inter C P Q hPQ]
    have hCP : Disjoint C P := Finset.disjoint_left.mpr
      (fun i hi hj => Finset.disjoint_left.mp hC hi (Finset.mem_union.mpr (Or.inl hj)))
    have hCQ : Disjoint C Q := Finset.disjoint_left.mpr
      (fun i hi hj => Finset.disjoint_left.mp hC hi (Finset.mem_union.mpr (Or.inr hj)))
    have hp' : P = ({0, 1, 4} : Finset ℕ) \ {0, 1} := by
      rw [← hc, ← hp, disjoint_core_sdiff C P hCP]
    have hq' : Q = ({0, 1, 3, 5} : Finset ℕ) \ {0, 1} := by
      rw [← hc, ← hq, disjoint_core_sdiff C Q hCQ]
    exact ⟨hc, hp'.trans hleft, hq'.trans hright⟩
  rcases pair_term_families (C ∪ P) (C ∪ Q) _ _ hne hterms with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨hc, hp', hq'⟩ := hrecover P Q hC hPQ hp hq
    exact ⟨hc, Or.inl ⟨hp', hq'⟩⟩
  · obtain ⟨hc, hq', hp'⟩ := hrecover Q P (by simpa only [Finset.union_comm] using hC)
      hPQ.symm hq hp
    exact ⟨hc, Or.inr ⟨hp', hq'⟩⟩

lemma H_or_core (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = H x) :
    ∃ p q : DMFormula 6, Occurs (.or p q) φ ∧
      Positive p ∧ Positive q ∧ orNodes p = 0 ∧ orNodes q = 0 ∧
      (formulaInputs p).card = p.leaves ∧ (formulaInputs q).card = q.leaves ∧
      ((formulaInputs p = {4} ∧ formulaInputs q = {3, 5}) ∨
       (formulaInputs p = {3, 5} ∧ formulaInputs q = {4})) := by
  obtain ⟨C, p, q, hoc, hp0, hq0, hC, hin, hterms⟩ :=
    one_or_core φ ht (H_formula_one_or φ hp ht hf)
  have hpos : Positive (.or p q) := occurs_positive _ φ hp hoc
  have htcore := occurs_tight (.or p q) φ ht hoc
  obtain ⟨htp, htq, hdis⟩ := formula_tight_pair p q htcore
  have hlabels := H_core_labels C (formulaInputs p) (formulaInputs q) hC hdis
    (hterms.symm.trans (H_formulaTerms φ hp ht hf))
  exact ⟨p, q, hoc, hpos.1, hpos.2, hp0, hq0, htp, htq, hlabels.2⟩

lemma formula_leaves_positive {n : ℕ} (φ : DMFormula n) : 0 < φ.leaves := by
  induction φ with
  | lit i b => exact Nat.zero_lt_one
  | and φ ψ ihφ ihψ => change 0 < φ.leaves + ψ.leaves; omega
  | or φ ψ ihφ ihψ => change 0 < φ.leaves + ψ.leaves; omega

lemma one_leaf_positive {n : ℕ} (φ : DMFormula n) (hp : Positive φ)
    (hl : φ.leaves = 1) : ∃ i : Fin n, φ = .lit i true := by
  cases φ with
  | lit i b =>
      change b = true at hp
      exact ⟨i, by rw [hp]⟩
  | and φ ψ =>
      have hφ := formula_leaves_positive φ
      have hψ := formula_leaves_positive ψ
      change φ.leaves + ψ.leaves = 1 at hl
      omega
  | or φ ψ =>
      have hφ := formula_leaves_positive φ
      have hψ := formula_leaves_positive ψ
      change φ.leaves + ψ.leaves = 1 at hl
      omega

lemma two_leaf_zero_or {n : ℕ} (φ : DMFormula n) (hp : Positive φ)
    (hz : orNodes φ = 0) (hl : φ.leaves = 2) :
    ∃ i j : Fin n, φ = .and (.lit i true) (.lit j true) := by
  cases φ with
  | lit i b => simp [DMFormula.leaves] at hl
  | and φ ψ =>
      have hφ := formula_leaves_positive φ
      have hψ := formula_leaves_positive ψ
      change φ.leaves + ψ.leaves = 2 at hl
      obtain ⟨i, hi⟩ := one_leaf_positive φ hp.1 (by omega)
      obtain ⟨j, hj⟩ := one_leaf_positive ψ hp.2 (by omega)
      exact ⟨i, j, by rw [hi, hj]⟩
  | or φ ψ =>
      change orNodes φ + orNodes ψ + 1 = 0 at hz
      omega

def DFShape (φ : DMFormula 6) : Prop :=
  φ = .and (.lit 3 true) (.lit 5 true) ∨ φ = .and (.lit 5 true) (.lit 3 true)

def VShape (φ : DMFormula 6) : Prop :=
  ∃ p q : DMFormula 6, φ = .or p q ∧
    ((p = .lit 4 true ∧ DFShape q) ∨ (q = .lit 4 true ∧ DFShape p))

lemma singleton_e_shape (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves) (hi : formulaInputs φ = {4}) :
    φ = .lit 4 true := by
  have hl : φ.leaves = 1 := by simpa only [hi, Finset.card_singleton] using ht.symm
  obtain ⟨i, heq⟩ := one_leaf_positive φ hp hl
  have himem : i.val ∈ ({4} : Finset ℕ) := by
    rw [← hi, heq]
    simp [formulaInputs]
  have hiv : i.val = 4 := Finset.mem_singleton.mp himem
  have hii : i = (4 : Fin 6) := Fin.ext hiv
  simpa only [hii] using heq

lemma pair_df_shape (φ : DMFormula 6) (hp : Positive φ) (hz : orNodes φ = 0)
    (ht : (formulaInputs φ).card = φ.leaves) (hi : formulaInputs φ = {3, 5}) :
    DFShape φ := by
  have hl : φ.leaves = 2 := by simpa [hi] using ht.symm
  obtain ⟨i, j, heq⟩ := two_leaf_zero_or φ hp hz hl
  have himem : i.val ∈ ({3, 5} : Finset ℕ) := by
    rw [← hi, heq]
    simp [formulaInputs]
  have hjmem : j.val ∈ ({3, 5} : Finset ℕ) := by
    rw [← hi, heq]
    simp [formulaInputs]
  have hij : i.val ≠ j.val := by
    intro hij
    have h := ht
    simp [heq, formulaInputs, DMFormula.leaves, hij] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at himem hjmem
  rcases himem with hi3 | hi5
  · rcases hjmem with hj3 | hj5
    · exact False.elim (hij (hi3.trans hj3.symm))
    · have hii : i = (3 : Fin 6) := Fin.ext hi3
      have hjj : j = (5 : Fin 6) := Fin.ext hj5
      exact Or.inl (by simpa only [hii, hjj] using heq)
  · rcases hjmem with hj3 | hj5
    · have hii : i = (5 : Fin 6) := Fin.ext hi5
      have hjj : j = (3 : Fin 6) := Fin.ext hj3
      exact Or.inr (by simpa only [hii, hjj] using heq)
    · exact False.elim (hij (hi5.trans hj5.symm))

lemma H_has_V_shape (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = H x) :
    ∃ χ : DMFormula 6, Occurs χ φ ∧ VShape χ := by
  obtain ⟨p, q, hoc, hp, hq, hp0, hq0, htp, htq, hlabels⟩ := H_or_core φ hp ht hf
  refine ⟨.or p q, hoc, p, q, rfl, ?_⟩
  rcases hlabels with ⟨hip, hiq⟩ | ⟨hip, hiq⟩
  · exact Or.inl ⟨singleton_e_shape p hp htp hip, pair_df_shape q hq hq0 htq hiq⟩
  · exact Or.inr ⟨singleton_e_shape q hq htq hiq, pair_df_shape p hp hp0 htp hip⟩

lemma follows_DFShape (gs : List Gate) (w : ℕ) (φ : DMFormula 6)
    (hf : Follows gs w φ) (hshape : DFShape φ) :
    ∃ g : Gate, 6 ≤ w ∧ gs[w - 6]? = some g ∧ g.op = .and ∧
      (g.inputs = [3, 5] ∨ g.inputs = [5, 3]) := by
  rcases hshape with rfl | rfl
  · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hu, hv⟩ := hf
    have hu' : u = 3 := hu.1
    have hv' : v = 5 := hv.1
    exact ⟨g, hwn, hlookup, hop, Or.inl (by simpa only [hu', hv'] using hins)⟩
  · obtain ⟨g, u, v, hwn, hlookup, hins, hop, hult, hvlt, hu, hv⟩ := hf
    have hu' : u = 5 := hu.1
    have hv' : v = 3 := hv.1
    exact ⟨g, hwn, hlookup, hop, Or.inr (by simpa only [hu', hv'] using hins)⟩

lemma follows_VShape (gs : List Gate) (v : ℕ) (φ : DMFormula 6)
    (hf : Follows gs v φ) (hshape : VShape φ) :
    ∃ u ∈ Cone 6 gs v, ∃ g h : Gate,
      6 ≤ u ∧ 6 ≤ v ∧ u < v ∧ gs[u - 6]? = some g ∧ gs[v - 6]? = some h ∧
      g.op = .and ∧ h.op = .or ∧
      (g.inputs = [3, 5] ∨ g.inputs = [5, 3]) ∧
      (h.inputs = [4, u] ∨ h.inputs = [u, 4]) := by
  obtain ⟨p, q, rfl, hshape⟩ := hshape
  obtain ⟨h, r, s, hvn, hlookup, hins, hop, hrlt, hslt, hp, hq⟩ := hf
  rcases hshape with ⟨rfl, hqshape⟩ | ⟨rfl, hpshape⟩
  · have hr : r = 4 := hp.1
    obtain ⟨g, hsn, hg, hgop, hgins⟩ := follows_DFShape gs s q hq hqshape
    have hsc : s ∈ Cone 6 gs v := cone_closed 6 gs v v (cone_self 6 gs v)
      hvn h hlookup s (by simp [hins]) hslt
    exact ⟨s, hsc, g, h, hsn, hvn, hslt, hg, hlookup, hgop, hop, hgins,
      Or.inl (by simpa only [hr] using hins)⟩
  · have hs : s = 4 := hq.1
    obtain ⟨g, hrn, hg, hgop, hgins⟩ := follows_DFShape gs r p hp hpshape
    have hrc : r ∈ Cone 6 gs v := cone_closed 6 gs v v (cone_self 6 gs v)
      hvn h hlookup r (by simp [hins]) hrlt
    exact ⟨r, hrc, g, h, hrn, hvn, hrlt, hg, hlookup, hgop, hop, hgins,
      Or.inr (by simpa only [hs] using hins)⟩

lemma H_minimum_forced_core (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    ∃ u ∈ coneGates 6 gs o, ∃ v ∈ coneGates 6 gs o, ∃ g h : Gate,
      u < v ∧ gs[u - 6]? = some g ∧ gs[v - 6]? = some h ∧
      g.op = .and ∧ h.op = .or ∧
      (g.inputs = [3, 5] ∨ g.inputs = [5, 3]) ∧
      (h.inputs = [4, u] ∨ h.inputs = [u, 4]) := by
  obtain ⟨φ, hp, hi, hl, hfollow, heval⟩ := H_minimum_formula gs hg o ho hf hfour
  have ht : (formulaInputs φ).card = φ.leaves := by simp [hi, hl]
  obtain ⟨χ, hoc, hshape⟩ := H_has_V_shape φ hp ht heval
  obtain ⟨v, hvc, hvfollow⟩ := follows_occurs gs χ φ o hfollow hoc
  obtain ⟨u, huc, g, h, hun, hvn, huv, hgu, hgv, hgop, hhop, hgin, hhin⟩ :=
    follows_VShape gs v χ hvfollow hshape
  exact ⟨u, (mem_coneGates 6 gs o u ho).mpr ⟨cone_trans 6 gs o v hvc huc, hun⟩,
    v, (mem_coneGates 6 gs o v ho).mpr ⟨hvc, hvn⟩,
    g, h, huv, hgu, hgv, hgop, hhop, hgin, hhin⟩

def AndJoin {n : ℕ} (φ ψ χ : DMFormula n) : Prop :=
  φ = .and ψ χ ∨ φ = .and χ ψ

lemma andJoin_swap {n : ℕ} (φ ψ χ : DMFormula n) (h : AndJoin φ ψ χ) :
    AndJoin φ χ ψ := h.symm

lemma andJoin_inputs {n : ℕ} (φ ψ χ : DMFormula n) (h : AndJoin φ ψ χ) :
    formulaInputs φ = formulaInputs ψ ∪ formulaInputs χ := by
  rcases h with rfl | rfl
  · rfl
  · exact Finset.union_comm _ _

lemma occurs_measures {n : ℕ} (χ φ : DMFormula n) (h : Occurs χ φ) :
    χ.leaves ≤ φ.leaves ∧ orNodes χ ≤ orNodes φ := by
  revert h
  induction φ with
  | lit i b =>
      intro h
      change χ = .lit i b at h
      subst χ
      exact ⟨le_rfl, le_rfl⟩
  | and φ ψ ihφ ihψ =>
      intro h
      rcases h with rfl | h | h
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨hl, ho⟩ := ihφ h
        change χ.leaves ≤ φ.leaves + ψ.leaves ∧
          orNodes χ ≤ orNodes φ + orNodes ψ
        constructor <;> omega
      · obtain ⟨hl, ho⟩ := ihψ h
        change χ.leaves ≤ φ.leaves + ψ.leaves ∧
          orNodes χ ≤ orNodes φ + orNodes ψ
        constructor <;> omega
  | or φ ψ ihφ ihψ =>
      intro h
      rcases h with rfl | h | h
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨hl, ho⟩ := ihφ h
        change χ.leaves ≤ φ.leaves + ψ.leaves ∧
          orNodes χ ≤ orNodes φ + orNodes ψ + 1
        constructor <;> omega
      · obtain ⟨hl, ho⟩ := ihψ h
        change χ.leaves ≤ φ.leaves + ψ.leaves ∧
          orNodes χ ≤ orNodes φ + orNodes ψ + 1
        constructor <;> omega

lemma occurs_eq_of_leaves {n : ℕ} (χ φ : DMFormula n)
    (hoc : Occurs χ φ) (hl : χ.leaves = φ.leaves) : χ = φ := by
  cases φ with
  | lit i b => exact hoc
  | and φ ψ =>
      rcases hoc with heq | hoc | hoc
      · exact heq
      · have hle := (occurs_measures χ φ hoc).1
        have hpos := formula_leaves_positive ψ
        change χ.leaves = φ.leaves + ψ.leaves at hl
        omega
      · have hle := (occurs_measures χ ψ hoc).1
        have hpos := formula_leaves_positive φ
        change χ.leaves = φ.leaves + ψ.leaves at hl
        omega
  | or φ ψ =>
      rcases hoc with heq | hoc | hoc
      · exact heq
      · have hle := (occurs_measures χ φ hoc).1
        have hpos := formula_leaves_positive ψ
        change χ.leaves = φ.leaves + ψ.leaves at hl
        omega
      · have hle := (occurs_measures χ ψ hoc).1
        have hpos := formula_leaves_positive φ
        change χ.leaves = φ.leaves + ψ.leaves at hl
        omega

lemma occurs_and_step {n : ℕ} (χ φ : DMFormula n)
    (hp : Positive φ) (hoc : Occurs χ φ) (hne : χ ≠ φ)
    (hor : orNodes φ = orNodes χ) :
    ∃ ρ σ : DMFormula n, AndJoin φ ρ σ ∧ Occurs χ ρ ∧
      Positive ρ ∧ Positive σ ∧ orNodes ρ = orNodes χ ∧ orNodes σ = 0 ∧
      φ.leaves = ρ.leaves + σ.leaves := by
  cases φ with
  | lit i b => exact False.elim (hne hoc)
  | and φ ψ =>
      change orNodes φ + orNodes ψ = orNodes χ at hor
      rcases hoc with heq | hoc | hoc
      · exact False.elim (hne heq)
      · have hle := (occurs_measures χ φ hoc).2
        exact ⟨φ, ψ, Or.inl rfl, hoc, hp.1, hp.2, by omega, by omega, rfl⟩
      · have hle := (occurs_measures χ ψ hoc).2
        refine ⟨ψ, φ, Or.inr rfl, hoc, hp.2, hp.1, by omega, by omega, ?_⟩
        exact Nat.add_comm _ _
  | or φ ψ =>
      change orNodes φ + orNodes ψ + 1 = orNodes χ at hor
      rcases hoc with heq | hoc | hoc
      · exact False.elim (hne heq)
      · have hle := (occurs_measures χ φ hoc).2
        omega
      · have hle := (occurs_measures χ ψ hoc).2
        omega

lemma one_and_extension {n : ℕ} (χ φ : DMFormula n)
    (hp : Positive φ) (hoc : Occurs χ φ)
    (hor : orNodes φ = orNodes χ) (hl : φ.leaves = χ.leaves + 1) :
    ∃ i : Fin n, AndJoin φ (.lit i true) χ := by
  have hne : χ ≠ φ := by intro heq; rw [heq] at hl; omega
  obtain ⟨ρ, σ, hj, hocρ, hpρ, hpσ, horρ, horσ, hlφ⟩ :=
    occurs_and_step χ φ hp hoc hne hor
  have hle := (occurs_measures χ ρ hocρ).1
  have hpos := formula_leaves_positive σ
  have heq : χ = ρ := occurs_eq_of_leaves χ ρ hocρ (by omega)
  obtain ⟨i, hi⟩ := one_leaf_positive σ hpσ (by omega)
  refine ⟨i, ?_⟩
  simpa only [← heq, hi] using andJoin_swap φ ρ σ hj

def TwoAndExtension {n : ℕ} (χ φ : DMFormula n) (i j : Fin n) : Prop :=
  (∃ p : DMFormula n, AndJoin p (.lit i true) (.lit j true) ∧ AndJoin φ p χ) ∨
  (∃ p : DMFormula n, AndJoin p (.lit i true) χ ∧ AndJoin φ (.lit j true) p)

lemma two_and_extension {n : ℕ} (χ φ : DMFormula n)
    (hp : Positive φ) (hoc : Occurs χ φ)
    (hor : orNodes φ = orNodes χ) (hl : φ.leaves = χ.leaves + 2) :
    ∃ i j : Fin n, TwoAndExtension χ φ i j := by
  have hne : χ ≠ φ := by intro heq; rw [heq] at hl; omega
  obtain ⟨ρ, σ, hj, hocρ, hpρ, hpσ, horρ, horσ, hlφ⟩ :=
    occurs_and_step χ φ hp hoc hne hor
  have hle := (occurs_measures χ ρ hocρ).1
  have hpos := formula_leaves_positive σ
  have hs : σ.leaves = 1 ∨ σ.leaves = 2 := by omega
  rcases hs with hs | hs
  · obtain ⟨j, hjlit⟩ := one_leaf_positive σ hpσ hs
    obtain ⟨i, hi⟩ := one_and_extension χ ρ hpρ hocρ horρ (by omega)
    refine ⟨i, j, Or.inr ⟨ρ, hi, ?_⟩⟩
    simpa only [hjlit] using andJoin_swap φ ρ σ hj
  · have heq : χ = ρ := occurs_eq_of_leaves χ ρ hocρ (by omega)
    obtain ⟨i, j, hij⟩ := two_leaf_zero_or σ hpσ horσ hs
    refine ⟨i, j, Or.inl ⟨σ, Or.inl hij, ?_⟩⟩
    simpa only [← heq] using andJoin_swap φ ρ σ hj

lemma twoAndExtension_inputs {n : ℕ} (χ φ : DMFormula n) (i j : Fin n)
    (h : TwoAndExtension χ φ i j) :
    formulaInputs φ = {i.val, j.val} ∪ formulaInputs χ := by
  rcases h with ⟨p, hp, hφ⟩ | ⟨p, hp, hφ⟩
  · rw [andJoin_inputs φ p χ hφ, andJoin_inputs p _ _ hp]
    simp only [formulaInputs, Finset.singleton_union]
  · rw [andJoin_inputs φ _ p hφ, andJoin_inputs p _ χ hp]
    simp only [formulaInputs, Finset.singleton_union]
    ext a
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto

lemma VShape_measures (χ : DMFormula 6) (h : VShape χ) :
    χ.leaves = 3 ∧ orNodes χ = 1 ∧ formulaInputs χ = {3, 4, 5} := by
  obtain ⟨p, q, rfl, h⟩ := h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with rfl | rfl <;>
      simp [DMFormula.leaves, orNodes, formulaInputs] <;> decide
  · rcases h with rfl | rfl <;>
      simp [DMFormula.leaves, orNodes, formulaInputs] <;> decide

lemma outer_labels (i j : Fin 6)
    (h : ({i.val, j.val} : Finset ℕ) ∪ {3, 4, 5} = {0, 1, 3, 4, 5}) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  have hzero : 0 ∈ ({i.val, j.val} : Finset ℕ) ∪ {3, 4, 5} := by rw [h]; simp
  have hone : 1 ∈ ({i.val, j.val} : Finset ℕ) ∪ {3, 4, 5} := by rw [h]; simp
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzero hone
  have hpairs : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
  rcases hpairs with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Or.inl ⟨Fin.ext hi, Fin.ext hj⟩
  · exact Or.inr ⟨Fin.ext hi, Fin.ext hj⟩

lemma H_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {0, 1, 3, 4, 5}) (hl : φ.leaves = 5)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = H x) :
    ∃ χ : DMFormula 6, VShape χ ∧
      (TwoAndExtension χ φ 0 1 ∨ TwoAndExtension χ φ 1 0) := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  obtain ⟨χ, hoc, hshape⟩ := H_has_V_shape φ hp ht hf
  obtain ⟨hlχ, hoχ, hiχ⟩ := VShape_measures χ hshape
  obtain ⟨i, j, hext⟩ := two_and_extension χ φ hp hoc
    ((H_formula_one_or φ hp ht hf).trans hoχ.symm) (by omega)
  have hlabels := twoAndExtension_inputs χ φ i j hext
  rw [hi, hiχ] at hlabels
  refine ⟨χ, hshape, ?_⟩
  rcases outer_labels i j hlabels.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hext
  · exact Or.inr hext

def BinaryAt (gs : List Gate) (w : ℕ) (op : GateOp) (u v : ℕ) : Prop :=
  6 ≤ w ∧ u < w ∧ v < w ∧ ∃ g : Gate,
    gs[w - 6]? = some g ∧ g.op = op ∧
      (g.inputs = [u, v] ∨ g.inputs = [v, u])

lemma binaryAt_swap (gs : List Gate) (w : ℕ) (op : GateOp) (u v : ℕ)
    (h : BinaryAt gs w op u v) : BinaryAt gs w op v u := by
  obtain ⟨hw, hu, hv, g, hg, hop, hin⟩ := h
  exact ⟨hw, hv, hu, g, hg, hop, hin.symm⟩

lemma binaryAt_cone (gs : List Gate) (w : ℕ) (op : GateOp) (u v : ℕ)
    (h : BinaryAt gs w op u v) : u ∈ Cone 6 gs w ∧ v ∈ Cone 6 gs w := by
  obtain ⟨hw, hu, hv, g, hg, hop, hin⟩ := h
  have humem : u ∈ g.inputs := by rcases hin with hin | hin <;> simp [hin]
  have hvmem : v ∈ g.inputs := by rcases hin with hin | hin <;> simp [hin]
  exact ⟨cone_closed 6 gs w w (cone_self 6 gs w) hw g hg u humem hu,
    cone_closed 6 gs w w (cone_self 6 gs w) hw g hg v hvmem hv⟩

lemma follows_andJoin (gs : List Gate) (w : ℕ) (φ ψ χ : DMFormula 6)
    (hf : Follows gs w φ) (hj : AndJoin φ ψ χ) :
    ∃ u v : ℕ, BinaryAt gs w .and u v ∧ Follows gs u ψ ∧ Follows gs v χ := by
  rcases hj with rfl | rfl
  · obtain ⟨g, u, v, hw, hg, hin, hop, hu, hv, hψ, hχ⟩ := hf
    exact ⟨u, v, ⟨hw, hu, hv, g, hg, hop, Or.inl hin⟩, hψ, hχ⟩
  · obtain ⟨g, u, v, hw, hg, hin, hop, hu, hv, hχ, hψ⟩ := hf
    exact ⟨v, u, ⟨hw, hv, hu, g, hg, hop, Or.inr hin⟩, hψ, hχ⟩

lemma follows_twoAndExtension (gs : List Gate) (w : ℕ) (χ φ : DMFormula 6)
    (i j : Fin 6) (hf : Follows gs w φ) (he : TwoAndExtension χ φ i j) :
    ∃ v p : ℕ, Follows gs v χ ∧
      ((BinaryAt gs p .and i.val j.val ∧ BinaryAt gs w .and p v) ∨
       (BinaryAt gs p .and i.val v ∧ BinaryAt gs w .and j.val p)) := by
  rcases he with ⟨ψ, hp, hφ⟩ | ⟨ψ, hp, hφ⟩
  · obtain ⟨p, v, hw, hψ, hχ⟩ := follows_andJoin gs w φ ψ χ hf hφ
    obtain ⟨a, b, hp', ha, hb⟩ := follows_andJoin gs p ψ _ _ hψ hp
    have ha' : a = i.val := ha.1
    have hb' : b = j.val := hb.1
    exact ⟨v, p, hχ, Or.inl ⟨by simpa only [ha', hb'] using hp', hw⟩⟩
  · obtain ⟨b, p, hw, hb, hψ⟩ := follows_andJoin gs w φ _ ψ hf hφ
    obtain ⟨a, v, hp', ha, hχ⟩ := follows_andJoin gs p ψ _ χ hψ hp
    have ha' : a = i.val := ha.1
    have hb' : b = j.val := hb.1
    exact ⟨v, p, hχ, Or.inr ⟨by simpa only [ha'] using hp',
      by simpa only [hb'] using hw⟩⟩

lemma follows_VShape_binary (gs : List Gate) (v : ℕ) (χ : DMFormula 6)
    (hf : Follows gs v χ) (hs : VShape χ) :
    ∃ u : ℕ, BinaryAt gs u .and 3 5 ∧ BinaryAt gs v .or 4 u := by
  obtain ⟨u, huc, g, h, hu, hv, huv, hg, hh, hgop, hhop, hgin, hhin⟩ :=
    follows_VShape gs v χ hf hs
  exact ⟨u, ⟨hu, by omega, by omega, g, hg, hgop, hgin⟩,
    ⟨hv, by omega, huv, h, hh, hhop, hhin⟩⟩

def HOuterWiring (gs : List Gate) (o v p : ℕ) : Prop :=
  (BinaryAt gs p .and 0 1 ∧ BinaryAt gs o .and p v) ∨
  (BinaryAt gs p .and 0 v ∧ BinaryAt gs o .and 1 p) ∨
  (BinaryAt gs p .and 1 v ∧ BinaryAt gs o .and 0 p)

lemma H_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs o).card = 4) :
    ∃ u v p : ℕ, BinaryAt gs u .and 3 5 ∧ BinaryAt gs v .or 4 u ∧
      HOuterWiring gs o v p := by
  obtain ⟨φ, hp, hi, hl, hfollow, heval⟩ := H_minimum_formula gs hg o ho hf hfour
  obtain ⟨χ, hs, he⟩ := H_formula_shape φ hp hi hl heval
  rcases he with he | he
  · obtain ⟨v, p, hχ, hext⟩ := follows_twoAndExtension gs o χ φ 0 1 hfollow he
    obtain ⟨u, hu, hv⟩ := follows_VShape_binary gs v χ hχ hs
    refine ⟨u, v, p, hu, hv, ?_⟩
    rcases hext with hext | hext
    · exact Or.inl hext
    · exact Or.inr (Or.inl hext)
  · obtain ⟨v, p, hχ, hext⟩ := follows_twoAndExtension gs o χ φ 1 0 hfollow he
    obtain ⟨u, hu, hv⟩ := follows_VShape_binary gs v χ hχ hs
    refine ⟨u, v, p, hu, hv, ?_⟩
    rcases hext with ⟨hp', ho'⟩ | hext
    · exact Or.inl ⟨binaryAt_swap gs p .and 1 0 hp', ho'⟩
    · exact Or.inr (Or.inr hext)

lemma binaryAt_cone_iff (gs : List Gate) (w : ℕ) (op : GateOp) (u v : ℕ)
    (h : BinaryAt gs w op u v) (z : ℕ) :
    z ∈ Cone 6 gs w ↔ z = w ∨ z ∈ Cone 6 gs u ∨ z ∈ Cone 6 gs v := by
  obtain ⟨hw, hu, hv, g, hg, hop, hin⟩ := h
  rcases hin with hin | hin
  · rw [cone_binary_eq 6 gs w hw g hg u v hin hu hv] <;> rfl
  · rw [cone_binary_eq 6 gs w hw g hg v u hin hv hu]
    change (z = w ∨ z ∈ Cone 6 gs v ∨ z ∈ Cone 6 gs u) ↔ _
    tauto

lemma H_wiring_cone (gs : List Gate) (o u v p : ℕ)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) (z : ℕ) :
    z ∈ Cone 6 gs o ↔
      z = o ∨ z = p ∨ z = v ∨ z = u ∨
      z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  have h0 := cone_input_eq 6 gs 0 (by omega)
  have h1 := cone_input_eq 6 gs 1 (by omega)
  have h3 := cone_input_eq 6 gs 3 (by omega)
  have h4 := cone_input_eq 6 gs 4 (by omega)
  have h5 := cone_input_eq 6 gs 5 (by omega)
  have huc : z ∈ Cone 6 gs u ↔ z = u ∨ z = 3 ∨ z = 5 := by
    rw [binaryAt_cone_iff gs u .and 3 5 hu z, h3, h5] <;> rfl
  have hvc : z ∈ Cone 6 gs v ↔ z = v ∨ z = 4 ∨ z = u ∨ z = 3 ∨ z = 5 := by
    rw [binaryAt_cone_iff gs v .or 4 u hv z, h4, huc] <;> rfl
  rcases hw with ⟨hp, ho⟩ | ⟨hp, ho⟩ | ⟨hp, ho⟩
  · rw [binaryAt_cone_iff gs o .and p v ho z,
      binaryAt_cone_iff gs p .and 0 1 hp z, h0, h1, hvc]
    simp only [Set.mem_singleton_iff]
    simp only [or_assoc, or_left_comm, or_comm]
  · rw [binaryAt_cone_iff gs o .and 1 p ho z, h1,
      binaryAt_cone_iff gs p .and 0 v hp z, h0, hvc]
    simp only [Set.mem_singleton_iff]
    simp only [or_assoc, or_left_comm, or_comm]
  · rw [binaryAt_cone_iff gs o .and 0 p ho z, h0,
      binaryAt_cone_iff gs p .and 1 v hp z, h1, hvc]
    simp only [Set.mem_singleton_iff]
    simp only [or_assoc, or_left_comm, or_comm]

lemma H_wiring_gate_set (gs : List Gate) (o u v p : ℕ)
    (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) : coneGates 6 gs o = {u, v, p, o} := by
  have hun : 6 ≤ u := hu.1
  have hvn : 6 ≤ v := hv.1
  have hpn : 6 ≤ p := by
    rcases hw with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp.1
  have hon : 6 ≤ o := by
    rcases hw with ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;> exact ho.1
  ext z
  rw [mem_coneGates 6 gs o z ho, H_wiring_cone gs o u v p hu hv hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma binaryAt_run (gs : List Gate) (w : ℕ) (op : GateOp) (u v : ℕ)
    (h : BinaryAt gs w op u v) (hw : w < 6 + gs.length)
    (hm : op = .and ∨ op = .or) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD w false =
      op.eval [(run gs x).getD u false, (run gs x).getD v false] := by
  obtain ⟨hwn, hu, hv, g, hg, hop, hin⟩ := h
  rcases hin with hin | hin
  · simpa only [hop] using run_binary_gate 6 gs w hwn hw g hg u v hin hu hv x hx
  · have he := run_binary_gate 6 gs w hwn hw g hg v u hin hv hu x hx
    rcases hm with rfl | rfl
    · simpa [hop, GateOp.eval, Bool.and_comm] using he
    · simpa [hop, GateOp.eval, Bool.or_comm] using he

lemma H_wiring_core_values (gs : List Gate) (o u v p : ℕ)
    (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD u false = (x.getD 3 false && x.getD 5 false) ∧
    (run gs x).getD v false =
      (x.getD 4 false || (x.getD 3 false && x.getD 5 false)) := by
  have huc : u ∈ Cone 6 gs o :=
    (H_wiring_cone gs o u v p hu hv hw u).mpr (by tauto)
  have hvc : v ∈ Cone 6 gs o :=
    (H_wiring_cone gs o u v p hu hv hw v).mpr (by tauto)
  have hub := cone_bounded 6 gs o ho u huc
  have hvb := cone_bounded 6 gs o ho v hvc
  have heU := binaryAt_run gs u .and 3 5 hu hub (Or.inl rfl) x hx
  have hU : (run gs x).getD u false = (x.getD 3 false && x.getD 5 false) := by
    rw [run_input gs x 3 (by omega), run_input gs x 5 (by omega)] at heU
    simpa [GateOp.eval] using heU
  refine ⟨hU, ?_⟩
  have heV := binaryAt_run gs v .or 4 u hv hvb (Or.inr rfl) x hx
  rw [run_input gs x 4 (by omega), hU] at heV
  simpa [GateOp.eval] using heV

lemma H_wiring_outer_values (gs : List Gate) (o u v p : ℕ)
    (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) :
    (BinaryAt gs p .and 0 1 ∧ ∀ x : List Bool, x.length = 6 →
      (run gs x).getD p false = (x.getD 0 false && x.getD 1 false)) ∨
    (BinaryAt gs p .and 0 v ∧ ∀ x : List Bool, x.length = 6 →
      (run gs x).getD p false =
        (x.getD 0 false && (x.getD 4 false || (x.getD 3 false && x.getD 5 false)))) ∨
    (BinaryAt gs p .and 1 v ∧ ∀ x : List Bool, x.length = 6 →
      (run gs x).getD p false =
        (x.getD 1 false && (x.getD 4 false || (x.getD 3 false && x.getD 5 false)))) := by
  have hpc : p ∈ Cone 6 gs o :=
    (H_wiring_cone gs o u v p hu hv hw p).mpr (by tauto)
  have hpb := cone_bounded 6 gs o ho p hpc
  have hcore := H_wiring_core_values gs o u v p ho hu hv hw
  rcases hw with ⟨hp, hroot⟩ | ⟨hp, hroot⟩ | ⟨hp, hroot⟩
  · refine Or.inl ⟨hp, ?_⟩
    intro x hx
    have he := binaryAt_run gs p .and 0 1 hp hpb (Or.inl rfl) x hx
    rw [run_input gs x 0 (by omega), run_input gs x 1 (by omega)] at he
    simpa [GateOp.eval] using he
  · refine Or.inr (Or.inl ⟨hp, ?_⟩)
    intro x hx
    have he := binaryAt_run gs p .and 0 v hp hpb (Or.inl rfl) x hx
    rw [run_input gs x 0 (by omega), (hcore x hx).2] at he
    simpa [GateOp.eval] using he
  · refine Or.inr (Or.inr ⟨hp, ?_⟩)
    intro x hx
    have he := binaryAt_run gs p .and 1 v hp hpb (Or.inl rfl) x hx
    rw [run_input gs x 1 (by omega), (hcore x hx).2] at he
    simpa [GateOp.eval] using he

def StopClosed (n : ℕ) (gs : List Gate) (A : Finset ℕ) (S : Set ℕ) : Prop :=
  ∀ w ∈ S, n ≤ w → w ∉ A →
    ∀ g ∈ gs[w - n]?, ∀ i ∈ g.inputs, i < w → i ∈ S

def StopCone (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ) : Set ℕ :=
  {w | ∀ S : Set ℕ, o ∈ S → StopClosed n gs A S → w ∈ S}

lemma stop_self (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ) :
    o ∈ StopCone n gs A o := by
  intro S ho hS
  exact ho

lemma stop_subset (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ) (S : Set ℕ)
    (ho : o ∈ S) (hS : StopClosed n gs A S) : StopCone n gs A o ⊆ S := by
  intro w hw
  exact hw S ho hS

lemma stop_closed (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ) :
    StopClosed n gs A (StopCone n gs A o) := by
  intro w hw hn hA g hg i hi hiw S ho hS
  exact hS w (hw S ho hS) hn hA g hg i hi hiw

lemma stop_bounded (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ)
    (ho : o < n + gs.length) : ∀ w ∈ StopCone n gs A o, w < n + gs.length := by
  apply stop_subset n gs A o {w | w < n + gs.length} ho
  intro w hw hn hA g hg i hi hiw
  exact hiw.trans hw

lemma stop_predecessor (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o i : ℕ)
    (hi : i ∈ StopCone n gs A o) (hio : i ≠ o) :
    ∃ w ∈ StopCone n gs A o, n ≤ w ∧ w ∉ A ∧
      ∃ g ∈ gs[w - n]?, i ∈ g.inputs ∧ i < w := by
  by_contra hnone
  have hcl : StopClosed n gs A {w | w ∈ StopCone n gs A o ∧ w ≠ i} := by
    intro w hw hn hA g hg j hj hjw
    refine ⟨stop_closed n gs A o w hw.1 hn hA g hg j hj hjw, ?_⟩
    intro hji
    subst j
    exact hnone ⟨w, hw.1, hn, hA, g, hg, hj, hjw⟩
  have hroot : o ∈ {w | w ∈ StopCone n gs A o ∧ w ≠ i} :=
    ⟨stop_self n gs A o, Ne.symm hio⟩
  exact (stop_subset n gs A o _ hroot hcl hi).2 rfl

noncomputable def stopFinset (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (o : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + gs.length)).filter (fun w => w ∈ StopCone n gs A o)

noncomputable def stopBoundary (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (o : ℕ) : Finset ℕ :=
  (stopFinset n gs A o).filter (fun w => w < n ∨ w ∈ A)

noncomputable def stopGates (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (o : ℕ) : Finset ℕ :=
  (stopFinset n gs A o).filter (fun w => n ≤ w ∧ w ∉ A)

lemma mem_stopFinset (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o w : ℕ)
    (ho : o < n + gs.length) :
    w ∈ stopFinset n gs A o ↔ w ∈ StopCone n gs A o := by
  classical
  simp only [stopFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨stop_bounded n gs A o ho w h, h⟩⟩

lemma mem_stopBoundary (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o w : ℕ)
    (ho : o < n + gs.length) :
    w ∈ stopBoundary n gs A o ↔ w ∈ StopCone n gs A o ∧ (w < n ∨ w ∈ A) := by
  simp only [stopBoundary, Finset.mem_filter, mem_stopFinset n gs A o w ho]

lemma mem_stopGates (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o w : ℕ)
    (ho : o < n + gs.length) :
    w ∈ stopGates n gs A o ↔ w ∈ StopCone n gs A o ∧ n ≤ w ∧ w ∉ A := by
  simp only [stopGates, Finset.mem_filter, mem_stopFinset n gs A o w ho]

lemma stop_partition_card (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ) :
    (stopBoundary n gs A o).card + (stopGates n gs A o).card =
      (stopFinset n gs A o).card := by
  classical
  simpa only [stopBoundary, stopGates, not_or, Nat.not_lt] using
    (Finset.card_filter_add_card_filter_not (s := stopFinset n gs A o)
      (fun w => w < n ∨ w ∈ A))

lemma stop_erase_covered (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ)
    (ho : o < n + gs.length) :
    (stopFinset n gs A o).erase o ⊆ (stopGates n gs A o).biUnion (portSet n gs) := by
  intro i hi
  obtain ⟨hio, hic⟩ := Finset.mem_erase.mp hi
  have hic' := (mem_stopFinset n gs A o i ho).mp hic
  obtain ⟨w, hw, hn, hA, g, hg, hi, hiw⟩ := stop_predecessor n gs A o i hic' hio
  apply Finset.mem_biUnion.mpr
  refine ⟨w, (mem_stopGates n gs A o w ho).mpr ⟨hw, hn, hA⟩, ?_⟩
  have hlookup : gs[w - n]? = some g := hg
  simpa only [portSet, List.getD_eq_getElem?_getD, hlookup, Option.getD_some,
    List.mem_toFinset] using hi

lemma stop_card_bound (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (A : Finset ℕ) (o : ℕ) (ho : o < n + gs.length) :
    (stopBoundary n gs A o).card ≤ (stopGates n gs A o).card + 1 := by
  classical
  have hcover := Finset.card_le_card (stop_erase_covered n gs A o ho)
  have hports : ((stopGates n gs A o).biUnion (portSet n gs)).card ≤
      2 * (stopGates n gs A o).card := by
    calc
      _ ≤ ∑ w ∈ stopGates n gs A o, (portSet n gs w).card := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ stopGates n gs A o, 2 := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hwc, hwn, hwA⟩ := (mem_stopGates n gs A o w ho).mp hw
        exact portSet_card_le n gs hg w hwn (stop_bounded n gs A o ho w hwc)
      _ = _ := by simp [Nat.mul_comm]
  have hroot : o ∈ stopFinset n gs A o :=
    (mem_stopFinset n gs A o o ho).mpr (stop_self n gs A o)
  have herase := Finset.card_erase_add_one hroot
  have hpartition := stop_partition_card n gs A o
  omega

lemma stopGates_outside_bound (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ico n (n + gs.length))
    (o : ℕ) (ho : o < n + gs.length) :
    (stopGates n gs A o).card + A.card ≤ gs.length := by
  have hsub : stopGates n gs A o ⊆ Finset.Ico n (n + gs.length) \ A := by
    intro w hw
    obtain ⟨hwc, hwn, hwA⟩ := (mem_stopGates n gs A o w ho).mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr
      ⟨hwn, stop_bounded n gs A o ho w hwc⟩, hwA⟩
  have hcard := Finset.card_le_card hsub
  have hpartition := Finset.card_sdiff_add_card_eq_card hA
  have htotal : (Finset.Ico n (n + gs.length)).card = gs.length := by simp
  omega

lemma stop_boundary_total_bound (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ico n (n + gs.length))
    (o : ℕ) (ho : o < n + gs.length) :
    (stopBoundary n gs A o).card + A.card ≤ gs.length + 1 := by
  have hstop := stop_card_bound n gs hg A o ho
  have hout := stopGates_outside_bound n gs A hA o ho
  omega

lemma run_agree_stop (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o : ℕ)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hb : ∀ w ∈ StopCone n gs A o, (w < n ∨ w ∈ A) →
      (run gs x).getD w false = (run gs y).getD w false) :
    ∀ w ∈ StopCone n gs A o,
      (run gs x).getD w false = (run gs y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hboundary : w < n ∨ w ∈ A
      · exact hb w hw hboundary
      · have hwn : n ≤ w := by omega
        have hwA : w ∉ A := fun h => hboundary (Or.inr h)
        by_cases hvalid : w < n + gs.length
        · let j := w - n
          have hj : j < gs.length := by dsimp [j]; omega
          have hnj : n + j = w := by dsimp [j]; omega
          have hgate : gs[j] ∈ gs[w - n]? := by
            change gs[j] ∈ gs[j]?
            simp [List.getElem?_eq_getElem hj]
          have heqx := run_gate gs x j hj
          have heqy := run_gate gs y j hj
          rw [hx, hnj] at heqx
          rw [hy, hnj] at heqy
          rw [heqx, heqy]
          congr 1
          apply List.map_congr_left
          intro i hi
          by_cases hiw : i < w
          · rw [if_pos hiw, if_pos hiw]
            exact ih i hiw (stop_closed n gs A o w hw hwn hwA gs[j] hgate i hi hiw)
          · rw [if_neg hiw, if_neg hiw]
        · rw [run_invalid _ _ _ (by omega), run_invalid _ _ _ (by omega)]

lemma stop_boundary_distinguishes (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (o : ℕ) (ho : o < n + gs.length) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (hout : (run gs x).getD o false ≠ (run gs y).getD o false) :
    ∃ w ∈ stopBoundary n gs A o,
      (run gs x).getD w false ≠ (run gs y).getD w false := by
  by_contra hnone
  apply hout
  apply run_agree_stop n gs A o x y hx hy _ o (stop_self n gs A o)
  intro w hw hwb
  by_contra hne
  exact hnone ⟨w, (mem_stopBoundary n gs A o w ho).mpr ⟨hw, hwb⟩, hne⟩

lemma stop_hit_of_set (n : ℕ) (gs : List Gate) (A : Finset ℕ) (o k : ℕ)
    (ho : o < n + gs.length) (f : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (x : List Bool) (hx : x.length = n) (hzero : f x = false)
    (hone : f (x.set k true) = true) (D : Finset ℕ)
    (hgate : ∀ w ∈ A, w ∉ D →
      (run gs x).getD w false = (run gs (x.set k true)).getD w false) :
    ∃ w ∈ stopBoundary n gs A o, w ∈ insert k D := by
  have hy : (x.set k true).length = n := by simp [hx]
  have hout : (run gs x).getD o false ≠ (run gs (x.set k true)).getD o false := by
    rw [hf x hx, hf _ hy, hzero, hone]
    simp
  obtain ⟨w, hw, hne⟩ := stop_boundary_distinguishes n gs A o ho x _ hx hy hout
  refine ⟨w, hw, ?_⟩
  by_contra hnot
  have hwk : w ≠ k := by intro heq; apply hnot; simp [heq]
  have hwD : w ∉ D := fun h => hnot (Finset.mem_insert_of_mem h)
  obtain ⟨hwc, hboundary⟩ := (mem_stopBoundary n gs A o w ho).mp hw
  apply hne
  rcases hboundary with hinput | hwA
  · rw [run_input gs x w (by omega), run_input gs (x.set k true) w (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwk)]
  · exact hgate w hwA hwD

def UValue (x : List Bool) : Bool := x.getD 3 false && x.getD 5 false

def VValue (x : List Bool) : Bool := x.getD 4 false || UValue x

def ABValue (x : List Bool) : Bool := x.getD 0 false && x.getD 1 false

def AVValue (x : List Bool) : Bool := x.getD 0 false && VValue x

def BVValue (x : List Bool) : Bool := x.getD 1 false && VValue x

lemma H_boundary_roles (gs : List Gate) (o q u v p : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) :
    let B := stopBoundary 6 gs (coneGates 6 gs o) q
    ({0, 2, 3, 5} : Finset ℕ) ⊆ B ∧
      (((∃ b ∈ B, b ∈ ({1, p} : Finset ℕ)) ∧
        (∃ e ∈ B, e ∈ ({4, v, o} : Finset ℕ))) ∨
       (1 ∈ B ∧ ∃ e ∈ B, e ∈ ({4, v, p, o} : Finset ℕ))) := by
  dsimp only
  let A := coneGates 6 gs o
  let B := stopBoundary 6 gs A q
  have hA : A = {u, v, p, o} := H_wiring_gate_set gs o u v p ho hu hv hw
  have hUV := H_wiring_core_values gs o u v p ho hu hv hw
  have hP := H_wiring_outer_values gs o u v p ho hu hv hw
  have hPform : ∃ P : List Bool → Bool,
      (P = ABValue ∨ P = AVValue ∨ P = BVValue) ∧
      ∀ x : List Bool, x.length = 6 → (run gs x).getD p false = P x := by
    rcases hP with ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩
    · exact ⟨ABValue, Or.inl rfl, he⟩
    · exact ⟨AVValue, Or.inr (Or.inl rfl), he⟩
    · exact ⟨BVValue, Or.inr (Or.inr rfl), he⟩
  obtain ⟨P, hPf, hPv⟩ := hPform
  have hit (k : ℕ) (x : List Bool) (D : Finset ℕ)
      (hx : x.length = 6) (hF0 : F x = false) (hF1 : F (x.set k true) = true)
      (hU : u ∈ D ∨ UValue x = UValue (x.set k true))
      (hV : v ∈ D ∨ VValue x = VValue (x.set k true))
      (hP : p ∈ D ∨ P x = P (x.set k true))
      (hO : o ∈ D ∨ H x = H (x.set k true)) :
      ∃ w ∈ B, w ∈ insert k D := by
    apply stop_hit_of_set 6 gs A q k hq F hF x hx hF0 hF1 D
    intro w hwA hwD
    have hy : (x.set k true).length = 6 := by simp [hx]
    rw [hA] at hwA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl | rfl | rfl
    · have he : UValue x = UValue (x.set k true) := hU.resolve_left hwD
      exact (hUV x hx).1.trans (he.trans (hUV _ hy).1.symm)
    · have he : VValue x = VValue (x.set k true) := hV.resolve_left hwD
      exact (hUV x hx).2.trans (he.trans (hUV _ hy).2.symm)
    · have he : P x = P (x.set k true) := hP.resolve_left hwD
      exact (hPv x hx).trans (he.trans (hPv _ hy).symm)
    · have he : H x = H (x.set k true) := hO.resolve_left hwD
      exact (hH x hx).trans (he.trans (hH _ hy).symm)
  have h0P : P [false, false, true, true, false, false] =
      P [true, false, true, true, false, false] := by
    rcases hPf with rfl | rfl | rfl <;> rfl
  have h2P : P [true, false, false, true, false, false] =
      P [true, false, true, true, false, false] := by
    rcases hPf with rfl | rfl | rfl <;> rfl
  have h3P : P [true, false, true, false, false, false] =
      P [true, false, true, true, false, false] := by
    rcases hPf with rfl | rfl | rfl <;> rfl
  have h5P : P [true, true, true, false, false, false] =
      P [true, true, true, false, false, true] := by
    rcases hPf with rfl | rfl | rfl <;> rfl
  obtain ⟨z0, hz0, hz0'⟩ := hit 0 [false, false, true, true, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr h0P) (Or.inr rfl)
  obtain ⟨z2, hz2, hz2'⟩ := hit 2 [true, false, false, true, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr h2P) (Or.inr rfl)
  obtain ⟨z3, hz3, hz3'⟩ := hit 3 [true, false, true, false, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr h3P) (Or.inr rfl)
  obtain ⟨z5, hz5, hz5'⟩ := hit 5 [true, true, true, false, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr h5P) (Or.inr rfl)
  have h0 : 0 ∈ B := by simpa using (Finset.mem_singleton.mp hz0') ▸ hz0
  have h2 : 2 ∈ B := by simpa using (Finset.mem_singleton.mp hz2') ▸ hz2
  have h3 : 3 ∈ B := by simpa using (Finset.mem_singleton.mp hz3') ▸ hz3
  have h5 : 5 ∈ B := by simpa using (Finset.mem_singleton.mp hz5') ▸ hz5
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h3
    · exact h5
  · rcases hPf with hPf | hPf
    · subst P
      have hb := hit 1 [true, false, true, false, false, true] {p}
        rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inl (by simp)) (Or.inr rfl)
      have he := hit 4 [true, true, false, false, false, false] {v, o}
        rfl rfl rfl (Or.inr rfl) (Or.inl (by simp)) (Or.inr rfl) (Or.inl (by simp))
      exact Or.inl ⟨hb, he⟩
    · have hbP : P [true, false, true, false, false, true] =
          P [true, true, true, false, false, true] := by
        rcases hPf with rfl | rfl <;> rfl
      obtain ⟨zb, hzb, hzb'⟩ := hit 1 [true, false, true, false, false, true] ∅
        rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr hbP) (Or.inr rfl)
      have hb : 1 ∈ B := by simpa using (Finset.mem_singleton.mp hzb') ▸ hzb
      have he := hit 4 [true, true, false, false, false, false] {v, p, o}
        rfl rfl rfl (Or.inr rfl) (Or.inl (by simp)) (Or.inl (by simp))
        (Or.inl (by simp))
      exact Or.inr ⟨hb, he⟩

lemma binaryAt_same_op (gs : List Gate) (w : ℕ) (op op' : GateOp)
    (u v u' v' : ℕ) (h : BinaryAt gs w op u v)
    (h' : BinaryAt gs w op' u' v') : op = op' := by
  obtain ⟨hw, hu, hv, g, hg, hop, hin⟩ := h
  obtain ⟨hw', hu', hv', g', hg', hop', hin'⟩ := h'
  have he : g = g' := Option.some.inj (hg.symm.trans hg')
  exact hop.symm.trans ((congrArg Gate.op he).trans hop')

lemma H_outer_separation (gs : List Gate) (o v p u : ℕ)
    (hv : BinaryAt gs v .or 4 u) (hw : HOuterWiring gs o v p) :
    6 ≤ o ∧ 6 ≤ v ∧ 6 ≤ p ∧ p ≠ v ∧ p ≠ o := by
  have hvn := hv.1
  have helper (i j : ℕ) (hp : BinaryAt gs p .and i j)
      (hon : 6 ≤ o) (hpo : p < o) :
      6 ≤ o ∧ 6 ≤ v ∧ 6 ≤ p ∧ p ≠ v ∧ p ≠ o := by
    refine ⟨hon, hvn, hp.1, ?_, by omega⟩
    intro heq
    subst p
    have hop := binaryAt_same_op gs v .and .or i j 4 u hp hv
    cases hop
  rcases hw with ⟨hp, ho⟩ | ⟨hp, ho⟩ | ⟨hp, ho⟩
  · exact helper 0 1 hp ho.1 ho.2.1
  · exact helper 0 v hp ho.1 ho.2.2.1
  · exact helper 1 v hp ho.1 ho.2.2.1

lemma six_boundary_card (B : Finset ℕ) (b e : ℕ)
    (hf : ({0, 2, 3, 5} : Finset ℕ) ⊆ B) (hb : b ∈ B) (he : e ∈ B)
    (hb0 : b ≠ 0) (hb2 : b ≠ 2) (hb3 : b ≠ 3) (hb5 : b ≠ 5)
    (he0 : e ≠ 0) (he2 : e ≠ 2) (he3 : e ≠ 3) (he5 : e ≠ 5)
    (hbe : b ≠ e) : 6 ≤ B.card := by
  have hsub : ({b, e, 0, 2, 3, 5} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | hz
    · exact hb
    · exact he
    · exact hf (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz)
  have hcard : ({b, e, 0, 2, 3, 5} : Finset ℕ).card = 6 := by
    simp [hb0, hb2, hb3, hb5, he0, he2, he3, he5, hbe]
  exact hcard ▸ Finset.card_le_card hsub

lemma H_four_boundary_lower (gs : List Gate) (o q u v p : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : HOuterWiring gs o v p) :
    6 ≤ (stopBoundary 6 gs (coneGates 6 gs o) q).card := by
  obtain ⟨hfixed, hroles⟩ := H_boundary_roles gs o q u v p ho hq hH hF hu hv hw
  obtain ⟨hon, hvn, hpn, hpv, hpo⟩ := H_outer_separation gs o v p u hv hw
  rcases hroles with ⟨⟨b, hb, hbrole⟩, ⟨e, he, herole⟩⟩ | ⟨hb, e, he, herole⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hbrole herole
    apply six_boundary_card _ b e hfixed hb he <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at herole
    apply six_boundary_card _ 1 e hfixed hb he <;> omega

lemma H_four_extension_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hfour : (coneGates 6 gs o).card = 4) : 9 ≤ gs.length := by
  obtain ⟨u, v, p, hu, hv, hw⟩ := H_minimum_wiring gs hg o ho hH hfour
  have hlower := H_four_boundary_lower gs o q u v p ho hq hH hF hu hv hw
  have hA : coneGates 6 gs o ⊆ Finset.Ico 6 (6 + gs.length) := by
    intro w hw
    obtain ⟨hwc, hwn⟩ := (mem_coneGates 6 gs o w ho).mp hw
    exact Finset.mem_Ico.mpr ⟨hwn, cone_bounded 6 gs o ho w hwc⟩
  have hupper := stop_boundary_total_bound 6 gs hg (coneGates 6 gs o) hA q hq
  omega

lemma H_small_candidate_cone_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) : 5 ≤ (coneGates 6 gs o).card := by
  have hlower := H_cone_lower gs hg o ho hH
  by_contra hnot
  have hfour : (coneGates 6 gs o).card = 4 := by omega
  have hlarge := H_four_extension_lower gs hg o q ho hq hH hF hfour
  omega

def BackList : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => (∀ i ∈ g.inputs, i < n) ∧ BackList (n + 1) gs

lemma backList_append (n : ℕ) (gs hs : List Gate) :
    BackList n (gs ++ hs) ↔ BackList n gs ∧ BackList (n + gs.length) hs := by
  induction gs generalizing n with
  | nil => simp [BackList]
  | cons g gs ih =>
      simp only [List.cons_append, BackList, ih, List.length_cons]
      constructor
      · rintro ⟨hg, hgs, hhs⟩
        exact ⟨⟨hg, hgs⟩, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hhs⟩
      · rintro ⟨⟨hg, hgs⟩, hhs⟩
        exact ⟨hg, hgs, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hhs⟩

lemma backList_iff_lookup (n : ℕ) (gs : List Gate) :
    BackList n gs ↔ ∀ j, ∀ g ∈ gs[j]?, ∀ i ∈ g.inputs, i < n + j := by
  induction gs generalizing n with
  | nil => simp [BackList]
  | cons g gs ih =>
      constructor
      · rintro ⟨hg, hgs⟩ j h hh i hi
        cases j with
        | zero =>
            have heq : g = h := by simpa using hh
            subst h
            simpa using hg i hi
        | succ j =>
            have hh' : h ∈ gs[j]? := by simpa using hh
            have hb := (ih (n + 1)).mp hgs j h hh' i hi
            omega
      · intro h
        refine ⟨?_, (ih (n + 1)).mpr ?_⟩
        · intro i hi
          simpa using h 0 g (by simp) i hi
        · intro j h' hh i hi
          have hb := h (j + 1) h' (by simpa using hh) i hi
          omega

lemma monoList_append (gs hs : List Gate) :
    MonoList (gs ++ hs) ↔ MonoList gs ∧ MonoList hs := by
  simp only [MonoList, List.mem_append, or_imp, forall_and]

def refValue (x : List Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr i => x.getD i false

def RefValid (n : ℕ) : Bool ⊕ ℕ → Prop
  | .inl _ => True
  | .inr i => i < n

lemma refValid_mono (m n : ℕ) (hmn : m ≤ n) (r : Bool ⊕ ℕ)
    (hr : RefValid m r) : RefValid n r := by
  cases r with
  | inl b => trivial
  | inr i => exact Nat.lt_of_lt_of_le hr hmn

lemma refValue_run (gs : List Gate) (x : List Bool) (r : Bool ⊕ ℕ)
    (hr : RefValid x.length r) : refValue (run gs x) r = refValue x r := by
  cases r with
  | inl b => rfl
  | inr i => exact run_input gs x i hr

def binaryOp (a : Bool) : GateOp := if a then .and else .or

def binaryValue (a b c : Bool) : Bool := if a then b && c else b || c

def reducePair (a : Bool) (n : ℕ) : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) →
    List Gate × (Bool ⊕ ℕ)
  | .inl b, s => if b = a then ([], s) else ([], .inl b)
  | .inr i, .inl b => if b = a then ([], .inr i) else ([], .inl b)
  | .inr i, .inr j =>
      if i = j then ([], .inr i) else ([⟨binaryOp a, [i, j]⟩], .inr n)

lemma reducePair_spec (a : Bool) (n : ℕ) (r s : Bool ⊕ ℕ)
    (hr : RefValid n r) (hs : RefValid n s) :
    MonoList (reducePair a n r s).1 ∧ BackList n (reducePair a n r s).1 ∧
    (reducePair a n r s).1.length ≤ 1 ∧
    RefValid (n + (reducePair a n r s).1.length) (reducePair a n r s).2 ∧
    ∀ x : List Bool, x.length = n →
      refValue (run (reducePair a n r s).1 x) (reducePair a n r s).2 =
        binaryValue a (refValue x r) (refValue x s) := by
  cases r with
  | inl b =>
      cases a <;> cases b <;>
        simp [reducePair, MonoList, BackList, RefValid, hs, refValue, run_nil, binaryValue] <;> exact hs
  | inr i =>
      cases s with
      | inl b =>
          cases a <;> cases b <;>
            simp [reducePair, MonoList, BackList, RefValid, hr, refValue, run_nil, binaryValue] <;> exact hr
      | inr j =>
          by_cases hij : i = j
          · subst j
            cases a <;>
              simp [reducePair, MonoList, BackList, RefValid, hr, refValue, run_nil, binaryValue] <;> exact hr
          · have hi : i < n := hr
            have hj : j < n := hs
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · cases a <;> simp [reducePair, hij, binaryOp, MonoList, MonoGate]
            · simp [reducePair, hij, BackList, hi, hj]
            · simp [reducePair, hij]
            · simp [reducePair, hij, RefValid]
            · intro x hx
              have hlast (b : Bool) : (x ++ [b]).getD n false = b := by
                rw [List.getD_append_right _ _ _ _ (by omega), hx]
                simp
              cases a <;>
                simp [reducePair, hij, refValue, run_cons, run_nil, binaryOp,
                  -List.getD_eq_getElem?_getD, GateOp.eval, binaryValue, hlast]

lemma reducePair_constant (a : Bool) (n : ℕ) (r s : Bool ⊕ ℕ)
    (h : (∃ b, r = Sum.inl b) ∨ ∃ b, s = Sum.inl b) :
    (reducePair a n r s).1 = [] := by
  rcases h with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [reducePair]
    split_ifs <;> rfl
  · cases r with
    | inl c => simp only [reducePair]; split_ifs <;> rfl
    | inr i => simp only [reducePair]; split_ifs <;> rfl

def reduceRefs (a : Bool) (n : ℕ) : List (Bool ⊕ ℕ) → List Gate × (Bool ⊕ ℕ)
  | [] => ([], .inl a)
  | [r] => ([], r)
  | [r, s] => reducePair a n r s
  | _ => ([], .inl false)

lemma reduceRefs_spec (a : Bool) (n : ℕ) (rs : List (Bool ⊕ ℕ))
    (hlen : rs.length ≤ 2) (hr : ∀ r ∈ rs, RefValid n r) :
    MonoList (reduceRefs a n rs).1 ∧ BackList n (reduceRefs a n rs).1 ∧
    (reduceRefs a n rs).1.length ≤ 1 ∧
    RefValid (n + (reduceRefs a n rs).1.length) (reduceRefs a n rs).2 ∧
    ∀ x : List Bool, x.length = n →
      refValue (run (reduceRefs a n rs).1 x) (reduceRefs a n rs).2 =
        (binaryOp a).eval (rs.map (refValue x)) := by
  cases rs with
  | nil => cases a <;> simp [reduceRefs, MonoList, BackList, RefValid, refValue, binaryOp, GateOp.eval]
  | cons r rs =>
      cases rs with
      | nil =>
          have hr' := hr r (by simp)
          cases a <;> simp [reduceRefs, MonoList, BackList, hr', refValue, run_nil,
            binaryOp, GateOp.eval]
      | cons s rs =>
          cases rs with
          | nil =>
              have h := reducePair_spec a n r s (hr r (by simp)) (hr s (by simp))
              refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
              intro x hx
              have he := h.2.2.2.2 x hx
              cases a <;> simpa [reduceRefs, binaryValue, binaryOp, GateOp.eval] using he
          | cons t ts => simp only [List.length_cons] at hlen; omega

lemma reduceRefs_short (a : Bool) (n : ℕ) (rs : List (Bool ⊕ ℕ))
    (hlen : rs.length ≤ 1) : (reduceRefs a n rs).1 = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      cases rs with
      | nil => rfl
      | cons s ss => simp only [List.length_cons] at hlen; omega

lemma reduceRefs_constant (a : Bool) (n : ℕ) (rs : List (Bool ⊕ ℕ))
    (hlen : rs.length ≤ 2) (hconst : ∃ b, Sum.inl b ∈ rs) :
    (reduceRefs a n rs).1 = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      cases rs with
      | nil => rfl
      | cons s rs =>
          cases rs with
          | nil =>
              apply reducePair_constant
              obtain ⟨b, hb⟩ := hconst
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with hb | hb
              · exact Or.inl ⟨b, hb.symm⟩
              · exact Or.inr ⟨b, hb.symm⟩
          | cons t ts => simp only [List.length_cons] at hlen; omega

def andFlag : GateOp → Bool
  | .and => true
  | _ => false

def emitGate (n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate) : List Gate × (Bool ⊕ ℕ) :=
  reduceRefs (andFlag g.op) n (g.inputs.map ρ)

lemma emitGate_spec (n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hg : MonoGate g) (hr : ∀ i ∈ g.inputs, RefValid n (ρ i)) :
    MonoList (emitGate n ρ g).1 ∧ BackList n (emitGate n ρ g).1 ∧
    (emitGate n ρ g).1.length ≤ 1 ∧
    RefValid (n + (emitGate n ρ g).1.length) (emitGate n ρ g).2 ∧
    ∀ x : List Bool, x.length = n →
      refValue (run (emitGate n ρ g).1 x) (emitGate n ρ g).2 =
        g.op.eval (g.inputs.map fun i => refValue x (ρ i)) := by
  have hs := reduceRefs_spec (andFlag g.op) n (g.inputs.map ρ)
    (by simpa using hg.2) (by
      intro r hr'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
      exact hr i hi)
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
  intro x hx
  have he := hs.2.2.2.2 x hx
  rcases hg.1 with hop | hop <;>
    simpa [emitGate, hop, andFlag, binaryOp, List.map_map, Function.comp_def] using he

lemma emitGate_short (n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (h : g.inputs.length ≤ 1) : (emitGate n ρ g).1 = [] := by
  apply reduceRefs_short
  simpa using h

lemma emitGate_constant (n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hg : MonoGate g) (k : ℕ) (b : Bool) (hk : k ∈ g.inputs)
    (hρ : ρ k = Sum.inl b) : (emitGate n ρ g).1 = [] := by
  apply reduceRefs_constant
  · simpa using hg.2
  · exact ⟨b, List.mem_map.mpr ⟨k, hk, hρ⟩⟩

def compact : ℕ → ℕ → List Gate → (ℕ → Bool ⊕ ℕ) →
    List Gate × (ℕ → Bool ⊕ ℕ)
  | _, _, [], ρ => ([], ρ)
  | m, n, g :: gs, ρ =>
      let e := emitGate n ρ g
      let t := compact (m + 1) (n + e.1.length) gs (Function.update ρ m e.2)
      (e.1 ++ t.1, t.2)

lemma compact_old (m n : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (i : ℕ) (hi : i < m) : (compact m n gs ρ).2 i = ρ i := by
  induction gs generalizing m n ρ with
  | nil => rfl
  | cons g gs ih =>
      change (compact (m + 1) (n + (emitGate n ρ g).1.length) gs
        (Function.update ρ m (emitGate n ρ g).2)).2 i = ρ i
      rw [ih _ _ _ (by omega)]
      exact Function.update_of_ne (by omega) _ _

lemma compact_shape (m n : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ i < m, RefValid n (ρ i)) :
    MonoList (compact m n gs ρ).1 ∧ BackList n (compact m n gs ρ).1 ∧
    (compact m n gs ρ).1.length ≤ gs.length ∧
    ∀ i < m + gs.length,
      RefValid (n + (compact m n gs ρ).1.length) ((compact m n gs ρ).2 i) := by
  induction gs generalizing m n ρ with
  | nil => exact ⟨by simp [compact, MonoList], trivial, by simp [compact], by simpa [compact] using hρ⟩
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      let e := emitGate n ρ g
      have he := emitGate_spec n ρ g hhead (fun i hi => hρ i (hbg i hi))
      have hρ' : ∀ i < m + 1,
          RefValid (n + e.1.length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono n _ (Nat.le_add_right _ _) (ρ i) (hρ i (by omega))
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        htail hbgs hρ'
      change MonoList (e.1 ++ _) ∧ BackList n (e.1 ++ _) ∧ _
      refine ⟨(monoList_append _ _).mpr ⟨he.1, ht.1⟩,
        (backList_append _ _ _).mpr ⟨he.2.1, ht.2.1⟩, ?_, ?_⟩
      · simp only [compact, List.length_append, List.length_cons]
        have hsmall : e.1.length ≤ 1 := he.2.2.1
        have htailSmall := ht.2.2.1
        dsimp only [e] at *
        omega
      · intro i hi
        have hv := ht.2.2.2 i (by simp only [List.length_cons] at hi; omega)
        simpa only [compact, e, List.length_append, Nat.add_assoc] using hv

lemma compact_simulation (m n : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ i < m, RefValid n (ρ i))
    (x y : List Bool) (hx : x.length = m) (hy : y.length = n)
    (hxy : ∀ i < m, refValue y (ρ i) = x.getD i false) :
    ∀ i < m + gs.length,
      refValue (run (compact m n gs ρ).1 y) ((compact m n gs ρ).2 i) =
        (run gs x).getD i false := by
  induction gs generalizing m n ρ x y with
  | nil => simpa [compact, run_nil] using hxy
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      let e := emitGate n ρ g
      let z := run e.1 y
      let b := g.op.eval (g.inputs.map fun i => x.getD i false)
      have he := emitGate_spec n ρ g hhead (fun i hi => hρ i (hbg i hi))
      have hz : z.length = n + e.1.length := by simp [z, run_length, hy]
      have hρ' : ∀ i < m + 1,
          RefValid (n + e.1.length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono n _ (Nat.le_add_right _ _) (ρ i) (hρ i (by omega))
      have hstep : ∀ i < m + 1,
          refValue z (Function.update ρ m e.2 i) = (x ++ [b]).getD i false := by
        intro i hi
        by_cases him : i = m
        · subst i
          rw [Function.update_self, List.getD_append_right _ _ _ _ (by omega), hx]
          simp only [Nat.sub_self, List.getD_cons_zero]
          change refValue (run (emitGate n ρ g).1 y) (emitGate n ρ g).2 = b
          rw [he.2.2.2.2 y hy]
          congr 1
          exact List.map_congr_left (fun j hj => hxy j (hbg j hj))
        · have him' : i < m := by omega
          rw [Function.update_of_ne him, List.getD_append _ _ _ _ (by omega)]
          dsimp [z]
          rw [refValue_run e.1 y (ρ i) (by simpa [hy] using hρ i him')]
          exact hxy i him'
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        htail hbgs hρ' (x ++ [b]) z (by simp [hx]) hz hstep
      intro i hi
      have ht' := ht i (by simp only [List.length_cons] at hi; omega)
      simpa only [compact, run_append, run_cons] using ht'

def removableCount (k : ℕ) (gs : List Gate) : ℕ :=
  (gs.filter fun g => decide (g.inputs.length ≤ 1 ∨ k ∈ g.inputs)).length

lemma compact_saving (m n : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ i < m, RefValid n (ρ i)) (k : ℕ) (b : Bool)
    (hk : k < m) (hconst : ρ k = Sum.inl b) :
    (compact m n gs ρ).1.length + removableCount k gs ≤ gs.length := by
  induction gs generalizing m n ρ with
  | nil => simp [compact, removableCount]
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      let e := emitGate n ρ g
      have he := emitGate_spec n ρ g hhead (fun i hi => hρ i (hbg i hi))
      have hρ' : ∀ i < m + 1,
          RefValid (n + e.1.length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono n _ (Nat.le_add_right _ _) (ρ i) (hρ i (by omega))
      have hconst' : Function.update ρ m e.2 k = Sum.inl b := by
        rw [Function.update_of_ne (by omega)]
        exact hconst
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        htail hbgs hρ' (by omega) hconst'
      by_cases hremove : g.inputs.length ≤ 1 ∨ k ∈ g.inputs
      · have he0 : e.1 = [] := by
          rcases hremove with hshort | huser
          · exact emitGate_short n ρ g hshort
          · exact emitGate_constant n ρ g hhead k b huser hconst
        have hc : removableCount k (g :: gs) = removableCount k gs + 1 := by
          simp [removableCount, hremove]
        change (e.1 ++ (compact (m + 1) (n + e.1.length) gs (Function.update ρ m e.2)).1).length + removableCount k (g :: gs) ≤ (g :: gs).length
        rw [List.length_append, hc, List.length_cons]
        have hzero : e.1.length = 0 := by rw [he0]; rfl
        omega
      · have hc : removableCount k (g :: gs) = removableCount k gs := by
          simp [removableCount, hremove]
        change (e.1 ++ (compact (m + 1) (n + e.1.length) gs (Function.update ρ m e.2)).1).length + removableCount k (g :: gs) ≤ (g :: gs).length
        rw [List.length_append, hc, List.length_cons]
        have hsmall : e.1.length ≤ 1 := he.2.2.1
        omega

def BinaryList (gs : List Gate) : Prop :=
  ∀ g ∈ gs, ∃ a : Bool, ∃ i j : ℕ,
    g.op = binaryOp a ∧ g.inputs = [i, j] ∧ i ≠ j

lemma binaryList_mono (gs : List Gate) (hg : BinaryList gs) : MonoList gs := by
  intro g hmem
  obtain ⟨a, i, j, hop, hins, hij⟩ := hg g hmem
  refine ⟨?_, by simp [hins]⟩
  cases a <;> simp [hop, binaryOp]

lemma binaryList_append (gs hs : List Gate) :
    BinaryList (gs ++ hs) ↔ BinaryList gs ∧ BinaryList hs := by
  simp only [BinaryList, List.mem_append, or_imp, forall_and]

lemma reducePair_binary (a : Bool) (n : ℕ) (r s : Bool ⊕ ℕ) :
    BinaryList (reducePair a n r s).1 := by
  cases r with
  | inl b => simp only [reducePair]; split_ifs <;> simp [BinaryList]
  | inr i =>
      cases s with
      | inl b => simp only [reducePair]; split_ifs <;> simp [BinaryList]
      | inr j =>
          by_cases hij : i = j
          · simp [reducePair, hij, BinaryList]
          · intro g hg
            have hgg : g = ⟨binaryOp a, [i, j]⟩ := by
              simpa [reducePair, hij] using hg
            subst g
            exact ⟨a, i, j, rfl, rfl, hij⟩

lemma reduceRefs_binary (a : Bool) (n : ℕ) (rs : List (Bool ⊕ ℕ)) :
    BinaryList (reduceRefs a n rs).1 := by
  cases rs with
  | nil => simp [reduceRefs, BinaryList]
  | cons r rs =>
      cases rs with
      | nil => simp [reduceRefs, BinaryList]
      | cons s rs =>
          cases rs with
          | nil => exact reducePair_binary a n r s
          | cons t ts => simp [reduceRefs, BinaryList]

lemma compact_binary (m n : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ) :
    BinaryList (compact m n gs ρ).1 := by
  induction gs generalizing m n ρ with
  | nil => simp [compact, BinaryList]
  | cons g gs ih =>
      apply (binaryList_append _ _).mpr
      exact ⟨reduceRefs_binary _ _ _, ih _ _ _⟩

lemma binary_uniform (n : ℕ) (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList n gs) (b : Bool) :
    ∀ w < n + gs.length, (run gs (List.replicate n b)).getD w false = b := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hinput : w < n
      · rw [run_input _ _ _ (by simpa using hinput)]
        exact List.getD_replicate b hinput
      · let j := w - n
        have hj : j < gs.length := by dsimp [j]; omega
        have hwj : n + j = w := by dsimp [j]; omega
        have hmem : gs[j] ∈ gs := List.mem_of_getElem? (List.getElem?_eq_getElem hj)
        obtain ⟨a, i, k, hop, hins, hik⟩ := hg gs[j] hmem
        have hback := (backList_iff_lookup n gs).mp hb j gs[j]
          (by simp [List.getElem?_eq_getElem hj])
        have hi : i < w := by rw [← hwj]; exact hback i (by simp [hins])
        have hk : k < w := by rw [← hwj]; exact hback k (by simp [hins])
        have he := run_gate gs (List.replicate n b) j hj
        simp only [List.length_replicate, hwj, hins, hop, List.map_cons, List.map_nil,
          if_pos hi, if_pos hk] at he
        rw [he, ih i hi (by omega), ih k hk (by omega)]
        cases a <;> cases b <;> rfl

def fixInputRef (k : ℕ) (b : Bool) : ℕ → Bool ⊕ ℕ :=
  Function.update Sum.inr k (Sum.inl b)

lemma fixInputRef_valid (n k : ℕ) (b : Bool) :
    ∀ i < n, RefValid n (fixInputRef k b i) := by
  intro i hi
  by_cases hik : i = k
  · subst i
    simp [fixInputRef, RefValid]
  · simpa [fixInputRef, Function.update_of_ne hik, RefValid] using hi

lemma fixInputRef_value (x : List Bool) (k : ℕ) (b : Bool)
    (hk : k < x.length) :
    ∀ i < x.length, refValue x (fixInputRef k b i) = (x.set k b).getD i false := by
  intro i hi
  by_cases hik : i = k
  · subst i
    simp [fixInputRef, refValue, List.getD_eq_getElem?_getD, List.getElem?_set_self hk]
  · rw [show fixInputRef k b i = Sum.inr i by simp [fixInputRef, hik]]
    simp only [refValue, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hik)]

def restrictGates (n : ℕ) (gs : List Gate) (k : ℕ) (b : Bool) :
    List Gate × (ℕ → Bool ⊕ ℕ) := compact n n gs (fixInputRef k b)

lemma restrictGates_spec (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (k : ℕ) (b : Bool) (hk : k < n) :
    BinaryList (restrictGates n gs k b).1 ∧
    BackList n (restrictGates n gs k b).1 ∧
    (restrictGates n gs k b).1.length + removableCount k gs ≤ gs.length ∧
    (∀ i < n + gs.length,
      RefValid (n + (restrictGates n gs k b).1.length) ((restrictGates n gs k b).2 i)) ∧
    (∀ x : List Bool, x.length = n → ∀ i < n + gs.length,
      refValue (run (restrictGates n gs k b).1 x) ((restrictGates n gs k b).2 i) =
        (run gs (x.set k b)).getD i false) := by
  have hs := compact_shape n n gs (fixInputRef k b) hg hb (fixInputRef_valid n k b)
  refine ⟨compact_binary _ _ _ _, hs.2.1, ?_, hs.2.2.2, ?_⟩
  · exact compact_saving n n gs (fixInputRef k b) hg hb (fixInputRef_valid n k b)
      k b hk (by simp [fixInputRef])
  · intro x hx
    exact compact_simulation n n gs (fixInputRef k b) hg hb (fixInputRef_valid n k b)
      (x.set k b) x (by simpa using hx) hx
      (by simpa only [hx] using fixInputRef_value x k b (by omega))

lemma ref_output_of_nonconstant (n : ℕ) (gs : List Gate) (r : Bool ⊕ ℕ)
    (f : List Bool → Bool) (hr : RefValid (n + gs.length) r)
    (he : ∀ x : List Bool, x.length = n → refValue (run gs x) r = f x)
    (hnon : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y) :
    ∃ o : ℕ, o < n + gs.length ∧ r = Sum.inr o ∧
      ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x := by
  cases r with
  | inl b =>
      obtain ⟨x, y, hx, hy, hne⟩ := hnon
      have hex := he x hx
      have hey := he y hy
      exact False.elim (hne (hex.symm.trans hey))
  | inr o => exact ⟨o, hr, rfl, he⟩

lemma restrict_two_outputs (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (k : ℕ) (b : Bool) (hk : k < n)
    (o q : ℕ) (ho : o < n + gs.length) (hq : q < n + gs.length)
    (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs (x.set k b)).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs (x.set k b)).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ hs : List Gate, ∃ o' q' : ℕ,
      BinaryList hs ∧ BackList n hs ∧ hs.length + removableCount k gs ≤ gs.length ∧
      o' < n + hs.length ∧ q' < n + hs.length ∧
      (∀ x : List Bool, x.length = n → (run hs x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run hs x).getD q' false = h x) := by
  let t := restrictGates n gs k b
  have ht := restrictGates_spec n gs hg hb k b hk
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n t.1 (t.2 o) f
    (ht.2.2.2.1 o ho) (fun x hx => (ht.2.2.2.2 x hx o ho).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n t.1 (t.2 q) h
    (ht.2.2.2.1 q hq) (fun x hx => (ht.2.2.2.2 x hx q hq).trans (hh x hx)) hhn
  exact ⟨t.1, o', q', ht.1, ht.2.1, ht.2.2.1, ho', hq', hfo, hhq⟩

lemma removableCount_two_users (k : ℕ) (gs : List Gate) (i j : ℕ)
    (hi : i < gs.length) (hj : j < gs.length) (hij : i ≠ j)
    (hki : k ∈ gs[i].inputs) (hkj : k ∈ gs[j].inputs) :
    2 ≤ removableCount k gs := by
  let p : Gate → Bool := fun g => decide (g.inputs.length ≤ 1 ∨ k ∈ g.inputs)
  have hpi : p gs[i] = true := by simp [p, hki]
  have hpj : p gs[j] = true := by simp [p, hkj]
  have hcount : ∀ (ls : List Gate) (i j : ℕ) (hi : i < ls.length) (hj : j < ls.length),
      i ≠ j → p ls[i] = true → p ls[j] = true → 2 ≤ (ls.filter p).length := by
    intro ls
    induction ls with
    | nil => intro i j hi hj; simp at hi
    | cons g ls ih =>
        intro i j hi hj hij hpi hpj
        simp only [List.length_cons] at hi hj
        cases i with
        | zero =>
            cases j with
            | zero => exact False.elim (hij rfl)
            | succ j =>
                have hp : p g = true := hpi
                have hm : ls[j] ∈ ls.filter p := List.mem_filter.mpr
                  ⟨List.mem_of_getElem? (List.getElem?_eq_getElem (by omega)), hpj⟩
                have hpos : 0 < (ls.filter p).length := List.length_pos_iff.mpr (by
                  intro heq
                  simp [heq] at hm)
                simp only [List.filter_cons_of_pos hp, List.length_cons]
                omega
        | succ i =>
            cases j with
            | zero =>
                have hp : p g = true := hpj
                have hm : ls[i] ∈ ls.filter p := List.mem_filter.mpr
                  ⟨List.mem_of_getElem? (List.getElem?_eq_getElem (by omega)), hpi⟩
                have hpos : 0 < (ls.filter p).length := List.length_pos_iff.mpr (by
                  intro heq
                  simp [heq] at hm)
                simp only [List.filter_cons_of_pos hp, List.length_cons]
                omega
            | succ j =>
                have htail := ih i j (by omega) (by omega) (by omega) hpi hpj
                by_cases hp : p g = true
                · simp only [List.filter_cons_of_pos hp, List.length_cons]
                  omega
                · simpa only [List.filter_cons_of_neg hp] using htail
  exact hcount gs i j hi hj hij hpi hpj

def cutRef (m : ℕ) (b : Bool) : ℕ → Bool ⊕ ℕ :=
  Function.update Sum.inr m (Sum.inl b)

lemma cutRef_valid (m : ℕ) (b : Bool) :
    ∀ i < m + 1, RefValid m (cutRef m b i) := by
  intro i hi
  by_cases him : i = m
  · subst i
    simp [cutRef, RefValid]
  · simp only [cutRef, Function.update_of_ne him, RefValid]
    omega

lemma cutRef_value (x : List Bool) (b : Bool) :
    ∀ i < x.length + 1,
      refValue x (cutRef x.length b i) = (x ++ [b]).getD i false := by
  intro i hi
  by_cases him : i = x.length
  · subst i
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp [cutRef, refValue]
  · rw [List.getD_append _ _ _ _ (by omega)]
    simp [cutRef, him, refValue]

def cutSuffix (m : ℕ) (gs : List Gate) (b : Bool) :
    List Gate × (ℕ → Bool ⊕ ℕ) := compact (m + 1) m gs (cutRef m b)

lemma cutSuffix_spec (m : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList (m + 1) gs) (b : Bool) :
    BinaryList (cutSuffix m gs b).1 ∧ BackList m (cutSuffix m gs b).1 ∧
    (cutSuffix m gs b).1.length + removableCount m gs ≤ gs.length ∧
    (∀ i < m + 1 + gs.length,
      RefValid (m + (cutSuffix m gs b).1.length) ((cutSuffix m gs b).2 i)) ∧
    (∀ x : List Bool, x.length = m → ∀ i < m + 1 + gs.length,
      refValue (run (cutSuffix m gs b).1 x) ((cutSuffix m gs b).2 i) =
        (run gs (x ++ [b])).getD i false) := by
  have hs := compact_shape (m + 1) m gs (cutRef m b) hg hb (cutRef_valid m b)
  refine ⟨compact_binary _ _ _ _, hs.2.1, ?_, hs.2.2.2, ?_⟩
  · exact compact_saving (m + 1) m gs (cutRef m b) hg hb (cutRef_valid m b)
      m b (by omega) (by simp [cutRef])
  · intro x hx
    apply compact_simulation (m + 1) m gs (cutRef m b) hg hb (cutRef_valid m b)
      (x ++ [b]) x (by simp [hx]) hx
    simpa only [hx] using cutRef_value x b

lemma cutSuffix_old (m : ℕ) (gs : List Gate) (b : Bool) (i : ℕ) (hi : i < m) :
    (cutSuffix m gs b).2 i = Sum.inr i := by
  rw [cutSuffix, compact_old _ _ _ _ _ (by omega)]
  simp [cutRef, show i ≠ m by omega]

def maskFrom : ℕ → Finset ℕ → List Gate → List Gate
  | _, _, [] => []
  | n, A, g :: gs => (if n ∈ A then g else ⟨GateOp.or, []⟩) :: maskFrom (n + 1) A gs

def retainedCount : ℕ → Finset ℕ → List Gate → ℕ
  | _, _, [] => 0
  | n, A, _ :: gs => (if n ∈ A then 1 else 0) + retainedCount (n + 1) A gs

lemma maskFrom_length (n : ℕ) (A : Finset ℕ) (gs : List Gate) :
    (maskFrom n A gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [maskFrom, ih]

lemma maskFrom_mono (n : ℕ) (A : Finset ℕ) (gs : List Gate) (hg : MonoList gs) :
    MonoList (maskFrom n A gs) := by
  induction gs generalizing n with
  | nil => simp [maskFrom, MonoList]
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      intro h hh
      simp only [maskFrom, List.mem_cons] at hh
      rcases hh with rfl | hh
      · split_ifs
        · exact hhead
        · exact ⟨Or.inr rfl, by simp⟩
      · exact ih (n + 1) htail h hh

lemma maskFrom_back (n : ℕ) (A : Finset ℕ) (gs : List Gate) (hb : BackList n gs) :
    BackList n (maskFrom n A gs) := by
  induction gs generalizing n with
  | nil => trivial
  | cons g gs ih =>
      obtain ⟨hhead, htail⟩ := hb
      refine ⟨?_, ih (n + 1) htail⟩
      by_cases hn : n ∈ A
      · simpa [hn] using hhead
      · simp [hn]

lemma maskFrom_lookup (n : ℕ) (A : Finset ℕ) (gs : List Gate) (j : ℕ) :
    (maskFrom n A gs)[j]? = gs[j]?.map (fun g => if n + j ∈ A then g else ⟨.or, []⟩) := by
  induction gs generalizing n j with
  | nil => simp [maskFrom]
  | cons g gs ih =>
      cases j with
      | zero => simp [maskFrom]
      | succ j =>
          simpa [maskFrom, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using ih (n + 1) j

lemma retainedCount_card (n : ℕ) (A : Finset ℕ) (gs : List Gate) :
    retainedCount n A gs = (A.filter fun w => n ≤ w ∧ w < n + gs.length).card := by
  induction gs generalizing n with
  | nil =>
      have hf : (A.filter fun w => n ≤ w ∧ w < n + ([] : List Gate).length) = ∅ := by
        ext w
        simp [Nat.not_lt_of_ge]

      rw [hf] <;> rfl
  | cons g gs ih =>
      let B := A.filter fun w => n + 1 ≤ w ∧ w < n + 1 + gs.length
      have hnB : n ∉ B := by simp [B]
      by_cases hn : n ∈ A
      · have hsplit : (A.filter fun w => n ≤ w ∧ w < n + (g :: gs).length) =
            insert n B := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, B, List.length_cons]
          constructor
          · rintro ⟨hwA, hlow, hupp⟩
            by_cases hwn : w = n
            · exact Or.inl hwn
            · exact Or.inr ⟨hwA, by omega, by omega⟩
          · rintro (rfl | ⟨hwA, hlow, hupp⟩)
            · exact ⟨hn, Nat.le_refl _, by omega⟩
            · exact ⟨hwA, by omega, by omega⟩
        rw [hsplit, Finset.card_insert_of_notMem hnB]
        simp only [retainedCount, if_pos hn, ih]
        dsimp [B]
        omega
      · have hsplit : (A.filter fun w => n ≤ w ∧ w < n + (g :: gs).length) = B := by
          ext w
          simp only [Finset.mem_filter, B, List.length_cons]
          constructor
          · rintro ⟨hwA, hlow, hupp⟩
            have hwn : w ≠ n := by rintro rfl; exact hn hwA
            exact ⟨hwA, by omega, by omega⟩
          · rintro ⟨hwA, hlow, hupp⟩
            exact ⟨hwA, by omega, by omega⟩
        rw [hsplit]
        simp [retainedCount, hn, ih, B]

lemma retainedCount_le (n : ℕ) (A : Finset ℕ) (gs : List Gate) :
    retainedCount n A gs ≤ A.card := by
  rw [retainedCount_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma maskFrom_agree (n : ℕ) (A : Finset ℕ) (gs : List Gate)
    (S : Set ℕ) (hcl : Closed n gs S)
    (hkeep : ∀ w ∈ S, n ≤ w → w ∈ A)
    (x : List Bool) (hx : x.length = n) :
    ∀ w ∈ S, (run (maskFrom n A gs) x).getD w false = (run gs x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hin : w < n
      · rw [run_input _ _ _ (by omega), run_input _ _ _ (by omega)]
      · by_cases hvalid : w < n + gs.length
        · let j := w - n
          have hj : j < gs.length := by dsimp [j]; omega
          have hwj : n + j = w := by dsimp [j]; omega
          have hj' : j < (maskFrom n A gs).length := by simpa [maskFrom_length] using hj
          have hlookup : (maskFrom n A gs)[j]? = some gs[j] := by
            rw [maskFrom_lookup, List.getElem?_eq_getElem hj]
            simp [hwj, hkeep w hw (by omega)]
          have hgate : (maskFrom n A gs)[j] = gs[j] := by
            rw [List.getElem?_eq_getElem hj'] at hlookup
            exact Option.some.inj hlookup
          have he₁ := run_gate (maskFrom n A gs) x j hj'
          have he₂ := run_gate gs x j hj
          rw [hx, hwj, hgate] at he₁
          rw [hx, hwj] at he₂
          rw [he₁, he₂]
          congr 1
          apply List.map_congr_left
          intro i hi
          by_cases hiw : i < w
          · rw [if_pos hiw, if_pos hiw]
            apply ih i hiw
            apply hcl w hw (by omega) gs[j] _ i hi hiw
            change gs[j] ∈ gs[j]?
            simp [List.getElem?_eq_getElem hj]
          · rw [if_neg hiw, if_neg hiw]
        · rw [run_invalid _ _ _ (by rw [hx, maskFrom_length]; omega),
            run_invalid _ _ _ (by omega)]

lemma compact_mask_bound (m n : ℕ) (A : Finset ℕ) (gs : List Gate)
    (ρ : ℕ → Bool ⊕ ℕ) (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ i < m, RefValid n (ρ i)) :
    (compact m n (maskFrom m A gs) ρ).1.length ≤ retainedCount m A gs := by
  induction gs generalizing m n ρ with
  | nil => simp [maskFrom, compact, retainedCount]
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      let g' : Gate := if m ∈ A then g else ⟨.or, []⟩
      let e := emitGate n ρ g'
      have hmg : MonoGate g' := by
        dsimp [g']
        split_ifs
        · exact hhead
        · exact ⟨Or.inr rfl, by simp⟩
      have hback : ∀ i ∈ g'.inputs, i < m := by
        dsimp [g']
        split_ifs
        · exact hbg
        · simp
      have he := emitGate_spec n ρ g' hmg (fun i hi => hρ i (hback i hi))
      have hρ' : ∀ i < m + 1,
          RefValid (n + e.1.length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono n _ (Nat.le_add_right _ _) (ρ i) (hρ i (by omega))
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        htail hbgs hρ'
      have hlen : e.1.length ≤ (if m ∈ A then 1 else 0) := by
        by_cases hm : m ∈ A
        · rw [if_pos hm]
          exact he.2.2.1
        · rw [if_neg hm]
          have he0 : e.1 = [] := emitGate_short n ρ g' (by simp [g', hm])
          simp [he0]
      simpa only [maskFrom, compact, retainedCount, List.length_append, e, g']
        using Nat.add_le_add hlen ht

lemma prune_closed (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (S : Set ℕ) (hcl : Closed n gs S)
    (A : Finset ℕ) (hkeep : ∀ w ∈ S, n ≤ w → w ∈ A) :
    ∃ hs : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList hs ∧ BackList n hs ∧ hs.length ≤ A.card ∧
      (∀ i < n + gs.length, RefValid (n + hs.length) (ρ i)) ∧
      (∀ x : List Bool, x.length = n → ∀ i ∈ S, i < n + gs.length →
        refValue (run hs x) (ρ i) = (run gs x).getD i false) := by
  let ms := maskFrom n A gs
  let t := compact n n ms Sum.inr
  have hm := maskFrom_mono n A gs hg
  have hback := maskFrom_back n A gs hb
  have hinit : ∀ i < n, RefValid n (Sum.inr i) := fun i hi => hi
  have ht := compact_shape n n ms Sum.inr hm hback hinit
  refine ⟨t.1, t.2, compact_binary _ _ _ _, ht.2.1, ?_, ?_, ?_⟩
  · exact (compact_mask_bound n n A gs Sum.inr hg hb hinit).trans (retainedCount_le n A gs)
  · intro i hi
    exact ht.2.2.2 i (by simpa [ms, maskFrom_length] using hi)
  · intro x hx i hi hiv
    have hc := compact_simulation n n ms Sum.inr hm hback hinit x x hx hx
      (fun _ _ => rfl) i (by simpa [ms, maskFrom_length] using hiv)
    exact hc.trans (maskFrom_agree n A gs S hcl hkeep x hx i hi)

lemma prune_cone (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o : ℕ) (ho : o < n + gs.length) :
    ∃ hs : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList hs ∧ BackList n hs ∧ hs.length ≤ (coneGates n gs o).card ∧
      (∀ i ∈ Cone n gs o, RefValid (n + hs.length) (ρ i)) ∧
      (∀ x : List Bool, x.length = n → ∀ i ∈ Cone n gs o,
        refValue (run hs x) (ρ i) = (run gs x).getD i false) := by
  obtain ⟨hs, ρ, hbin, hback, hsize, hvalid, heval⟩ :=
    prune_closed n gs hg hb (Cone n gs o) (cone_closed n gs o) (coneGates n gs o)
      (fun w hw hn => (mem_coneGates n gs o w ho).mpr ⟨hw, hn⟩)
  refine ⟨hs, ρ, hbin, hback, hsize, ?_, ?_⟩
  · intro i hi
    exact hvalid i (cone_bounded n gs o ho i hi)
  · intro x hx i hi
    exact heval x hx i hi (cone_bounded n gs o ho i hi)

lemma removableCount_user (k : ℕ) (gs : List Gate) (g : Gate)
    (hg : g ∈ gs) (hk : k ∈ g.inputs) : 1 ≤ removableCount k gs := by
  have hm : g ∈ gs.filter (fun g => decide (g.inputs.length ≤ 1 ∨ k ∈ g.inputs)) :=
    List.mem_filter.mpr ⟨hg, by simp [hk]⟩
  have hp := List.length_pos_iff_exists_mem.mpr ⟨g, hm⟩
  exact hp

lemma cut_after_prefix (n : ℕ) (ps ss : List Gate)
    (hp : BinaryList ps) (hpb : BackList n ps) (hs : MonoList ss)
    (hsb : BackList (n + ps.length + 1) ss) (b : Bool) :
    ∃ ts : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList ts ∧ BackList n ts ∧
      ts.length + 1 + removableCount (n + ps.length) ss ≤ ps.length + 1 + ss.length ∧
      (∀ i < n + ps.length, ρ i = Sum.inr i) ∧
      (∀ i < n + ps.length + 1 + ss.length, RefValid (n + ts.length) (ρ i)) ∧
      (∀ x : List Bool, x.length = n → ∀ i < n + ps.length + 1 + ss.length,
        refValue (run ts x) (ρ i) = (run ss (run ps x ++ [b])).getD i false) := by
  let t := cutSuffix (n + ps.length) ss b
  have ht := cutSuffix_spec (n + ps.length) ss hs hsb b
  refine ⟨ps ++ t.1, t.2, (binaryList_append _ _).mpr ⟨hp, ht.1⟩,
    (backList_append _ _ _).mpr ⟨hpb, ht.2.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have hcount := ht.2.2.1
    dsimp only [t]
    omega
  · exact fun i hi => cutSuffix_old (n + ps.length) ss b i hi
  · intro i hi
    have hv := ht.2.2.2.1 i hi
    simpa only [List.length_append, Nat.add_assoc] using hv
  · intro x hx i hi
    rw [run_append]
    exact ht.2.2.2.2 (run ps x) (by rw [run_length, hx]) i hi

lemma cut_after_prefix_two_saved (n : ℕ) (ps ss : List Gate)
    (hp : BinaryList ps) (hpb : BackList n ps) (hs : MonoList ss)
    (hsb : BackList (n + ps.length + 1) ss) (b : Bool)
    (huser : ∃ g ∈ ss, n + ps.length ∈ g.inputs) :
    ∃ ts : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length + 2 ≤ ps.length + 1 + ss.length ∧
      (∀ i < n + ps.length, ρ i = Sum.inr i) ∧
      (∀ i < n + ps.length + 1 + ss.length, RefValid (n + ts.length) (ρ i)) ∧
      (∀ x : List Bool, x.length = n → ∀ i < n + ps.length + 1 + ss.length,
        refValue (run ts x) (ρ i) = (run ss (run ps x ++ [b])).getD i false) := by
  obtain ⟨ts, ρ, hbin, hb, hcount, hold, hvalid, heval⟩ :=
    cut_after_prefix n ps ss hp hpb hs hsb b
  obtain ⟨g, hmem, hi⟩ := huser
  have hsave := removableCount_user (n + ps.length) ss g hmem hi
  exact ⟨ts, ρ, hbin, hb, by omega, hold, hvalid, heval⟩

lemma simplify_two_outputs (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o q : ℕ) (ho : o < n + gs.length) (hq : q < n + gs.length)
    (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs x).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length ≤ gs.length ∧
      o' < n + ts.length ∧ q' < n + ts.length ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD q' false = h x) := by
  let t := compact n n gs Sum.inr
  have hinit : ∀ i < n, RefValid n (Sum.inr i) := fun i hi => hi
  have ht := compact_shape n n gs Sum.inr hg hb hinit
  have he : ∀ x : List Bool, x.length = n → ∀ i < n + gs.length,
      refValue (run t.1 x) (t.2 i) = (run gs x).getD i false := by
    intro x hx
    exact compact_simulation n n gs Sum.inr hg hb hinit x x hx hx (fun _ _ => rfl)
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n t.1 (t.2 o) f
    (ht.2.2.2 o ho) (fun x hx => (he x hx o ho).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n t.1 (t.2 q) h
    (ht.2.2.2 q hq) (fun x hx => (he x hx q hq).trans (hh x hx)) hhn
  exact ⟨t.1, o', q', compact_binary _ _ _ _, ht.2.1, ht.2.2.1, ho', hq', hfo, hhq⟩

lemma prune_cone_two_outputs (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o q : ℕ) (ho : o < n + gs.length)
    (hq : q ∈ Cone n gs o) (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs x).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length ≤ (coneGates n gs o).card ∧
      o' < n + ts.length ∧ q' < n + ts.length ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD q' false = h x) := by
  obtain ⟨ts, ρ, hbin, hb', hsize, hvalid, heval⟩ := prune_cone n gs hg hb o ho
  have hoc := cone_self n gs o
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n ts (ρ o) f
    (hvalid o hoc) (fun x hx => (heval x hx o hoc).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n ts (ρ q) h
    (hvalid q hq) (fun x hx => (heval x hx q hq).trans (hh x hx)) hhn
  exact ⟨ts, o', q', hbin, hb', hsize, ho', hq', hfo, hhq⟩

def RValue (x : List Bool) : Bool :=
  x.getD 1 false && (x.getD 4 false || (x.getD 3 false && x.getD 5 false))

def PValue (x : List Bool) : Bool :=
  x.getD 3 false || (x.getD 1 false && x.getD 5 false)

def QValue (x : List Bool) : Bool :=
  x.getD 3 false || (x.getD 1 false && (x.getD 4 false || x.getD 5 false))

lemma minimum_formula_of_inputs (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length) (I : Finset ℕ)
    (hI : I ⊆ coneInputs n gs o)
    (hcount : I.card = (coneGates n gs o).card + 1) :
    ∃ φ : DMFormula n, Positive φ ∧ formulaInputs φ = I ∧
      φ.leaves = I.card ∧ Follows gs o φ ∧
      ∀ x : List Bool, x.length = n →
        φ.eval (fun i => x.getD i.val false) = (run gs x).getD o false := by
  have hbound := cone_card_bound n gs hg o ho
  have heq : coneInputs n gs o = I :=
    (Finset.eq_of_subset_of_card_le hI (by omega)).symm
  have hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1 := by
    rw [heq, hcount]
  obtain ⟨φ, hp, hi, hl, hw, he⟩ :=
    saturated_unfold n gs hg o ho hsat o (cone_self n gs o)
  exact ⟨φ, hp, hi.trans heq, hl.trans (congrArg Finset.card heq), hw, he⟩

lemma formulaTerms_of_semantics {n : ℕ} (φ : DMFormula n) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves) (f : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n →
      φ.eval (fun i => x.getD i.val false) = f x)
    (A : Finset (Finset ℕ)) (hA : ReducedTerms A)
    (hset : ∀ s : Finset ℕ, f (setInput n s) = true ↔ ∃ t ∈ A, t ⊆ s) :
    formulaTerms φ = A := by
  apply reducedTerms_unique _ _ (formulaTerms_reduced φ ht) hA
  intro s
  have hsem : φ.eval (fun i => decide (i.val ∈ s)) = f (setInput n s) := by
    rw [← formula_eval_setInput]
    exact hf _ (by simp [setInput])
  have he := formulaTerms_eval φ hp (fun i => decide (i ∈ s))
  rw [hsem, hset] at he
  simpa only [decide_eq_true_eq, Finset.subset_iff] using he.symm

lemma formula_one_or_of_two_terms {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hcard : (formulaTerms φ).card = 2) : orNodes φ = 1 := by
  have hupper := orNodes_bound φ ht
  have hnonzero : orNodes φ ≠ 0 := by
    intro hz
    have hone := formulaTerms_card_one_of_zero_or φ ht hz
    omega
  omega

lemma pair_core_recovery (C A B U V : Finset ℕ)
    (hC : Disjoint C (A ∪ B)) (hAB : Disjoint A B) (hne : U ≠ V)
    (hterms : ({C ∪ A, C ∪ B} : Finset (Finset ℕ)) = {U, V}) :
    C = U ∩ V ∧
      ((A = U \ C ∧ B = V \ C) ∨ (A = V \ C ∧ B = U \ C)) := by
  have hCA : Disjoint C A := Finset.disjoint_left.mpr
    (fun i hi hj => Finset.disjoint_left.mp hC hi (Finset.mem_union.mpr (Or.inl hj)))
  have hCB : Disjoint C B := Finset.disjoint_left.mpr
    (fun i hi hj => Finset.disjoint_left.mp hC hi (Finset.mem_union.mpr (Or.inr hj)))
  rcases pair_term_families (C ∪ A) (C ∪ B) U V hne hterms with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [← ha, ← hb, disjoint_core_inter C A B hAB]
    · rw [← ha, disjoint_core_sdiff C A hCA]
    · rw [← hb, disjoint_core_sdiff C B hCB]
  · refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [← hb, ← ha, disjoint_core_inter C B A hAB.symm]
    · rw [← ha, disjoint_core_sdiff C A hCA]
    · rw [← hb, disjoint_core_sdiff C B hCB]

lemma R_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x) :
    ({1, 3, 4, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h1 := essential_of_set 6 gs o 1 RValue hf
    [false, false, false, false, true, false] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 RValue hf
    [false, true, false, false, false, true] rfl rfl rfl
  have h4 := essential_of_set 6 gs o 4 RValue hf
    [false, true, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 RValue hf
    [false, true, false, true, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 4 ho).mpr ⟨h4, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma R_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x) :
    3 ≤ (coneGates 6 gs o).card := by
  have hcard : 4 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (R_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma R_minimum_formula (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x)
    (hthree : (coneGates 6 gs o).card = 3) :
    ∃ φ : DMFormula 6, Positive φ ∧ formulaInputs φ = {1, 3, 4, 5} ∧
      φ.leaves = 4 ∧ Follows gs o φ ∧
      ∀ x : List Bool, x.length = 6 →
        φ.eval (fun i => x.getD i.val false) = RValue x := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {1, 3, 4, 5} (R_inputs_subset gs o ho hf) (by simp [hthree])
  refine ⟨φ, hp, hi, by simpa using hl, hw, ?_⟩
  intro x hx
  exact (he x hx).trans (hf x hx)

lemma R_setInput (s : Finset ℕ) :
    RValue (setInput 6 s) = true ↔
      ({1, 4} : Finset ℕ) ⊆ s ∨ ({1, 3, 5} : Finset ℕ) ⊆ s := by
  unfold RValue setInput
  rw [getD_ofFn_at _ 1 (by omega), getD_ofFn_at _ 4 (by omega),
    getD_ofFn_at _ 3 (by omega), getD_ofFn_at _ 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  tauto

lemma R_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = RValue x) :
    formulaTerms φ = ({{1, 4}, {1, 3, 5}} : Finset (Finset ℕ)) := by
  apply formulaTerms_of_semantics φ hp ht RValue hf
  · intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl
    · rcases ht with rfl | rfl
      · rfl
      · have h := hst (show 4 ∈ ({1, 4} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl
      · have h := hst (show 3 ∈ ({1, 3, 5} : Finset ℕ) by simp)
        simp at h
      · rfl
  · intro s
    rw [R_setInput]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨{1, 4}, Or.inl rfl, h⟩
      · exact ⟨{1, 3, 5}, Or.inr rfl, h⟩
    · rintro ⟨t, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h

lemma R_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {1, 3, 4, 5}) (hl : φ.leaves = 4)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = RValue x) :
    ∃ χ : DMFormula 6, VShape χ ∧ AndJoin φ (.lit 1 true) χ := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  have hterms := R_formulaTerms φ hp ht hf
  have hne : ({1, 4} : Finset ℕ) ≠ {1, 3, 5} := by
    intro heq
    have h : 4 ∈ ({1, 3, 5} : Finset ℕ) := by rw [← heq]; simp
    simp at h
  have hor : orNodes φ = 1 := formula_one_or_of_two_terms φ ht (by rw [hterms] <;> simp [hne])
  obtain ⟨C, p, q, hoc, hp0, hq0, hC, hin, hterms'⟩ := one_or_core φ ht hor
  have hpos : Positive (.or p q) := occurs_positive _ φ hp hoc
  have htc := occurs_tight (.or p q) φ ht hoc
  obtain ⟨htp, htq, hdis⟩ := formula_tight_pair p q htc
  obtain ⟨hc, hpq⟩ := pair_core_recovery C (formulaInputs p) (formulaInputs q)
    {1, 4} {1, 3, 5} hC hdis hne (hterms'.symm.trans hterms)
  have hc' : C = {1} := by
    rw [hc]
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hleft : ({1, 4} : Finset ℕ) \ C = {4} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hright : ({1, 3, 5} : Finset ℕ) \ C = {3, 5} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hshape : VShape (.or p q) := by
    refine ⟨p, q, rfl, ?_⟩
    rw [hleft, hright] at hpq
    rcases hpq with ⟨hip, hiq⟩ | ⟨hip, hiq⟩
    · exact Or.inl ⟨singleton_e_shape p hpos.1 htp hip,
        pair_df_shape q hpos.2 hq0 htq hiq⟩
    · exact Or.inr ⟨singleton_e_shape q hpos.2 htq hiq,
        pair_df_shape p hpos.1 hp0 htp hip⟩
  obtain ⟨hcl, hcor, hci⟩ := VShape_measures (.or p q) hshape
  obtain ⟨i, hj⟩ := one_and_extension (.or p q) φ hp hoc (by omega) (by omega)
  have heq := andJoin_inputs φ (.lit i true) (.or p q) hj
  have heq' : ({1, 3, 4, 5} : Finset ℕ) = {i.val} ∪ {3, 4, 5} := by
    change formulaInputs φ = {i.val} ∪ formulaInputs (.or p q) at heq
    simpa only [hi, hci] using heq
  have hmem : 1 ∈ ({i.val} ∪ {3, 4, 5} : Finset ℕ) := by rw [← heq']; simp
  have hiv : i.val = 1 := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hii : i = (1 : Fin 6) := Fin.ext hiv
  exact ⟨.or p q, hshape, by simpa only [hii] using hj⟩

lemma R_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x)
    (hthree : (coneGates 6 gs o).card = 3) :
    ∃ u v : ℕ, BinaryAt gs u .and 3 5 ∧ BinaryAt gs v .or 4 u ∧
      BinaryAt gs o .and 1 v := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := R_minimum_formula gs hg o ho hf hthree
  obtain ⟨χ, hshape, hj⟩ := R_formula_shape φ hp hi hl he
  obtain ⟨b, v, hv, hb, hχ⟩ := follows_andJoin gs o φ (.lit 1 true) χ hw hj
  have hb' : b = 1 := hb.1
  obtain ⟨u, hu, hv'⟩ := follows_VShape_binary gs v χ hχ hshape
  exact ⟨u, v, hu, hv', by simpa only [hb'] using hv⟩

lemma R_wiring_cone (gs : List Gate) (o u v : ℕ)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : BinaryAt gs o .and 1 v) (z : ℕ) :
    z ∈ Cone 6 gs o ↔
      z = o ∨ z = v ∨ z = u ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  rw [binaryAt_cone_iff gs o .and 1 v hw z,
    binaryAt_cone_iff gs v .or 4 u hv z,
    binaryAt_cone_iff gs u .and 3 5 hu z,
    cone_input_eq 6 gs 1 (by omega), cone_input_eq 6 gs 3 (by omega),
    cone_input_eq 6 gs 4 (by omega), cone_input_eq 6 gs 5 (by omega)]
  simp only [Set.mem_singleton_iff]
  tauto

lemma R_wiring_gate_set (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : BinaryAt gs o .and 1 v) : coneGates 6 gs o = {u, v, o} := by
  have hun := hu.1
  have hvn := hv.1
  have hon := hw.1
  ext z
  rw [mem_coneGates 6 gs o z ho, R_wiring_cone gs o u v hu hv hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma R_wiring_values (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : BinaryAt gs o .and 1 v) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD u false = UValue x ∧
    (run gs x).getD v false = VValue x ∧
    (run gs x).getD o false = RValue x := by
  have hub : u < 6 + gs.length := hv.2.2.1.trans (hw.2.2.1.trans ho)
  have hvb : v < 6 + gs.length := hw.2.2.1.trans ho
  have heU := binaryAt_run gs u .and 3 5 hu hub (Or.inl rfl) x hx
  have hU : (run gs x).getD u false = UValue x := by
    simpa [-List.getD_eq_getElem?_getD, UValue, GateOp.eval, run_input gs x 3 (by omega),
      run_input gs x 5 (by omega)] using heU
  have heV := binaryAt_run gs v .or 4 u hv hvb (Or.inr rfl) x hx
  have hV : (run gs x).getD v false = VValue x := by
    simpa [-List.getD_eq_getElem?_getD, VValue, GateOp.eval, run_input gs x 4 (by omega), hU] using heV
  refine ⟨hU, hV, ?_⟩
  have heR := binaryAt_run gs o .and 1 v hw ho (Or.inl rfl) x hx
  simpa [-List.getD_eq_getElem?_getD, RValue, VValue, UValue, GateOp.eval, run_input gs x 1 (by omega), hV] using heR

lemma R_minimum_boundary (gs : List Gate) (o q u v : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hu : BinaryAt gs u .and 3 5) (hv : BinaryAt gs v .or 4 u)
    (hw : BinaryAt gs o .and 1 v) (L : List Bool → Bool)
    (hL : L = PValue ∨ L = QValue)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    ({1, 3, 5} : Finset ℕ) ⊆ stopBoundary 6 gs (coneGates 6 gs o) q := by
  let A := coneGates 6 gs o
  let B := stopBoundary 6 gs A q
  have hA : A = {u, v, o} := R_wiring_gate_set gs o u v ho hu hv hw
  have he := R_wiring_values gs o u v ho hu hv hw
  have hit (k : ℕ) (x : List Bool) (hx : x.length = 6)
      (h0 : L x = false) (h1 : L (x.set k true) = true)
      (hU : UValue x = UValue (x.set k true))
      (hV : VValue x = VValue (x.set k true))
      (hR : RValue x = RValue (x.set k true)) : k ∈ B := by
    obtain ⟨w, hwB, hw⟩ := stop_hit_of_set 6 gs A q k hq L hf x hx h0 h1 ∅ (by
      intro z hz _
      have hy : (x.set k true).length = 6 := by simp [hx]
      rw [hA] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (he x hx).1.trans (hU.trans (he _ hy).1.symm)
      · exact (he x hx).2.1.trans (hV.trans (he _ hy).2.1.symm)
      · exact (he x hx).2.2.trans (hR.trans (he _ hy).2.2.symm))
    have hwk : w = k := by simpa using hw
    simpa only [hwk] using hwB
  have h1 : 1 ∈ B := hit 1 [false, false, false, false, false, true]
    rfl (by rcases hL with rfl | rfl <;> rfl)
    (by rcases hL with rfl | rfl <;> rfl) rfl rfl rfl
  have h3 : 3 ∈ B := hit 3 [false, false, false, false, false, false]
    rfl (by rcases hL with rfl | rfl <;> rfl)
    (by rcases hL with rfl | rfl <;> rfl) rfl rfl rfl
  have h5 : 5 ∈ B := hit 5 [false, true, false, false, false, false]
    rfl (by rcases hL with rfl | rfl <;> rfl)
    (by rcases hL with rfl | rfl <;> rfl) rfl rfl rfl
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact h1
  · exact h3
  · exact h5

lemma R_three_extension_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hR : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x)
    (L : List Bool → Bool) (hL : L = PValue ∨ L = QValue)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hthree : (coneGates 6 gs o).card = 3) : 5 ≤ gs.length := by
  obtain ⟨u, v, hu, hv, hw⟩ := R_minimum_wiring gs hg o ho hR hthree
  have hboundary : 3 ≤ (stopBoundary 6 gs (coneGates 6 gs o) q).card := by
    simpa using Finset.card_le_card (R_minimum_boundary gs o q u v ho hq hu hv hw L hL hf)
  have hA : coneGates 6 gs o ⊆ Finset.Ico 6 (6 + gs.length) := by
    intro w hw
    obtain ⟨hwc, hwn⟩ := (mem_coneGates 6 gs o w ho).mp hw
    exact Finset.mem_Ico.mpr ⟨hwn, cone_bounded 6 gs o ho w hwc⟩
  have hupper := stop_boundary_total_bound 6 gs hg (coneGates 6 gs o) hA q hq
  omega

lemma coneGates_subset_range (n : ℕ) (gs : List Gate) (o : ℕ)
    (ho : o < n + gs.length) : coneGates n gs o ⊆ Finset.Ico n (n + gs.length) := by
  intro w hw
  obtain ⟨hwc, hwn⟩ := (mem_coneGates n gs o w ho).mp hw
  exact Finset.mem_Ico.mpr ⟨hwn, cone_bounded n gs o ho w hwc⟩

lemma coneGates_card_le (n : ℕ) (gs : List Gate) (o : ℕ)
    (ho : o < n + gs.length) : (coneGates n gs o).card ≤ gs.length := by
  simpa using Finset.card_le_card (coneGates_subset_range n gs o ho)

lemma coneGates_eq_range (n : ℕ) (gs : List Gate) (o : ℕ)
    (ho : o < n + gs.length) (hcard : (coneGates n gs o).card = gs.length) :
    coneGates n gs o = Finset.Ico n (n + gs.length) := by
  apply Finset.eq_of_subset_of_card_le (coneGates_subset_range n gs o ho)
  simpa [hcard]

lemma getD_setInput (n : ℕ) (s : Finset ℕ) (i : ℕ) (hi : i < n) :
    (setInput n s).getD i false = decide (i ∈ s) := by
  exact getD_ofFn_at (fun j : Fin n => decide (j.val ∈ s)) i hi

lemma R_minimum_no_Q_dominator (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length) (hsize : gs.length ≤ 3)
    (hR : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x) :
    ¬ (∀ x : List Bool, x.length = 6 → QValue x = true → (run gs x).getD q false = true) := by
  intro hdom
  have hlower := R_cone_lower gs hg o ho hR
  have hupper := coneGates_card_le 6 gs o ho
  have hthree : (coneGates 6 gs o).card = 3 := by omega
  have hfull := coneGates_eq_range 6 gs o ho (by omega)
  obtain ⟨u, v, hu, hv, hw⟩ := R_minimum_wiring gs hg o ho hR hthree
  have hvals := R_wiring_values gs o u v ho hu hv hw
  by_cases hqin : q < 6
  · by_cases hq3 : q = 3
    · subst q
      have h := hdom [false, true, false, false, true, false] rfl rfl
      rw [run_input _ _ _ (by simp)] at h
      contradiction
    · let x := setInput 6 {3}
      have hx : x.length = 6 := by simp [x, setInput]
      have hQ : QValue x = true := by
        unfold QValue
        rw [getD_setInput 6 {3} 3 (by omega)]
        simp
      have h := hdom x hx hQ
      rw [run_input gs x q (by omega), getD_setInput 6 {3} q hqin] at h
      simpa [hq3] using h
  · have hqA : q ∈ coneGates 6 gs o := by
      rw [hfull]
      exact Finset.mem_Ico.mpr ⟨by omega, hq⟩
    rw [R_wiring_gate_set gs o u v ho hu hv hw] at hqA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    let x : List Bool := [false, false, false, true, false, false]
    have h := hdom x rfl rfl
    have he := hvals x rfl
    rcases hqA with rfl | rfl | rfl
    · rw [he.1] at h
      contradiction
    · rw [he.2.1] at h
      contradiction
    · rw [he.2.2] at h
      contradiction

lemma singleton_positive_shape {n : ℕ} (φ : DMFormula n) (i : Fin n)
    (hp : Positive φ) (ht : (formulaInputs φ).card = φ.leaves)
    (hi : formulaInputs φ = {i.val}) : φ = .lit i true := by
  have hl : φ.leaves = 1 := by simpa only [hi, Finset.card_singleton] using ht.symm
  obtain ⟨j, heq⟩ := one_leaf_positive φ hp hl
  have hj : j.val ∈ ({i.val} : Finset ℕ) := by rw [← hi, heq]; simp [formulaInputs]
  have hji : j = i := Fin.ext (Finset.mem_singleton.mp hj)
  simpa only [hji] using heq

lemma pair_zero_or_shape {n : ℕ} (φ : DMFormula n) (i j : Fin n) (hij : i ≠ j)
    (hp : Positive φ) (hz : orNodes φ = 0)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hi : formulaInputs φ = {i.val, j.val}) : AndJoin φ (.lit i true) (.lit j true) := by
  have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hl : φ.leaves = 2 := by simpa [hi, hijv] using ht.symm
  obtain ⟨r, s, heq⟩ := two_leaf_zero_or φ hp hz hl
  have hr : r.val ∈ ({i.val, j.val} : Finset ℕ) := by rw [← hi, heq]; simp [formulaInputs]
  have hs : s.val ∈ ({i.val, j.val} : Finset ℕ) := by rw [← hi, heq]; simp [formulaInputs]
  have hrs : r.val ≠ s.val := by
    intro hrs
    have h := ht
    simp [heq, formulaInputs, DMFormula.leaves, hrs] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
  rcases hr with hri | hrj
  · rcases hs with hsi | hsj
    · exact False.elim (hrs (hri.trans hsi.symm))
    · have hri' : r = i := Fin.ext hri
      have hsj' : s = j := Fin.ext hsj
      exact Or.inl (by simpa only [hri', hsj'] using heq)
  · rcases hs with hsi | hsj
    · have hrj' : r = j := Fin.ext hrj
      have hsi' : s = i := Fin.ext hsi
      exact Or.inr (by simpa only [hrj', hsi'] using heq)
    · exact False.elim (hrs (hrj.trans hsj.symm))

def OrJoin {n : ℕ} (φ ψ χ : DMFormula n) : Prop := φ = .or ψ χ ∨ φ = .or χ ψ

lemma follows_orJoin (gs : List Gate) (w : ℕ) (φ ψ χ : DMFormula 6)
    (hf : Follows gs w φ) (hj : OrJoin φ ψ χ) :
    ∃ u v : ℕ, BinaryAt gs w .or u v ∧ Follows gs u ψ ∧ Follows gs v χ := by
  rcases hj with rfl | rfl
  · obtain ⟨g, u, v, hw, hg, hin, hop, hu, hv, hψ, hχ⟩ := hf
    exact ⟨u, v, ⟨hw, hu, hv, g, hg, hop, Or.inl hin⟩, hψ, hχ⟩
  · obtain ⟨g, u, v, hw, hg, hin, hop, hu, hv, hχ, hψ⟩ := hf
    exact ⟨v, u, ⟨hw, hv, hu, g, hg, hop, Or.inr hin⟩, hψ, hχ⟩

lemma P_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = PValue x) :
    ({1, 3, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h1 := essential_of_set 6 gs o 1 PValue hf
    [false, false, false, false, false, true] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 PValue hf
    [false, false, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 PValue hf
    [false, true, false, false, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma P_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = PValue x) :
    2 ≤ (coneGates 6 gs o).card := by
  have hcard : 3 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (P_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma P_minimum_formula (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = PValue x)
    (htwo : (coneGates 6 gs o).card = 2) :
    ∃ φ : DMFormula 6, Positive φ ∧ formulaInputs φ = {1, 3, 5} ∧
      φ.leaves = 3 ∧ Follows gs o φ ∧
      ∀ x : List Bool, x.length = 6 →
        φ.eval (fun i => x.getD i.val false) = PValue x := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {1, 3, 5} (P_inputs_subset gs o ho hf) (by simp [htwo])
  refine ⟨φ, hp, hi, by simpa using hl, hw, ?_⟩
  intro x hx
  exact (he x hx).trans (hf x hx)

lemma P_setInput (s : Finset ℕ) :
    PValue (setInput 6 s) = true ↔
      ({3} : Finset ℕ) ⊆ s ∨ ({1, 5} : Finset ℕ) ⊆ s := by
  unfold PValue
  rw [getD_setInput 6 s 3 (by omega), getD_setInput 6 s 1 (by omega),
    getD_setInput 6 s 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]

lemma P_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = PValue x) :
    formulaTerms φ = ({{3}, {1, 5}} : Finset (Finset ℕ)) := by
  apply formulaTerms_of_semantics φ hp ht PValue hf
  · intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl
    · rcases ht with rfl | rfl
      · rfl
      · have h := hst (show 3 ∈ ({3} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl
      · have h := hst (show 1 ∈ ({1, 5} : Finset ℕ) by simp)
        simp at h
      · rfl
  · intro s
    rw [P_setInput]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨{3}, Or.inl rfl, h⟩
      · exact ⟨{1, 5}, Or.inr rfl, h⟩
    · rintro ⟨t, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h

lemma P_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {1, 3, 5}) (hl : φ.leaves = 3)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = PValue x) :
    ∃ χ : DMFormula 6, AndJoin χ (.lit 1 true) (.lit 5 true) ∧
      OrJoin φ (.lit 3 true) χ := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  have hterms := P_formulaTerms φ hp ht hf
  have hne : ({3} : Finset ℕ) ≠ {1, 5} := by
    intro heq
    have h : 3 ∈ ({1, 5} : Finset ℕ) := by rw [← heq]; simp
    simp at h
  have hor := formula_one_or_of_two_terms φ ht (by rw [hterms] <;> simp [hne])
  obtain ⟨C, p, q, hoc, hp0, hq0, hC, hin, hterms'⟩ := one_or_core φ ht hor
  have hpos : Positive (.or p q) := occurs_positive _ φ hp hoc
  have htc := occurs_tight (.or p q) φ ht hoc
  obtain ⟨htp, htq, hdis⟩ := formula_tight_pair p q htc
  obtain ⟨hc, hpq⟩ := pair_core_recovery C (formulaInputs p) (formulaInputs q)
    {3} {1, 5} hC hdis hne (hterms'.symm.trans hterms)
  have hc' : C = ∅ := by
    rw [hc]
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    omega
  rw [hc', Finset.sdiff_empty, Finset.sdiff_empty] at hpq
  have hcoreinputs : formulaInputs (.or p q) = formulaInputs φ := by
    simpa only [hc', Finset.empty_union, formulaInputs] using hin.symm
  have hcoreeq : .or p q = φ := occurs_eq_of_leaves (.or p q) φ hoc
    (by rw [← htc, hcoreinputs, ht])
  rcases hpq with ⟨hip, hiq⟩ | ⟨hip, hiq⟩
  · have hp' := singleton_positive_shape p (3 : Fin 6) hpos.1 htp hip
    have hq' := pair_zero_or_shape q (1 : Fin 6) 5 (by simp) hpos.2 hq0 htq hiq
    exact ⟨q, hq', Or.inl (by rw [← hcoreeq, hp'])⟩
  · have hq' := singleton_positive_shape q (3 : Fin 6) hpos.2 htq hiq
    have hp' := pair_zero_or_shape p (1 : Fin 6) 5 (by simp) hpos.1 hp0 htp hip
    exact ⟨p, hp', Or.inr (by rw [← hcoreeq, hq'])⟩

lemma P_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = PValue x)
    (htwo : (coneGates 6 gs o).card = 2) :
    ∃ u : ℕ, BinaryAt gs u .and 1 5 ∧ BinaryAt gs o .or 3 u := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := P_minimum_formula gs hg o ho hf htwo
  obtain ⟨χ, hχ, hj⟩ := P_formula_shape φ hp hi hl he
  obtain ⟨d, u, ho', hd, hu⟩ := follows_orJoin gs o φ (.lit 3 true) χ hw hj
  have hd' : d = 3 := hd.1
  obtain ⟨b, f, hu', hb, hf'⟩ := follows_andJoin gs u χ (.lit 1 true) (.lit 5 true) hu hχ
  have hb' : b = 1 := hb.1
  have hf'' : f = 5 := hf'.1
  exact ⟨u, by simpa only [hb', hf''] using hu', by simpa only [hd'] using ho'⟩

lemma P_wiring_cone (gs : List Gate) (o u : ℕ)
    (hu : BinaryAt gs u .and 1 5) (hw : BinaryAt gs o .or 3 u) (z : ℕ) :
    z ∈ Cone 6 gs o ↔ z = o ∨ z = u ∨ z = 1 ∨ z = 3 ∨ z = 5 := by
  rw [binaryAt_cone_iff gs o .or 3 u hw z, binaryAt_cone_iff gs u .and 1 5 hu z,
    cone_input_eq 6 gs 1 (by omega), cone_input_eq 6 gs 3 (by omega),
    cone_input_eq 6 gs 5 (by omega)]
  simp only [Set.mem_singleton_iff]
  tauto

lemma P_wiring_gate_set (gs : List Gate) (o u : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hw : BinaryAt gs o .or 3 u) :
    coneGates 6 gs o = {u, o} := by
  have hun := hu.1
  have hon := hw.1
  ext z
  rw [mem_coneGates 6 gs o z ho, P_wiring_cone gs o u hu hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma P_wiring_value (gs : List Gate) (o u : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hw : BinaryAt gs o .or 3 u)
    (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD u false = (x.getD 1 false && x.getD 5 false) := by
  have he := binaryAt_run gs u .and 1 5 hu (hw.2.2.1.trans ho) (Or.inl rfl) x hx
  simpa [-List.getD_eq_getElem?_getD, GateOp.eval, run_input gs x 1 (by omega), run_input gs x 5 (by omega)] using he

lemma P_two_extension_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hP : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = PValue x)
    (hR : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = RValue x)
    (htwo : (coneGates 6 gs o).card = 2) : 5 ≤ gs.length := by
  obtain ⟨u, hu, hw⟩ := P_minimum_wiring gs hg o ho hP htwo
  let A := coneGates 6 gs o
  let B := stopBoundary 6 gs A q
  have hA : A = {u, o} := P_wiring_gate_set gs o u ho hu hw
  have he := P_wiring_value gs o u ho hu hw
  have hit (k : ℕ) (x : List Bool) (D : Finset ℕ)
      (hx : x.length = 6) (h0 : RValue x = false) (h1 : RValue (x.set k true) = true)
      (hU : u ∈ D ∨ (x.getD 1 false && x.getD 5 false) =
        ((x.set k true).getD 1 false && (x.set k true).getD 5 false))
      (hO : o ∈ D ∨ PValue x = PValue (x.set k true)) :
      ∃ w ∈ B, w ∈ insert k D := by
    apply stop_hit_of_set 6 gs A q k hq RValue hR x hx h0 h1 D
    intro w hwA hwD
    have hy : (x.set k true).length = 6 := by simp [hx]
    rw [hA] at hwA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl
    · exact (he x hx).trans ((hU.resolve_left hwD).trans (he _ hy).symm)
    · exact (hP x hx).trans ((hO.resolve_left hwD).trans (hP _ hy).symm)
  obtain ⟨b, hb, hb'⟩ := hit 1 [false, false, false, false, true, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl)
  obtain ⟨e, heB, he'⟩ := hit 4 [false, true, false, false, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl)
  obtain ⟨d, hd, hd'⟩ := hit 3 [false, true, false, false, false, true] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl)
  obtain ⟨f, hf, hf'⟩ := hit 5 [false, true, false, true, false, false] {u}
    rfl rfl rfl (Or.inl (by simp)) (Or.inr rfl)
  have hb1 : b = 1 := by simpa using hb'
  have he4 : e = 4 := by simpa using he'
  have hd3 : d = 3 := by simpa using hd'
  have hf5 : f = 5 ∨ f = u := by simpa using hf'
  have hun := hu.1
  have hfixed : ({1, 3, 4, f} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa only [hb1] using hb
    · simpa only [hd3] using hd
    · simpa only [he4] using heB
    · exact hf
  have hcard : 4 ≤ B.card := by
    have hf1 : (1 : ℕ) ≠ f := by omega
    have hf3 : (3 : ℕ) ≠ f := by omega
    have hf4 : (4 : ℕ) ≠ f := by omega
    simpa [hf1, hf3, hf4] using Finset.card_le_card hfixed
  have hupper := stop_boundary_total_bound 6 gs hg A (coneGates_subset_range 6 gs o ho) q hq
  change B.card + (coneGates 6 gs o).card ≤ gs.length + 1 at hupper
  omega

lemma output_gate_of_cone_positive (n : ℕ) (gs : List Gate) (o : ℕ)
    (ho : o < n + gs.length) (hpos : 0 < (coneGates n gs o).card) : n ≤ o := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwc, hwn⟩ := (mem_coneGates n gs o w ho).mp hw
  exact hwn.trans (cone_le_root n gs o w hwc)

lemma proper_cone_gate_bound (n : ℕ) (gs : List Gate) (o q : ℕ)
    (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o) :
    (coneGates n gs q).card + 1 ≤ gs.length := by
  have hq : q < n + gs.length := hqo.trans ho
  have hnot : o ∉ coneGates n gs q := by
    intro h
    have hle := cone_le_root n gs q o ((mem_coneGates n gs q o hq).mp h).1
    omega
  have hsub : insert o (coneGates n gs q) ⊆ Finset.Ico n (n + gs.length) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_Ico.mpr ⟨hon, ho⟩
    · exact coneGates_subset_range n gs q hq hw
  have hc := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem hnot] using hc

lemma one_outside_parent (n : ℕ) (gs : List Gate) (o q : ℕ)
    (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (hqc : q ∈ Cone n gs o)
    (hcount : (coneGates n gs q).card + 1 = gs.length) :
    ∃ g : Gate, gs[o - n]? = some g ∧ q ∈ g.inputs := by
  have hq : q < n + gs.length := hqo.trans ho
  have hnot : o ∉ coneGates n gs q := by
    intro h
    have hle := cone_le_root n gs q o ((mem_coneGates n gs q o hq).mp h).1
    omega
  have hsub : insert o (coneGates n gs q) ⊆ Finset.Ico n (n + gs.length) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_Ico.mpr ⟨hon, ho⟩
    · exact coneGates_subset_range n gs q hq hw
  have hfull : insert o (coneGates n gs q) = Finset.Ico n (n + gs.length) := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hc : (Finset.Ico n (n + gs.length)).card = gs.length := by simp
    rw [hc, Finset.card_insert_of_notMem hnot]
    omega
  obtain ⟨w, hwc, hwn, g, hg, hqg, hqw⟩ :=
    cone_predecessor n gs o q hqc (by omega)
  have hwr : w ∈ Finset.Ico n (n + gs.length) :=
    Finset.mem_Ico.mpr ⟨hwn, cone_bounded n gs o ho w hwc⟩
  rw [← hfull, Finset.mem_insert] at hwr
  rcases hwr with rfl | hw
  · exact ⟨g, hg, hqg⟩
  · have hle := cone_le_root n gs q w ((mem_coneGates n gs q w hq).mp hw).1
    omega

lemma direct_input_comparable (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o q : ℕ) (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (g : Gate) (hlookup : gs[o - n]? = some g) (hqg : q ∈ g.inputs) :
    (∀ x : List Bool, x.length = n →
      (run gs x).getD o false = true → (run gs x).getD q false = true) ∨
    (∀ x : List Bool, x.length = n →
      (run gs x).getD q false = true → (run gs x).getD o false = true) := by
  have hj : o - n < gs.length := by omega
  have hget : gs[o - n] = g := by
    rw [List.getElem?_eq_getElem hj] at hlookup
    exact Option.some.inj hlookup
  have hmono := hg g (List.mem_of_getElem? hlookup)
  have he (x : List Bool) (hx : x.length = n) :
      (run gs x).getD o false =
        g.op.eval (g.inputs.map fun i => if i < o then (run gs x).getD i false else false) := by
    have h := run_gate gs x (o - n) hj
    rw [hx, show n + (o - n) = o by omega, hget] at h
    exact h
  rcases hmono.1 with hop | hop
  · left
    intro x hx h
    rw [he x hx] at h
    simp only [hop, GateOp.eval, List.all_map, List.all_eq_true,
      Function.comp_apply, id_eq] at h
    simpa only [if_pos hqo] using h q hqg
  · right
    intro x hx h
    rw [he x hx]
    simp only [hop, GateOp.eval, List.any_map, List.any_eq_true,
      Function.comp_apply, id_eq]
    exact ⟨q, hqg, by simpa only [if_pos hqo] using h⟩

lemma RP_joint_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hR : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x)
    (hP : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = PValue x) :
    5 ≤ gs.length := by
  by_contra hsmall
  have hsize : gs.length ≤ 4 := by omega
  have hRl := R_cone_lower gs hg o ho hR
  have hRu := coneGates_card_le 6 gs o ho
  have hPl := P_cone_lower gs hg q hq hP
  by_cases hthree : (coneGates 6 gs o).card = 3
  · have h := R_three_extension_lower gs hg o q ho hq hR PValue (Or.inl rfl) hP hthree
    omega
  · have hfour : (coneGates 6 gs o).card = 4 := by omega
    have hlen : gs.length = 4 := by omega
    have hfull := coneGates_eq_range 6 gs o ho (by omega)
    have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
    have hqn := output_gate_of_cone_positive 6 gs q hq (by omega)
    have hqc : q ∈ Cone 6 gs o := by
      apply ((mem_coneGates 6 gs o q ho).mp ?_).1
      rw [hfull]
      exact Finset.mem_Ico.mpr ⟨hqn, hq⟩
    have hne : q ≠ o := by
      intro heq
      have hr := hR [false, true, false, false, true, false] rfl
      have hp := hP [false, true, false, false, true, false] rfl
      rw [heq, hr] at hp
      contradiction
    have hqo : q < o := by
      have hle := cone_le_root 6 gs o q hqc
      omega
    have hPu := proper_cone_gate_bound 6 gs o q ho hon hqo
    by_cases htwo : (coneGates 6 gs q).card = 2
    · have h := P_two_extension_lower gs hg q o hq ho hP hR htwo
      omega
    · have hthreeP : (coneGates 6 gs q).card = 3 := by omega
      obtain ⟨g, hg', hqg⟩ := one_outside_parent 6 gs o q ho hon hqo hqc (by omega)
      rcases direct_input_comparable 6 gs hg o q ho hon hqo g hg' hqg with h | h
      · have ht : (run gs [false, true, false, false, true, false]).getD o false = true :=
          hR _ rfl
        have hf : (run gs [false, true, false, false, true, false]).getD q false = false :=
          hP _ rfl
        have hb := h _ rfl ht
        rw [hf] at hb
        contradiction
      · have ht : (run gs [false, false, false, true, false, false]).getD q false = true :=
          hP _ rfl
        have hf : (run gs [false, false, false, true, false, false]).getD o false = false :=
          hR _ rfl
        have hb := h _ rfl ht
        rw [hf] at hb
        contradiction

def formulaDualMap {n m : ℕ} (σ : Fin n → Fin m) : DMFormula n → DMFormula m
  | .lit i b => .lit (σ i) b
  | .and φ ψ => .or (formulaDualMap σ φ) (formulaDualMap σ ψ)
  | .or φ ψ => .and (formulaDualMap σ φ) (formulaDualMap σ ψ)

lemma formulaDualMap_positive {n m : ℕ} (σ : Fin n → Fin m)
    (φ : DMFormula n) (hp : Positive φ) : Positive (formulaDualMap σ φ) := by
  revert hp
  induction φ with
  | lit i b => intro hp; exact hp
  | and φ ψ ihφ ihψ => intro hp; exact ⟨ihφ hp.1, ihψ hp.2⟩
  | or φ ψ ihφ ihψ => intro hp; exact ⟨ihφ hp.1, ihψ hp.2⟩

lemma formulaDualMap_leaves {n m : ℕ} (σ : Fin n → Fin m) (φ : DMFormula n) :
    (formulaDualMap σ φ).leaves = φ.leaves := by
  induction φ with
  | lit i b => rfl
  | and φ ψ ihφ ihψ => exact congrArg₂ Nat.add ihφ ihψ
  | or φ ψ ihφ ihψ => exact congrArg₂ Nat.add ihφ ihψ

lemma formulaDualMap_inputs {n m : ℕ} (σ : Fin n → Fin m) (s : ℕ → ℕ)
    (hs : ∀ i : Fin n, (σ i).val = s i.val) (φ : DMFormula n) :
    formulaInputs (formulaDualMap σ φ) = (formulaInputs φ).image s := by
  induction φ with
  | lit i b => simp [formulaDualMap, formulaInputs, hs]
  | and φ ψ ihφ ihψ =>
      simp only [formulaDualMap, formulaInputs, ihφ, ihψ, Finset.image_union]
  | or φ ψ ihφ ihψ =>
      simp only [formulaDualMap, formulaInputs, ihφ, ihψ, Finset.image_union]

lemma formulaDualMap_inverse {n m : ℕ} (σ : Fin n → Fin m) (τ : Fin m → Fin n)
    (hτσ : ∀ i, τ (σ i) = i) (φ : DMFormula n) :
    formulaDualMap τ (formulaDualMap σ φ) = φ := by
  induction φ with
  | lit i b => simp only [formulaDualMap, hτσ]
  | and φ ψ ihφ ihψ => simp only [formulaDualMap, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [formulaDualMap, ihφ, ihψ]

lemma formulaDualMap_eval {n m : ℕ} (σ : Fin n → Fin m) (φ : DMFormula n)
    (hp : Positive φ) (x : Fin m → Bool) :
    (formulaDualMap σ φ).eval x = !(φ.eval (fun i => !(x (σ i)))) := by
  revert hp
  induction φ with
  | lit i b =>
      intro hp
      have hb : b = true := hp
      simp [formulaDualMap, DMFormula.eval, hb]
  | and φ ψ ihφ ihψ =>
      intro hp
      simp only [formulaDualMap, DMFormula.eval, ihφ hp.1, ihψ hp.2, Bool.not_and]
  | or φ ψ ihφ ihψ =>
      intro hp
      simp only [formulaDualMap, DMFormula.eval, ihφ hp.1, ihψ hp.2, Bool.not_or]

def qLabel (i : ℕ) : ℕ := if i = 1 then 4 else if i = 3 then 1 else if i = 4 then 3 else i

def qUnlabel (i : ℕ) : ℕ := if i = 4 then 1 else if i = 1 then 3 else if i = 3 then 4 else i

lemma qLabel_lt (i : Fin 6) : qLabel i.val < 6 := by
  unfold qLabel
  split_ifs <;> omega

lemma qUnlabel_lt (i : Fin 6) : qUnlabel i.val < 6 := by
  unfold qUnlabel
  split_ifs <;> omega

def qRename (i : Fin 6) : Fin 6 := ⟨qLabel i.val, qLabel_lt i⟩

def qUnrename (i : Fin 6) : Fin 6 := ⟨qUnlabel i.val, qUnlabel_lt i⟩

lemma qUnrename_rename (i : Fin 6) : qUnrename (qRename i) = i := by
  apply Fin.ext
  change qUnlabel (qLabel i.val) = i.val
  by_cases h1 : i.val = 1
  · simp [qLabel, qUnlabel, h1]
  by_cases h3 : i.val = 3
  · simp [qLabel, qUnlabel, h3]
  by_cases h4 : i.val = 4
  · simp [qLabel, qUnlabel, h4]
  simp [qLabel, qUnlabel, h1, h3, h4]

lemma Q_dual_semantics (φ : DMFormula 6) (hp : Positive φ)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = QValue x)
    (x : List Bool) (hx : x.length = 6) :
    (formulaDualMap qRename φ).eval (fun i => x.getD i.val false) = RValue x := by
  let y : List Bool := List.ofFn (fun i : Fin 6 => !(x.getD (qLabel i.val) false))
  have hy : y.length = 6 := by simp [y]
  have hget (i : Fin 6) : y.getD i.val false = !(x.getD (qLabel i.val) false) := by
    exact getD_ofFn_at _ i.val i.isLt
  have harg : (fun i : Fin 6 => y.getD i.val false) =
      (fun i : Fin 6 => !(x.getD (qRename i).val false)) := by
    funext i
    exact hget i
  rw [formulaDualMap_eval qRename φ hp, ← harg, hf y hy]
  unfold QValue RValue
  have hget' (i : ℕ) (hi : i < 6) : y.getD i false = !(x.getD (qLabel i) false) :=
    hget ⟨i, hi⟩
  rw [hget' 3 (by decide), hget' 1 (by decide), hget' 4 (by decide), hget' 5 (by decide)]
  simp [qLabel, Bool.not_or, Bool.not_and]

lemma dual_DFShape (φ : DMFormula 6) (h : DFShape φ) :
    OrJoin (formulaDualMap qUnrename φ) (.lit 4 true) (.lit 5 true) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma dual_VShape (φ : DMFormula 6) (h : VShape φ) :
    ∃ t : DMFormula 6, OrJoin t (.lit 4 true) (.lit 5 true) ∧
      AndJoin (formulaDualMap qUnrename φ) (.lit 1 true) t := by
  obtain ⟨p, q, rfl, h⟩ := h
  rcases h with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
  · exact ⟨formulaDualMap qUnrename q, dual_DFShape q hq, Or.inl rfl⟩
  · exact ⟨formulaDualMap qUnrename p, dual_DFShape p hp, Or.inr rfl⟩

lemma Q_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {1, 3, 4, 5}) (hl : φ.leaves = 4)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = QValue x) :
    ∃ t u : DMFormula 6, OrJoin t (.lit 4 true) (.lit 5 true) ∧
      AndJoin u (.lit 1 true) t ∧ OrJoin φ (.lit 3 true) u := by
  have hdi : formulaInputs (formulaDualMap qRename φ) = {1, 3, 4, 5} := by
    rw [formulaDualMap_inputs qRename qLabel (fun _ => rfl), hi]
    ext i
    simp only [Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    change (i = 4 ∨ i = 1 ∨ i = 3 ∨ i = 5) ↔ (i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5)
    tauto
  obtain ⟨χ, hχ, hj⟩ := R_formula_shape (formulaDualMap qRename φ)
    (formulaDualMap_positive qRename φ hp) hdi
    ((formulaDualMap_leaves qRename φ).trans hl) (Q_dual_semantics φ hp hf)
  obtain ⟨t, ht, hu⟩ := dual_VShape χ hχ
  refine ⟨t, formulaDualMap qUnrename χ, ht, hu, ?_⟩
  rcases hj with hj | hj
  · left
    have he := congrArg (formulaDualMap qUnrename) hj
    rw [formulaDualMap_inverse qRename qUnrename qUnrename_rename] at he
    exact he
  · right
    have he := congrArg (formulaDualMap qUnrename) hj
    rw [formulaDualMap_inverse qRename qUnrename qUnrename_rename] at he
    exact he

lemma Q_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = QValue x) :
    ({1, 3, 4, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h1 := essential_of_set 6 gs o 1 QValue hf
    [false, false, false, false, true, false] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 QValue hf
    [false, false, false, false, false, false] rfl rfl rfl
  have h4 := essential_of_set 6 gs o 4 QValue hf
    [false, true, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 QValue hf
    [false, true, false, false, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 4 ho).mpr ⟨h4, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma Q_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = QValue x) :
    3 ≤ (coneGates 6 gs o).card := by
  have hcard : 4 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (Q_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma Q_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = QValue x)
    (hthree : (coneGates 6 gs o).card = 3) :
    ∃ t u : ℕ, BinaryAt gs t .or 4 5 ∧ BinaryAt gs u .and 1 t ∧
      BinaryAt gs o .or 3 u := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {1, 3, 4, 5} (Q_inputs_subset gs o ho hf) (by simp [hthree])
  obtain ⟨τ, υ, ht, hu, hj⟩ := Q_formula_shape φ hp hi (by simpa using hl)
    (fun x hx => (he x hx).trans (hf x hx))
  obtain ⟨d, u, ho', hd, hυ⟩ := follows_orJoin gs o φ (.lit 3 true) υ hw hj
  obtain ⟨b, t, hu', hb, hτ⟩ := follows_andJoin gs u υ (.lit 1 true) τ hυ hu
  obtain ⟨e, f, ht', he', hf'⟩ := follows_orJoin gs t τ (.lit 4 true) (.lit 5 true) hτ ht
  have hd' : d = 3 := hd.1
  have hb' : b = 1 := hb.1
  have he'' : e = 4 := he'.1
  have hf'' : f = 5 := hf'.1
  exact ⟨t, u, by simpa only [he'', hf''] using ht',
    by simpa only [hb'] using hu', by simpa only [hd'] using ho'⟩

lemma Q_wiring_cone (gs : List Gate) (o t u : ℕ)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hw : BinaryAt gs o .or 3 u) (z : ℕ) :
    z ∈ Cone 6 gs o ↔
      z = o ∨ z = u ∨ z = t ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  rw [binaryAt_cone_iff gs o .or 3 u hw z,
    binaryAt_cone_iff gs u .and 1 t hu z,
    binaryAt_cone_iff gs t .or 4 5 ht z,
    cone_input_eq 6 gs 1 (by omega), cone_input_eq 6 gs 3 (by omega),
    cone_input_eq 6 gs 4 (by omega), cone_input_eq 6 gs 5 (by omega)]
  simp only [Set.mem_singleton_iff]
  tauto

lemma Q_wiring_gate_set (gs : List Gate) (o t u : ℕ) (ho : o < 6 + gs.length)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hw : BinaryAt gs o .or 3 u) : coneGates 6 gs o = {t, u, o} := by
  have htn := ht.1
  have hun := hu.1
  have hon := hw.1
  ext z
  rw [mem_coneGates 6 gs o z ho, Q_wiring_cone gs o t u ht hu hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma Q_wiring_values (gs : List Gate) (o t u : ℕ) (ho : o < 6 + gs.length)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hw : BinaryAt gs o .or 3 u) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD t false = (x.getD 4 false || x.getD 5 false) ∧
    (run gs x).getD u false = (x.getD 1 false && (x.getD 4 false || x.getD 5 false)) ∧
    (run gs x).getD o false = QValue x := by
  have htb : t < 6 + gs.length := hu.2.2.1.trans (hw.2.2.1.trans ho)
  have hub : u < 6 + gs.length := hw.2.2.1.trans ho
  have heT := binaryAt_run gs t .or 4 5 ht htb (Or.inr rfl) x hx
  have hT : (run gs x).getD t false = (x.getD 4 false || x.getD 5 false) := by
    simpa [-List.getD_eq_getElem?_getD, GateOp.eval, run_input gs x 4 (by omega), run_input gs x 5 (by omega)] using heT
  have heU := binaryAt_run gs u .and 1 t hu hub (Or.inl rfl) x hx
  have hU : (run gs x).getD u false = (x.getD 1 false && (x.getD 4 false || x.getD 5 false)) := by
    simpa [-List.getD_eq_getElem?_getD, GateOp.eval, run_input gs x 1 (by omega), hT] using heU
  refine ⟨hT, hU, ?_⟩
  have heQ := binaryAt_run gs o .or 3 u hw ho (Or.inr rfl) x hx
  simpa [-List.getD_eq_getElem?_getD, QValue, GateOp.eval, run_input gs x 3 (by omega), hU] using heQ

lemma Q_setInput (s : Finset ℕ) :
    QValue (setInput 6 s) = true ↔ 3 ∈ s ∨ (1 ∈ s ∧ (4 ∈ s ∨ 5 ∈ s)) := by
  unfold QValue
  rw [getD_setInput 6 s 3 (by omega), getD_setInput 6 s 1 (by omega),
    getD_setInput 6 s 4 (by omega), getD_setInput 6 s 5 (by omega)]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma direct_input_forces_and (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o q : ℕ) (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (g : Gate) (hlookup : gs[o - n]? = some g) (hqg : q ∈ g.inputs)
    (x : List Bool) (hx : x.length = n)
    (hqtrue : (run gs x).getD q false = true)
    (hofalse : (run gs x).getD o false = false) : g.op = .and := by
  rcases (hg g (List.mem_of_getElem? hlookup)).1 with hop | hop
  · exact hop
  · have hj : o - n < gs.length := by omega
    have hget : gs[o - n] = g :=
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hlookup)
    have he := run_gate gs x (o - n) hj
    rw [hx, show n + (o - n) = o by omega, hget, hofalse] at he
    have ht : g.op.eval
        (g.inputs.map fun i => if i < o then (run gs x).getD i false else false) = true := by
      simp only [hop, GateOp.eval, List.any_map, List.any_eq_true,
        Function.comp_apply, id_eq]
      exact ⟨q, hqg, by simpa only [if_pos hqo] using hqtrue⟩
    rw [ht] at he
    contradiction

lemma direct_and_factor (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o q : ℕ) (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (g : Gate) (hlookup : gs[o - n]? = some g) (hqg : q ∈ g.inputs)
    (hop : g.op = .and) (x₀ : List Bool) (hx₀ : x₀.length = n)
    (ht : (run gs x₀).getD o false = true) :
    ∃ w : ℕ, w < o ∧ ∀ x : List Bool, x.length = n →
      (run gs x).getD o false =
        ((run gs x).getD q false && (run gs x).getD w false) := by
  have hlen := (hg g (List.mem_of_getElem? hlookup)).2
  have hj : o - n < gs.length := by omega
  have hget : gs[o - n] = g :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hlookup)
  have he (x : List Bool) (hx : x.length = n) :
      (run gs x).getD o false =
        g.op.eval (g.inputs.map fun i => if i < o then (run gs x).getD i false else false) := by
    have h := run_gate gs x (o - n) hj
    rw [hx, show n + (o - n) = o by omega, hget] at h
    exact h
  have hpair (w : ℕ) (hp : g.inputs = [q, w] ∨ g.inputs = [w, q]) :
      ∃ w : ℕ, w < o ∧ ∀ x : List Bool, x.length = n →
        (run gs x).getD o false =
          ((run gs x).getD q false && (run gs x).getD w false) := by
    have hv (x : List Bool) (hx : x.length = n) :
        (run gs x).getD o false = ((run gs x).getD q false &&
          (if w < o then (run gs x).getD w false else false)) := by
      rw [he x hx]
      rcases hp with hp | hp <;>
        simp [hp, hop, GateOp.eval, hqo, Bool.and_comm]
    have hw : w < o := by
      by_contra hn
      have h := hv x₀ hx₀
      simp only [ht, if_neg hn, Bool.and_false] at h
      contradiction
    exact ⟨w, hw, fun x hx => by simpa only [if_pos hw] using hv x hx⟩
  cases hlist : g.inputs with
  | nil => simp [hlist] at hqg
  | cons i is =>
      cases his : is with
      | nil =>
          have hi : q = i := by simpa [hlist, his] using hqg
          refine ⟨q, hqo, ?_⟩
          intro x hx
          rw [he x hx]
          simp [hlist, his, ← hi, hop, GateOp.eval, hqo]
      | cons j js =>
          cases hjs : js with
          | nil =>
              have hqi : q = i ∨ q = j := by simpa [hlist, his, hjs] using hqg
              rcases hqi with rfl | rfl
              · exact hpair j (Or.inl (by simp [hlist, his, hjs]))
              · exact hpair i (Or.inr (by simp [hlist, his, hjs]))
          | cons k ks => simp [hlist, his, hjs] at hlen

lemma Q_cone_no_factor_pattern (gs : List Gate) (q t u w : ℕ)
    (hq : q < 6 + gs.length) (ht : BinaryAt gs t .or 4 5)
    (hu : BinaryAt gs u .and 1 t) (hQ : BinaryAt gs q .or 3 u)
    (hw : w < 6 ∨ w ∈ coneGates 6 gs q)
    (hbe : (run gs (setInput 6 {1, 4})).getD w false = true)
    (hbdf : (run gs (setInput 6 {1, 3, 5})).getD w false = true)
    (hbf : (run gs (setInput 6 {1, 5})).getD w false = false) : False := by
  rcases hw with hw | hw
  · have h1 := hbe
    have h2 := hbdf
    rw [run_input gs _ w (by simpa [setInput] using hw), getD_setInput 6 {1, 4} w hw] at h1
    rw [run_input gs _ w (by simpa [setInput] using hw), getD_setInput 6 {1, 3, 5} w hw] at h2
    simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hw1 : w = 1 := by omega
    subst w
    rw [run_input gs _ 1 (by simp [setInput]), getD_setInput 6 {1, 5} 1 (by omega)] at hbf
    simp at hbf
  · rw [Q_wiring_gate_set gs q t u hq ht hu hQ] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hv := Q_wiring_values gs q t u hq ht hu hQ (setInput 6 {1, 5}) (by simp [setInput])
    have ht1 : (run gs (setInput 6 {1, 5})).getD t false = true := by
      rw [hv.1, getD_setInput 6 {1, 5} 4 (by omega), getD_setInput 6 {1, 5} 5 (by omega)]
      simp
    have hu1 : (run gs (setInput 6 {1, 5})).getD u false = true := by
      rw [hv.2.1, getD_setInput 6 {1, 5} 1 (by omega),
        getD_setInput 6 {1, 5} 4 (by omega), getD_setInput 6 {1, 5} 5 (by omega)]
      simp
    have hq1 : (run gs (setInput 6 {1, 5})).getD q false = true := by
      rw [hv.2.2, Q_setInput]
      simp
    rcases hw with rfl | rfl | rfl
    · rw [ht1] at hbf; contradiction
    · rw [hu1] at hbf; contradiction
    · rw [hq1] at hbf; contradiction

lemma RQ_joint_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hR : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = RValue x)
    (hQ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = QValue x) :
    5 ≤ gs.length := by
  by_contra hsmall
  have hsize : gs.length ≤ 4 := by omega
  have hRl := R_cone_lower gs hg o ho hR
  have hRu := coneGates_card_le 6 gs o ho
  have hQl := Q_cone_lower gs hg q hq hQ
  by_cases hthree : (coneGates 6 gs o).card = 3
  · have h := R_three_extension_lower gs hg o q ho hq hR QValue (Or.inr rfl) hQ hthree
    omega
  · have hlen : gs.length = 4 := by omega
    have hfull := coneGates_eq_range 6 gs o ho (by omega)
    have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
    have hqn := output_gate_of_cone_positive 6 gs q hq (by omega)
    have hqc : q ∈ Cone 6 gs o := by
      apply ((mem_coneGates 6 gs o q ho).mp ?_).1
      rw [hfull]
      exact Finset.mem_Ico.mpr ⟨hqn, hq⟩
    have hne : q ≠ o := by
      intro heq
      have hr := hR [false, false, false, true, false, false] rfl
      have hq' := hQ [false, false, false, true, false, false] rfl
      rw [heq, hr] at hq'
      contradiction
    have hqo : q < o := by
      have hle := cone_le_root 6 gs o q hqc
      omega
    have hQu := proper_cone_gate_bound 6 gs o q ho hon hqo
    have hthreeQ : (coneGates 6 gs q).card = 3 := by omega
    obtain ⟨t, u, ht, hu, hqw⟩ := Q_minimum_wiring gs hg q hq hQ hthreeQ
    obtain ⟨g, hg', hqg⟩ := one_outside_parent 6 gs o q ho hon hqo hqc (by omega)
    have hop := direct_input_forces_and 6 gs hg o q ho hon hqo g hg' hqg
      [false, false, false, true, false, false] rfl (hQ _ rfl) (hR _ rfl)
    obtain ⟨w, hwo, hfactor⟩ := direct_and_factor 6 gs hg o q ho hon hqo g hg' hqg hop
      [false, true, false, false, true, false] rfl (hR _ rfl)
    have hw : w < 6 ∨ w ∈ coneGates 6 gs q := by
      by_cases hwn : w < 6
      · exact Or.inl hwn
      right
      rw [Q_wiring_gate_set gs q t u hq ht hu hqw]
      have hcover : insert o (coneGates 6 gs q) = Finset.Ico 6 (6 + gs.length) := by
        have hnot : o ∉ coneGates 6 gs q := by
          intro h
          have hle := cone_le_root 6 gs q o ((mem_coneGates 6 gs q o hq).mp h).1
          omega
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_Ico.mpr ⟨hon, ho⟩
          · exact coneGates_subset_range 6 gs q hq hz
        · simp [Finset.card_insert_of_notMem hnot, hthreeQ, hlen]
      have hwr : w ∈ Finset.Ico 6 (6 + gs.length) := Finset.mem_Ico.mpr ⟨by omega, hwo.trans ho⟩
      rw [← hcover, Finset.mem_insert] at hwr
      have hwc := hwr.resolve_left (by omega)
      simpa only [Q_wiring_gate_set gs q t u hq ht hu hqw] using hwc
    have hvalues (s : Finset ℕ) (hs : QValue (setInput 6 s) = true) :
        (run gs (setInput 6 s)).getD w false = RValue (setInput 6 s) := by
      have he := hfactor (setInput 6 s) (by simp [setInput])
      rw [hR _ (by simp [setInput]), hQ _ (by simp [setInput]), hs, Bool.true_and] at he
      exact he.symm
    apply Q_cone_no_factor_pattern gs q t u w hq ht hu hqw hw
    · rw [hvalues {1, 4} (by rw [Q_setInput]; simp), R_setInput]
      simp
    · rw [hvalues {1, 3, 5} (by rw [Q_setInput]; simp), R_setInput]
      simp
    · rw [hvalues {1, 5} (by rw [Q_setInput]; simp)]
      have hn : RValue (setInput 6 {1, 5}) ≠ true := by intro hv; have hm := (R_setInput _).mp hv; simp at hm
      cases hv : RValue (setInput 6 {1, 5}) with
      | false => rfl
      | true => exact False.elim (hn hv)

lemma getD_set_entry (x : List Bool) (k : ℕ) (b : Bool) (hk : k < x.length) (i : ℕ) :
    (x.set k b).getD i false = if i = k then b else x.getD i false := by
  by_cases hik : i = k
  · subst i
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hk]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hik), if_neg hik]

lemma run_set_true_mono (gs : List Gate) (hg : MonoList gs) (x : List Bool)
    (k : ℕ) (hk : k < x.length) (w : ℕ)
    (ht : (run gs x).getD w false = true) : (run gs (x.set k true)).getD w false = true := by
  apply run_mono gs hg x (x.set k true) (by simp) _ w ht
  intro i hi hv
  rw [getD_set_entry x k true hk]
  split_ifs
  · rfl
  · exact hv

lemma Q_factor_rigidity (V : List Bool → Bool)
    (hmono : ∀ x : List Bool, x.length = 6 → ∀ k < 6,
      V x = true → V (x.set k true) = true)
    (hprod : ∀ x : List Bool, x.length = 6 → (QValue x && V x) = RValue x) :
    ∀ x : List Bool, x.length = 6 → V x = RValue x := by
  intro x hx
  have hback : RValue x = true → V x = true := by
    intro hr
    have h := hprod x hx
    rw [hr] at h
    have hp : QValue x = true ∧ V x = true := by simpa only [Bool.and_eq_true] using h
    exact hp.2
  have hforward : V x = true → RValue x = true := by
    intro hv
    have hb : x.getD 1 false = true := by
      cases hb : x.getD 1 false with
      | true => rfl
      | false =>
          have h := hprod (x.set 3 true) (by simp [hx])
          have hv' := hmono x hx 3 (by omega) hv
          have hQ : QValue (x.set 3 true) = true := by
            simp [-List.getD_eq_getElem?_getD, QValue, getD_set_entry x 3 true (by omega)]
          have hR : RValue (x.set 3 true) = false := by
            simp [-List.getD_eq_getElem?_getD, RValue, getD_set_entry x 3 true (by omega), hb]
          rw [hQ, hv', hR] at h
          contradiction
    cases he : x.getD 4 false with
    | true => simp [-List.getD_eq_getElem?_getD, RValue, hb, he]
    | false =>
        have hd : x.getD 3 false = true := by
          cases hd : x.getD 3 false with
          | true => rfl
          | false =>
              have h := hprod (x.set 5 true) (by simp [hx])
              have hv' := hmono x hx 5 (by omega) hv
              have hQ : QValue (x.set 5 true) = true := by
                simp [-List.getD_eq_getElem?_getD, QValue, getD_set_entry x 5 true (by omega), hb]
              have hR : RValue (x.set 5 true) = false := by
                simp [-List.getD_eq_getElem?_getD, RValue, getD_set_entry x 5 true (by omega), he, hd]
              rw [hQ, hv', hR] at h
              contradiction
        have hf : x.getD 5 false = true := by
          cases hf : x.getD 5 false with
          | true => rfl
          | false =>
              have h := hprod (x.set 3 true) (by simp [hx])
              have hv' := hmono x hx 3 (by omega) hv
              have hQ : QValue (x.set 3 true) = true := by
                simp [-List.getD_eq_getElem?_getD, QValue, getD_set_entry x 3 true (by omega)]
              have hR : RValue (x.set 3 true) = false := by
                simp [-List.getD_eq_getElem?_getD, RValue, getD_set_entry x 3 true (by omega), he, hf]
              rw [hQ, hv', hR] at h
              contradiction
        simp [-List.getD_eq_getElem?_getD, RValue, hb, he, hd, hf]
  cases hv : V x with
  | false =>
      cases hr : RValue x with
      | false => rfl
      | true => have h := hback hr; rw [hv] at h; contradiction
  | true => exact (hforward hv).symm

lemma H_restrict_a (x : List Bool) (hx : x.length = 6) : H (x.set 0 true) = RValue x := by
  simp [-List.getD_eq_getElem?_getD, H, RValue, getD_set_entry x 0 true (by omega)]

lemma K_restrict_a (x : List Bool) (hx : x.length = 6) : K (x.set 0 true) = PValue x := by
  simp [-List.getD_eq_getElem?_getD, K, PValue, getD_set_entry x 0 true (by omega)]

lemma J_restrict_a (x : List Bool) (hx : x.length = 6) : J (x.set 0 true) = QValue x := by
  simp [-List.getD_eq_getElem?_getD, J, QValue, getD_set_entry x 0 true (by omega)]

lemma R_nonconstant : ∃ x y : List Bool,
    x.length = 6 ∧ y.length = 6 ∧ RValue x ≠ RValue y := by
  exact ⟨[false, false, false, false, false, false],
    [false, true, false, false, true, false], rfl, rfl, by simp [RValue]⟩

lemma P_nonconstant : ∃ x y : List Bool,
    x.length = 6 ∧ y.length = 6 ∧ PValue x ≠ PValue y := by
  exact ⟨[false, false, false, false, false, false],
    [false, false, false, true, false, false], rfl, rfl, by simp [PValue]⟩

lemma Q_nonconstant : ∃ x y : List Bool,
    x.length = 6 ∧ y.length = 6 ∧ QValue x ≠ QValue y := by
  exact ⟨[false, false, false, false, false, false],
    [false, false, false, true, false, false], rfl, rfl, by simp [QValue]⟩

lemma HKJ_restriction_lower (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    5 + removableCount 0 gs ≤ gs.length := by
  have hH' (x : List Bool) (hx : x.length = 6) :
      (run gs (x.set 0 true)).getD o false = RValue x :=
    (hH _ (by simp [hx])).trans (H_restrict_a x hx)
  rcases hL with rfl | rfl
  · have hK' (x : List Bool) (hx : x.length = 6) :
        (run gs (x.set 0 true)).getD q false = PValue x :=
      (houtput _ (by simp [hx])).trans (K_restrict_a x hx)
    obtain ⟨ts, o', q', ht, hb', hsize, ho', hq', hR, hP⟩ :=
      restrict_two_outputs 6 gs hg hb 0 true (by omega) o q ho hq RValue PValue
        hH' hK' R_nonconstant P_nonconstant
    have hbound := RP_joint_lower ts (binaryList_mono ts ht) o' q' ho' hq' hR hP
    omega
  · have hJ' (x : List Bool) (hx : x.length = 6) :
        (run gs (x.set 0 true)).getD q false = QValue x :=
      (houtput _ (by simp [hx])).trans (J_restrict_a x hx)
    obtain ⟨ts, o', q', ht, hb', hsize, ho', hq', hR, hQ⟩ :=
      restrict_two_outputs 6 gs hg hb 0 true (by omega) o q ho hq RValue QValue
        hH' hJ' R_nonconstant Q_nonconstant
    have hbound := RQ_joint_lower ts (binaryList_mono ts ht) o' q' ho' hq' hR hQ
    omega

lemma H_has_a_user (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    ∃ i : ℕ, ∃ hi : i < gs.length, 0 ∈ gs[i].inputs := by
  have hl := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have h0 : 0 ∈ Cone 6 gs o :=
    ((mem_coneInputs 6 gs o 0 ho).mp
      (H_inputs_subset gs o ho hH (show 0 ∈ ({0, 1, 3, 4, 5} : Finset ℕ) by simp))).1
  obtain ⟨w, hw, hwn, g, hg', h0g, h0w⟩ := cone_predecessor 6 gs o 0 h0 (by omega)
  have hwb := cone_bounded 6 gs o ho w hw
  have hi : w - 6 < gs.length := by omega
  have hget : gs[w - 6] = g :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hg')
  exact ⟨w - 6, hi, by simpa only [hget] using h0g⟩

lemma HKJ_unique_a_user (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) :
    ∃ i : ℕ, ∃ hi : i < gs.length,
      0 ∈ gs[i].inputs ∧ ∀ j : ℕ, ∀ hj : j < gs.length, 0 ∈ gs[j].inputs → j = i := by
  have hbound := HKJ_restriction_lower gs hg hb o q ho hq hH L hL houtput
  obtain ⟨i, hi, hui⟩ := H_has_a_user gs hg o ho hH
  refine ⟨i, hi, hui, ?_⟩
  intro j hj huj
  by_contra hji
  have htwo := removableCount_two_users 0 gs i j hi hj (Ne.symm hji) hui huj
  omega

lemma binary_true_without_and_user (n : ℕ) (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList n gs) (k : ℕ)
    (huser : ∀ j : ℕ, ∀ hj : j < gs.length, k ∈ gs[j].inputs → gs[j].op = .or)
    (x : List Bool) (hx : x.length = n)
    (hxtrue : ∀ i < n, i ≠ k → x.getD i false = true) :
    ∀ w < n + gs.length, w ≠ k → (run gs x).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw hwk
      by_cases hinput : w < n
      · rw [run_input gs x w (by omega)]
        exact hxtrue w hinput hwk
      · let j := w - n
        have hj : j < gs.length := by dsimp [j]; omega
        have hwj : n + j = w := by dsimp [j]; omega
        have hmem : gs[j] ∈ gs := List.mem_of_getElem? (List.getElem?_eq_getElem hj)
        obtain ⟨a, u, v, hop, hin, huv⟩ := hg gs[j] hmem
        have hback := (backList_iff_lookup n gs).mp hb j gs[j]
          (by simp [List.getElem?_eq_getElem hj])
        have hu : u < w := by rw [← hwj]; exact hback u (by simp [hin])
        have hv : v < w := by rw [← hwj]; exact hback v (by simp [hin])
        have he := run_gate gs x j hj
        simp only [hx, hwj, hin, hop, List.map_cons, List.map_nil, if_pos hu, if_pos hv] at he
        rw [he]
        cases a with
        | false =>
            by_cases huk : u = k
            · have hvk : v ≠ k := by omega
              rw [ih v hv (by omega) hvk] <;> simp [binaryOp, GateOp.eval]
            · rw [ih u hu (by omega) huk] <;> simp [binaryOp, GateOp.eval]
        | true =>
            have huk : u ≠ k := by
              intro heq
              have h := huser j hj (by simp [hin, heq])
              simp [hop, binaryOp] at h
            have hvk : v ≠ k := by
              intro heq
              have h := huser j hj (by simp [hin, heq])
              simp [hop, binaryOp] at h
            rw [ih u hu (by omega) huk, ih v hv (by omega) hvk] <;> rfl

lemma H_has_and_a_user (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o : ℕ) (ho : o < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    ∃ i : ℕ, ∃ hi : i < gs.length, 0 ∈ gs[i].inputs ∧ gs[i].op = .and := by
  by_contra hnone
  have hall : ∀ j : ℕ, ∀ hj : j < gs.length, 0 ∈ gs[j].inputs → gs[j].op = .or := by
    intro j hj hinput
    rcases (binaryList_mono gs hg gs[j]
      (List.mem_of_getElem? (List.getElem?_eq_getElem hj))).1 with hop | hop
    · exact False.elim (hnone ⟨j, hj, hinput, hop⟩)
    · exact hop
  let x : List Bool := (List.replicate 6 true).set 0 false
  have hx : x.length = 6 := by simp [x]
  have hxtrue : ∀ i < 6, i ≠ 0 → x.getD i false = true := by
    intro i hi hi0
    rw [show x = (List.replicate 6 true).set 0 false from rfl,
      getD_set_entry _ 0 false (by simp), if_neg hi0]
    exact List.getD_replicate true hi
  have hl := H_cone_lower gs (binaryList_mono gs hg) o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have ht := binary_true_without_and_user 6 gs hg hb 0 hall x hx hxtrue o ho (by omega)
  have hf : H x = false := by
    simp [H, x, getD_set_entry (List.replicate 6 true) 0 false (by simp)]
  rw [hH x hx, hf] at ht
  contradiction

lemma unique_user_predecessor_clean (n : ℕ) (gs : List Gate) (k i : ℕ)
    (hi : i < gs.length)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, k ∈ gs[j].inputs → j = i)
    (u : ℕ) (hu : u < n + i) (huk : u ≠ k) : k ∉ Cone n gs u := by
  intro hku
  obtain ⟨w, hw, hwn, g, hg, hkg, hkw⟩ := cone_predecessor n gs u k hku (Ne.symm huk)
  have hwu := cone_le_root n gs u w hw
  have hj : w - n < gs.length := by omega
  have hget : gs[w - n] = g :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hg)
  have hji := hunique (w - n) hj (by simpa only [hget] using hkg)
  omega

lemma unique_user_in_cone (n : ℕ) (gs : List Gate) (k i o : ℕ)
    (ho : o < n + gs.length) (hok : o ≠ k)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, k ∈ gs[j].inputs → j = i)
    (hko : k ∈ Cone n gs o) : n + i ∈ Cone n gs o := by
  obtain ⟨w, hw, hwn, g, hg, hkg, hkw⟩ := cone_predecessor n gs o k hko (Ne.symm hok)
  have hwb := cone_bounded n gs o ho w hw
  have hj : w - n < gs.length := by omega
  have hget : gs[w - n] = g :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hg)
  have hji := hunique (w - n) hj (by simpa only [hget] using hkg)
  have heq : w = n + i := by omega
  simpa only [heq] using hw

lemma HKJ_unique_a_gate (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) :
    ∃ i : ℕ, ∃ hi : i < gs.length, ∃ u : ℕ,
      BinaryAt gs (6 + i) .and 0 u ∧ 0 ∉ Cone 6 gs u ∧
      6 + i ∈ Cone 6 gs o ∧
      ∀ j : ℕ, ∀ hj : j < gs.length, 0 ∈ gs[j].inputs → j = i := by
  have hm := binaryList_mono gs hg
  obtain ⟨i, hi, hui, huniq⟩ := HKJ_unique_a_user gs hm hb o q ho hq hH L hL houtput hsize
  obtain ⟨j, hj, huj, handj⟩ := H_has_and_a_user gs hg hb o ho hH
  have hji := huniq j hj huj
  subst j
  have hand : gs[i].op = .and := handj
  have hmem : gs[i] ∈ gs := List.mem_of_getElem? (List.getElem?_eq_getElem hi)
  obtain ⟨a, r, s, hop, hin, hrs⟩ := hg gs[i] hmem
  have hback := (backList_iff_lookup 6 gs).mp hb i gs[i]
    (by simp [List.getElem?_eq_getElem hi])
  have hr : r < 6 + i := hback r (by simp [hin])
  have hs : s < 6 + i := hback s (by simp [hin])
  have hroot : 6 + i ∈ Cone 6 gs o := by
    have hlow := H_cone_lower gs hm o ho hH
    have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
    apply unique_user_in_cone 6 gs 0 i o ho (by omega) huniq
    exact ((mem_coneInputs 6 gs o 0 ho).mp
      (H_inputs_subset gs o ho hH (show 0 ∈ ({0, 1, 3, 4, 5} : Finset ℕ) by simp))).1
  have hlookup : gs[(6 + i) - 6]? = some gs[i] := by
    simpa using List.getElem?_eq_getElem hi
  have hri : 0 = r ∨ 0 = s := by simpa [hin] using hui
  rcases hri with hr0 | hs0
  · have hr0' : r = 0 := hr0.symm
    subst r
    exact ⟨i, hi, s, ⟨by omega, by omega, hs, gs[i], hlookup, hand, Or.inl hin⟩,
      unique_user_predecessor_clean 6 gs 0 i hi huniq s hs (Ne.symm hrs), hroot, huniq⟩
  · have hs0' : s = 0 := hs0.symm
    subst s
    exact ⟨i, hi, r, ⟨by omega, by omega, hr, gs[i], hlookup, hand, Or.inr hin⟩,
      unique_user_predecessor_clean 6 gs 0 i hi huniq r hr hrs, hroot, huniq⟩

def constantGate (b : Bool) : Gate := ⟨if b then .and else .or, []⟩

def forceAt : List Gate → ℕ → Bool → List Gate
  | [], _, _ => []
  | _ :: gs, 0, b => constantGate b :: gs
  | g :: gs, i + 1, b => g :: forceAt gs i b

lemma constantGate_value (b : Bool) (v : ℕ → Bool) :
    (constantGate b).op.eval ((constantGate b).inputs.map v) = b := by
  cases b <;> rfl

lemma forceAt_length (gs : List Gate) (i : ℕ) (b : Bool) :
    (forceAt gs i b).length = gs.length := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih => cases i <;> simp [forceAt, ih]

lemma forceAt_lookup (gs : List Gate) (i j : ℕ) (b : Bool) :
    (forceAt gs i b)[j]? = gs[j]?.map (fun g => if j = i then constantGate b else g) := by
  induction gs generalizing i j with
  | nil => simp [forceAt]
  | cons g gs ih =>
      cases i <;> cases j <;> simp [forceAt, ih]

lemma forceAt_mono (gs : List Gate) (hg : MonoList gs) (i : ℕ) (b : Bool) :
    MonoList (forceAt gs i b) := by
  induction gs generalizing i with
  | nil => simp [forceAt, MonoList]
  | cons g gs ih =>
      have hhead := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      cases i with
      | zero =>
          intro h hh
          simp only [forceAt, List.mem_cons] at hh
          rcases hh with rfl | hh
          · cases b <;> simp [constantGate, MonoGate]
          · exact htail h hh
      | succ i =>
          intro h hh
          simp only [forceAt, List.mem_cons] at hh
          rcases hh with rfl | hh
          · exact hhead
          · exact ih htail i h hh

lemma forceAt_back (n : ℕ) (gs : List Gate) (hb : BackList n gs) (i : ℕ) (b : Bool) :
    BackList n (forceAt gs i b) := by
  induction gs generalizing n i with
  | nil => trivial
  | cons g gs ih =>
      obtain ⟨hhead, htail⟩ := hb
      cases i with
      | zero => exact ⟨by simp [constantGate], htail⟩
      | succ i => exact ⟨hhead, ih (n + 1) htail i⟩

lemma forceAt_get (gs : List Gate) (i j : ℕ) (b : Bool) (hj : j < gs.length) :
    (forceAt gs i b)[j]'(by simpa [forceAt_length] using hj) =
      if j = i then constantGate b else gs[j] := by
  have h := forceAt_lookup gs i j b
  rw [List.getElem?_eq_getElem (by simpa [forceAt_length] using hj),
    List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

lemma forceAt_value (n : ℕ) (gs : List Gate) (i : ℕ) (hi : i < gs.length)
    (b : Bool) (x : List Bool) (hx : x.length = n) :
    (run (forceAt gs i b) x).getD (n + i) false = b := by
  have h := run_gate (forceAt gs i b) x i (by simpa [forceAt_length] using hi)
  rw [hx, forceAt_get gs i i b hi, if_pos rfl] at h
  exact h.trans (constantGate_value b _)

lemma forceAt_agree_before (n : ℕ) (gs : List Gate) (i : ℕ) (b : Bool)
    (x : List Bool) (hx : x.length = n) :
    ∀ w < n + i, (run (forceAt gs i b) x).getD w false = (run gs x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hwi
      by_cases hin : w < n
      · rw [run_input _ _ _ (by omega), run_input _ _ _ (by omega)]
      · by_cases hvalid : w < n + gs.length
        · let j := w - n
          have hj : j < gs.length := by dsimp [j]; omega
          have hwj : n + j = w := by dsimp [j]; omega
          have hji : j ≠ i := by dsimp [j]; omega
          have h₁ := run_gate (forceAt gs i b) x j (by simpa [forceAt_length] using hj)
          have h₂ := run_gate gs x j hj
          rw [hx, hwj, forceAt_get gs i j b hj, if_neg hji] at h₁
          rw [hx, hwj] at h₂
          rw [h₁, h₂]
          congr 1
          apply List.map_congr_left
          intro u hu
          by_cases huw : u < w
          · rw [if_pos huw, if_pos huw, ih u huw (by omega)]
          · rw [if_neg huw, if_neg huw]
        · rw [run_invalid _ _ _ (by rw [hx, forceAt_length]; omega),
            run_invalid _ _ _ (by omega)]

lemma forceAt_agree_actual (n : ℕ) (gs : List Gate) (i : ℕ) (b : Bool)
    (x : List Bool) (hx : x.length = n)
    (hactual : (run gs x).getD (n + i) false = b) :
    ∀ w, (run (forceAt gs i b) x).getD w false = (run gs x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      by_cases hin : w < n
      · rw [run_input _ _ _ (by omega), run_input _ _ _ (by omega)]
      · by_cases hvalid : w < n + gs.length
        · let j := w - n
          have hj : j < gs.length := by dsimp [j]; omega
          have hwj : n + j = w := by dsimp [j]; omega
          by_cases hji : j = i
          · have hw : w = n + i := by omega
            rw [hw, forceAt_value n gs i (by omega) b x hx, hactual]
          · have h₁ := run_gate (forceAt gs i b) x j (by simpa [forceAt_length] using hj)
            have h₂ := run_gate gs x j hj
            rw [hx, hwj, forceAt_get gs i j b hj, if_neg hji] at h₁
            rw [hx, hwj] at h₂
            rw [h₁, h₂]
            congr 1
            apply List.map_congr_left
            intro u hu
            by_cases huw : u < w
            · rw [if_pos huw, if_pos huw, ih u huw]
            · rw [if_neg huw, if_neg huw]
        · rw [run_invalid _ _ _ (by rw [hx, forceAt_length]; omega),
            run_invalid _ _ _ (by omega)]

lemma forceAt_no_user (gs : List Gate) (k i : ℕ) (b : Bool)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, k ∈ gs[j].inputs → j = i) :
    ∀ g ∈ forceAt gs i b, k ∉ g.inputs := by
  intro g hg
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hg
  have hj' : j < gs.length := by simpa [forceAt_length] using hj
  have he := forceAt_get gs i j b hj'
  rw [hget] at he
  by_cases hji : j = i
  · rw [if_pos hji] at he
    rw [he]
    simp [constantGate]
  · rw [if_neg hji] at he
    intro hk
    exact hji (hunique j hj' (by simpa only [← he] using hk))

lemma run_agree_no_user (gs : List Gate) (k : ℕ)
    (hfree : ∀ g ∈ gs, k ∉ g.inputs) (x y : List Bool)
    (hlen : y.length = x.length)
    (hxy : ∀ j < x.length, j ≠ k → x.getD j false = y.getD j false)
    (o : ℕ) (hok : o ≠ k) :
    (run gs x).getD o false = (run gs y).getD o false := by
  apply run_agree_closed gs x y hlen {w | w ≠ k} _ _ o hok
  · intro w hw hwn g hg j hj hjw
    intro hjk
    subst j
    exact hfree g (List.mem_of_getElem? hg) hj
  · intro j hj hjn
    exact hxy j hjn hj

lemma forceAt_agree_input (gs : List Gate) (k i : ℕ) (b : Bool)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, k ∈ gs[j].inputs → j = i)
    (x : List Bool) (hk : k < x.length) (v : Bool) (o : ℕ) (hok : o ≠ k) :
    (run (forceAt gs i b) (x.set k v)).getD o false =
      (run (forceAt gs i b) x).getD o false := by
  apply run_agree_no_user (forceAt gs i b) k (forceAt_no_user gs k i b hunique)
    (x.set k v) x (by simp) _ o hok
  intro j hj hjk
  rw [getD_set_entry x k v hk j, if_neg hjk]

lemma cone_avoids_set (n : ℕ) (gs : List Gate) (k o : ℕ)
    (hfree : k ∉ Cone n gs o) (x : List Bool) (hx : x.length = n)
    (hk : k < n) (b : Bool) :
    (run gs (x.set k b)).getD o false = (run gs x).getD o false := by
  apply (run_agree_cone gs x (x.set k b) (by simp) o _).symm
  intro j hj hjn
  have hjk : j ≠ k := by
    intro heq
    subst j
    exact hfree (by simpa only [hx] using hj)
  rw [getD_set_entry x k b (by omega) j, if_neg hjk]

lemma unique_and_factor (gs : List Gate) (i : ℕ) (hi : i < gs.length) (u o : ℕ)
    (hand : BinaryAt gs (6 + i) .and 0 u) (hu : 0 ∉ Cone 6 gs u)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, 0 ∈ gs[j].inputs → j = i)
    (ho : o ≠ 0) (f : List Bool → Bool)
    (hout : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = f x)
    (hzero : ∀ x : List Bool, x.length = 6 → f (x.set 0 false) = false) :
    (∀ x : List Bool, x.length = 6 → (run (forceAt gs i false) x).getD o false = false) ∧
    (∀ x : List Bool, x.length = 6 → f x =
      (x.getD 0 false && (run gs x).getD u false &&
        (run (forceAt gs i true) x).getD o false)) ∧
    (∀ x : List Bool, x.length = 6 → f (x.set 0 true) =
      ((run gs x).getD u false && (run (forceAt gs i true) x).getD o false)) := by
  have hW (x : List Bool) (hx : x.length = 6) :
      (run gs x).getD (6 + i) false = (x.getD 0 false && (run gs x).getD u false) := by
    have h := binaryAt_run gs (6 + i) .and 0 u hand (by omega) (Or.inl rfl) x hx
    rw [run_input gs x 0 (by omega)] at h
    simpa [GateOp.eval] using h
  have hz (x : List Bool) (hx : x.length = 6) :
      (run (forceAt gs i false) x).getD o false = false := by
    have hcut : (run gs (x.set 0 false)).getD (6 + i) false = false := by
      rw [hW _ (by simp [hx]), getD_set_entry x 0 false (by omega) 0]
      simp
    calc
      (run (forceAt gs i false) x).getD o false =
          (run (forceAt gs i false) (x.set 0 false)).getD o false :=
        (forceAt_agree_input gs 0 i false hunique x (by omega) false o ho).symm
      _ = (run gs (x.set 0 false)).getD o false :=
        forceAt_agree_actual 6 gs i false (x.set 0 false) (by simp [hx]) hcut o
      _ = f (x.set 0 false) := hout _ (by simp [hx])
      _ = false := hzero x hx
  have hf (x : List Bool) (hx : x.length = 6) : f x =
      (x.getD 0 false && (run gs x).getD u false &&
        (run (forceAt gs i true) x).getD o false) := by
    cases hw : x.getD 0 false && (run gs x).getD u false with
    | false =>
        have hc := forceAt_agree_actual 6 gs i false x hx ((hW x hx).trans hw) o
        rw [hout x hx, hz x hx] at hc
        simpa only [hw, Bool.false_and] using hc.symm
    | true =>
        have hc := forceAt_agree_actual 6 gs i true x hx ((hW x hx).trans hw) o
        rw [hout x hx] at hc
        simpa only [hw, Bool.true_and] using hc.symm
  refine ⟨hz, hf, ?_⟩
  intro x hx
  rw [hf (x.set 0 true) (by simp [hx]), getD_set_entry x 0 true (by omega) 0,
    if_pos rfl, Bool.true_and, cone_avoids_set 6 gs 0 u hu x hx (by omega) true,
    forceAt_agree_input gs 0 i true hunique x (by omega) true o ho]

lemma R_implies_Q (x : List Bool) (hr : RValue x = true) : QValue x = true := by
  obtain ⟨hb, hedf⟩ := Bool.and_eq_true_iff.mp hr
  rcases Bool.or_eq_true_iff.mp hedf with he | hdf
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨hb, Bool.or_eq_true_iff.mpr (Or.inl he)⟩))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mp hdf).1)

lemma Q_implies_P_or_R (x : List Bool) (hq : QValue x = true) :
    PValue x = true ∨ RValue x = true := by
  rcases Bool.or_eq_true_iff.mp hq with hd | hbef
  · exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inl hd))
  · obtain ⟨hb, hef⟩ := Bool.and_eq_true_iff.mp hbef
    rcases Bool.or_eq_true_iff.mp hef with he | hf
    · exact Or.inr (Bool.and_eq_true_iff.mpr ⟨hb, Bool.or_eq_true_iff.mpr (Or.inl he)⟩)
    · exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hb, hf⟩)))

lemma HKJ_cut_rigidity (gs : List Gate) (hg : MonoList gs) (i : ℕ) (hi : i < gs.length)
    (u o q : ℕ) (hand : BinaryAt gs (6 + i) .and 0 u) (hu : 0 ∉ Cone 6 gs u)
    (hunique : ∀ j : ℕ, ∀ hj : j < gs.length, 0 ∈ gs[j].inputs → j = i)
    (ho : o ≠ 0) (hq : q ≠ 0)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    (∀ x : List Bool, x.length = 6 → QValue x = true → (run gs x).getD u false = true) ∧
    (∀ x : List Bool, x.length = 6 →
      (run (forceAt gs i true) x).getD o false = RValue x) := by
  have hzeroH (x : List Bool) (hx : x.length = 6) : H (x.set 0 false) = false := by
    simp [H, getD_set_entry x 0 false (by omega), -List.getD_eq_getElem?_getD]
  have hzeroL (x : List Bool) (hx : x.length = 6) : L (x.set 0 false) = false := by
    rcases hL with rfl | rfl <;>
      simp [K, J, getD_set_entry x 0 false (by omega), -List.getD_eq_getElem?_getD]
  have hHF := unique_and_factor gs i hi u o hand hu hunique ho H hH hzeroH
  have hLF := unique_and_factor gs i hi u q hand hu hunique hq L houtput hzeroL
  have hprod (x : List Bool) (hx : x.length = 6) :
      ((run gs x).getD u false && (run (forceAt gs i true) x).getD o false) = RValue x := by
    rw [← hHF.2.2 x hx, H_restrict_a x hx]
  have hRdom (x : List Bool) (hx : x.length = 6) (hr : RValue x = true) :
      (run gs x).getD u false = true := by
    exact (Bool.and_eq_true_iff.mp ((hprod x hx).trans hr)).1
  have hdom (x : List Bool) (hx : x.length = 6) (hqv : QValue x = true) :
      (run gs x).getD u false = true := by
    have hpair := hLF.2.2 x hx
    rcases hL with rfl | rfl
    · rw [K_restrict_a x hx] at hpair
      rcases Q_implies_P_or_R x hqv with hp | hr
      · exact (Bool.and_eq_true_iff.mp (hpair.symm.trans hp)).1
      · exact hRdom x hx hr
    · rw [J_restrict_a x hx] at hpair
      exact (Bool.and_eq_true_iff.mp (hpair.symm.trans hqv)).1
  refine ⟨hdom, ?_⟩
  apply Q_factor_rigidity (fun x => (run (forceAt gs i true) x).getD o false)
  · intro x hx k hk ht
    exact run_set_true_mono (forceAt gs i true) (forceAt_mono gs hg i true)
      x k (by omega) o ht
  · intro x hx
    have hforward : (QValue x && (run (forceAt gs i true) x).getD o false) = true →
        RValue x = true := by
      intro ht
      obtain ⟨hqv, hv⟩ := Bool.and_eq_true_iff.mp ht
      rw [← hprod x hx, hdom x hx hqv, hv] <;> rfl
    have hback : RValue x = true →
        (QValue x && (run (forceAt gs i true) x).getD o false) = true := by
      intro hr
      exact Bool.and_eq_true_iff.mpr
        ⟨R_implies_Q x hr, (Bool.and_eq_true_iff.mp ((hprod x hx).trans hr)).2⟩
    cases hv : QValue x && (run (forceAt gs i true) x).getD o false with
    | false =>
        cases hr : RValue x with
        | false => rfl
        | true => have h := hback hr; rw [hv] at h; contradiction
    | true => exact (hforward hv).symm

def keptUserCount : ℕ → ℕ → Finset ℕ → List Gate → ℕ
  | _, _, _, [] => 0
  | m, k, A, g :: gs =>
      (if m ∈ A ∧ k ∈ g.inputs then 1 else 0) + keptUserCount (m + 1) k A gs

lemma keptUserCount_pos (m k : ℕ) (A : Finset ℕ) (gs : List Gate)
    (j : ℕ) (g : Gate) (hj : gs[j]? = some g)
    (hA : m + j ∈ A) (huser : k ∈ g.inputs) :
    1 ≤ keptUserCount m k A gs := by
  induction gs generalizing m j with
  | nil => simp at hj
  | cons h gs ih =>
      cases j with
      | zero =>
          have heq : h = g := by simpa using hj
          subst h
          have hm : m ∈ A := by simpa using hA
          simp only [keptUserCount, if_pos (show m ∈ A ∧ k ∈ g.inputs from ⟨hm, huser⟩)]
          omega
      | succ j =>
          have ht := ih (m + 1) j (by simpa using hj)
            (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hA)
          simp only [keptUserCount]
          omega

lemma compact_mask_user_saving (m n : ℕ) (A : Finset ℕ) (gs : List Gate)
    (ρ : ℕ → Bool ⊕ ℕ) (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ i < m, RefValid n (ρ i)) (k : ℕ) (b : Bool)
    (hk : k < m) (hconst : ρ k = Sum.inl b) :
    (compact m n (maskFrom m A gs) ρ).1.length + keptUserCount m k A gs ≤
      retainedCount m A gs := by
  induction gs generalizing m n ρ with
  | nil => simp [compact, maskFrom, keptUserCount, retainedCount]
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      let g' : Gate := if m ∈ A then g else ⟨.or, []⟩
      let e := emitGate n ρ g'
      have hm : MonoGate g' := by
        dsimp [g']
        split_ifs
        · exact hhead
        · exact ⟨Or.inr rfl, by simp⟩
      have hback : ∀ i ∈ g'.inputs, i < m := by
        dsimp [g']
        split_ifs
        · exact hbg
        · simp
      have he := emitGate_spec n ρ g' hm (fun i hi => hρ i (hback i hi))
      have hρ' : ∀ i < m + 1,
          RefValid (n + e.1.length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono n _ (Nat.le_add_right _ _) (ρ i) (hρ i (by omega))
      have hconst' : Function.update ρ m e.2 k = Sum.inl b := by
        rw [Function.update_of_ne (by omega)]
        exact hconst
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        htail hbgs hρ' (by omega) hconst'
      change (e.1 ++ (compact (m + 1) (n + e.1.length) (maskFrom (m+1) A gs)
        (Function.update ρ m e.2)).1).length +
        ((if m ∈ A ∧ k ∈ g.inputs then 1 else 0) + keptUserCount (m + 1) k A gs) ≤
        (if m ∈ A then 1 else 0) + retainedCount (m + 1) A gs
      rw [List.length_append]
      by_cases hmA : m ∈ A
      · simp only [if_pos hmA]
        by_cases hkg : k ∈ g.inputs
        · rw [if_pos ⟨hmA, hkg⟩]
          have he0 : e.1 = [] := by
            apply emitGate_constant n ρ g' hm k b
            · simpa [g', hmA] using hkg
            · exact hconst
          have hlen : e.1.length = 0 := by rw [he0]; rfl
          omega
        · rw [if_neg (fun h => hkg h.2)]
          have hlen : e.1.length ≤ 1 := he.2.2.1
          omega
      · simp only [if_neg hmA, if_neg (fun h : m ∈ A ∧ k ∈ g.inputs => hmA h.1)]
        have he0 : e.1 = [] := emitGate_short n ρ g' (by simp [g', hmA])
        have hlen : e.1.length = 0 := by rw [he0]; rfl
        omega

lemma emitGate_constantGate (n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (b : Bool) :
    emitGate n ρ (constantGate b) = ([], Sum.inl b) := by
  cases b <;> rfl

lemma compact_mask_force_saving (m n : ℕ) (A : Finset ℕ) (gs : List Gate)
    (ρ : ℕ → Bool ⊕ ℕ) (hg : MonoList gs) (hb : BackList m gs)
    (hρ : ∀ j < m, RefValid n (ρ j)) (i : ℕ) (hi : i < gs.length)
    (hA : m + i ∈ A) (b : Bool) :
    (compact m n (maskFrom m A (forceAt gs i b)) ρ).1.length + 1 +
        keptUserCount (m + i + 1) (m + i) A (gs.drop (i + 1)) ≤
      retainedCount m A gs := by
  induction gs generalizing m n ρ i with
  | nil => simp at hi
  | cons g gs ih =>
      have hhead : MonoGate g := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      obtain ⟨hbg, hbgs⟩ := hb
      cases i with
      | zero =>
          have hmA : m ∈ A := by simpa using hA
          have hρ' : ∀ j < m + 1, RefValid n (Function.update ρ m (Sum.inl b) j) := by
            intro j hj
            by_cases hjm : j = m
            · subst j
              simp [RefValid]
            · rw [Function.update_of_ne hjm]
              exact hρ j (by omega)
          have ht := compact_mask_user_saving (m + 1) n A gs
            (Function.update ρ m (Sum.inl b)) htail hbgs hρ' m b (by omega) (by simp)
          simpa [forceAt, maskFrom, hmA, compact, emitGate_constantGate,
            retainedCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              Nat.add_le_add_left ht 1
      | succ i =>
          let g' : Gate := if m ∈ A then g else ⟨.or, []⟩
          let e := emitGate n ρ g'
          have hm : MonoGate g' := by
            dsimp [g']
            split_ifs
            · exact hhead
            · exact ⟨Or.inr rfl, by simp⟩
          have hback : ∀ j ∈ g'.inputs, j < m := by
            dsimp [g']
            split_ifs
            · exact hbg
            · simp
          have he := emitGate_spec n ρ g' hm (fun j hj => hρ j (hback j hj))
          have hρ' : ∀ j < m + 1,
              RefValid (n + e.1.length) (Function.update ρ m e.2 j) := by
            intro j hj
            by_cases hjm : j = m
            · subst j
              simpa using he.2.2.2.1
            · rw [Function.update_of_ne hjm]
              exact refValid_mono n _ (Nat.le_add_right _ _) (ρ j) (hρ j (by omega))
          have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
            htail hbgs hρ' i (by simpa using hi) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
          have hlen : e.1.length ≤ if m ∈ A then 1 else 0 := by
            by_cases hmA : m ∈ A
            · rw [if_pos hmA]
              exact he.2.2.1
            · rw [if_neg hmA]
              have he0 : e.1 = [] := emitGate_short n ρ g' (by simp [g', hmA])
              simp [he0]
          change (e.1 ++ (compact (m+1) (n+e.1.length) (maskFrom (m+1) A (forceAt gs i b)) (Function.update ρ m e.2)).1).length + 1 +
              keptUserCount (m + (i + 1) + 1) (m + (i + 1)) A (gs.drop (i + 1)) ≤
            (if m ∈ A then 1 else 0) + retainedCount (m + 1) A gs
          rw [List.length_append]
          have heq : m + 1 + i = m + (i + 1) := by omega
          rw [heq] at ht
          omega

lemma compact_mask_force_two (n : ℕ) (A : Finset ℕ) (gs : List Gate)
    (hg : MonoList gs) (hb : BackList n gs) (i j : ℕ)
    (hi : i < gs.length) (hij : i < j) (g : Gate) (hj : gs[j]? = some g)
    (hiA : n + i ∈ A) (hjA : n + j ∈ A) (huser : n + i ∈ g.inputs) (b : Bool) :
    (compact n n (maskFrom n A (forceAt gs i b)) Sum.inr).1.length + 2 ≤ A.card := by
  have ht := compact_mask_force_saving n n A gs Sum.inr hg hb (fun _ h => h) i hi hiA b
  have hd : (gs.drop (i + 1))[j - (i + 1)]? = some g := by
    rw [List.getElem?_drop]
    have heq : i + 1 + (j - (i + 1)) = j := by omega
    simpa only [heq] using hj
  have hu := keptUserCount_pos (n + i + 1) (n + i) A (gs.drop (i + 1))
    (j - (i + 1)) g hd (by convert hjA using 1 <;> omega) huser
  have hc := retainedCount_le n A gs
  omega

lemma forceAt_closed (n : ℕ) (gs : List Gate) (i : ℕ) (b : Bool)
    (S : Set ℕ) (hcl : Closed n gs S) : Closed n (forceAt gs i b) S := by
  intro w hw hwn g hg u hu huw
  have hlookup := forceAt_lookup gs i (w - n) b
  rw [hg] at hlookup
  cases hget : gs[w - n]? with
  | none => simp [hget] at hlookup
  | some old =>
      rw [hget] at hlookup
      have heq : g = if w - n = i then constantGate b else old := Option.some.inj hlookup
      by_cases hwi : w - n = i
      · rw [if_pos hwi] at heq
        simp [heq, constantGate] at hu
      · rw [if_neg hwi] at heq
        exact hcl w hw hwn old hget u (by simpa only [heq] using hu) huw

lemma prune_force_two (n : ℕ) (gs : List Gate) (hg : MonoList gs) (hb : BackList n gs)
    (S : Set ℕ) (hcl : Closed n gs S) (A : Finset ℕ)
    (hkeep : ∀ w ∈ S, n ≤ w → w ∈ A)
    (i j : ℕ) (hi : i < gs.length) (hij : i < j) (g : Gate) (hj : gs[j]? = some g)
    (hiA : n + i ∈ A) (hjA : n + j ∈ A) (huser : n + i ∈ g.inputs) (b : Bool) :
    ∃ ts : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length + 2 ≤ A.card ∧
      (∀ w < n + gs.length, RefValid (n + ts.length) (ρ w)) ∧
      (∀ x : List Bool, x.length = n → ∀ w ∈ S, w < n + gs.length →
        refValue (run ts x) (ρ w) = (run (forceAt gs i b) x).getD w false) := by
  let fs := forceAt gs i b
  let ms := maskFrom n A fs
  let t := compact n n ms Sum.inr
  have hfm := forceAt_mono gs hg i b
  have hfb := forceAt_back n gs hb i b
  have hmm := maskFrom_mono n A fs hfm
  have hmb := maskFrom_back n A fs hfb
  have hinit : ∀ w < n, RefValid n (Sum.inr w) := fun _ hw => hw
  have ht := compact_shape n n ms Sum.inr hmm hmb hinit
  refine ⟨t.1, t.2, compact_binary _ _ _ _, ht.2.1,
    compact_mask_force_two n A gs hg hb i j hi hij g hj hiA hjA huser b, ?_, ?_⟩
  · intro w hw
    exact ht.2.2.2 w (by simpa [ms, fs, maskFrom_length, forceAt_length] using hw)
  · intro x hx w hw hwv
    have hc := compact_simulation n n ms Sum.inr hmm hmb hinit x x hx hx
      (fun _ _ => rfl) w (by simpa [ms, fs, maskFrom_length, forceAt_length] using hwv)
    exact hc.trans (maskFrom_agree n A fs S (forceAt_closed n gs i b S hcl)
      hkeep x hx w hw)

lemma HKJ_small_H_cone_impossible (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) (hcone : (coneGates 6 gs o).card ≤ 5) : False := by
  classical
  have hm := binaryList_mono gs hg
  obtain ⟨i, hi, u, hand, hu, hwo, huniq⟩ :=
    HKJ_unique_a_gate gs hg hb o q ho hq hH L hL houtput hsize
  have hou : u ∈ Cone 6 gs o :=
    cone_trans 6 gs o (6 + i) hwo (binaryAt_cone gs (6 + i) .and 0 u hand).2
  have huv : u < 6 + gs.length := cone_bounded 6 gs o ho u hou
  have hon : 6 ≤ o := output_gate_of_cone_positive 6 gs o ho
    (by have ht := H_cone_lower gs hm o ho hH; omega)
  have hq0 : q ≠ 0 := by
    intro hq0
    subst q
    have h := houtput [true, false, false, false, false, false] rfl
    rw [run_input _ _ _ (by simp)] at h
    rcases hL with rfl | rfl <;> simp [K, J] at h
  obtain ⟨hdom, hcut⟩ := HKJ_cut_rigidity gs hm i hi u o q hand hu huniq
    (by omega) hq0 hH L hL houtput
  have hwo_ne : 6 + i ≠ o := by
    intro heq
    let x : List Bool := [true, false, false, true, false, false]
    have hu1 : (run gs x).getD u false = true := hdom x rfl (by simp [x, QValue])
    have hv := binaryAt_run gs (6 + i) .and 0 u hand (by omega) (Or.inl rfl) x rfl
    rw [run_input gs x 0 (by decide), hu1, heq, hH x rfl] at hv
    simp [x, H, GateOp.eval] at hv
  obtain ⟨w, hw, hwn, g, hget, huser, hww⟩ :=
    cone_predecessor 6 gs o (6 + i) hwo hwo_ne
  have hwv := cone_bounded 6 gs o ho w hw
  have hj : w - 6 < gs.length := by omega
  have hiA : 6 + i ∈ coneGates 6 gs o := (mem_coneGates 6 gs o (6 + i) ho).mpr ⟨hwo, by omega⟩
  have hjA : 6 + (w - 6) ∈ coneGates 6 gs o := by
    rw [show 6 + (w - 6) = w by omega]
    exact (mem_coneGates 6 gs o w ho).mpr ⟨hw, hwn⟩
  obtain ⟨ts, ρ, ht, htb, hcount, hvalid, heval⟩ :=
    prune_force_two 6 gs hm hb (Cone 6 gs o) (cone_closed 6 gs o) (coneGates 6 gs o)
      (fun z hz hn => (mem_coneGates 6 gs o z ho).mpr ⟨hz, hn⟩)
      i (w - 6) hi (by omega) g hget hiA hjA huser true
  have hR (x : List Bool) (hx : x.length = 6) :
      refValue (run ts x) (ρ o) = RValue x :=
    (heval x hx o (cone_self 6 gs o) ho).trans (hcut x hx)
  have hU (x : List Bool) (hx : x.length = 6) :
      refValue (run ts x) (ρ u) = (run gs x).getD u false :=
    (heval x hx u hou huv).trans (forceAt_agree_before 6 gs i true x hx u hand.2.2.1)
  have hUnon : ∃ x y : List Bool, x.length = 6 ∧ y.length = 6 ∧
      (run gs x).getD u false ≠ (run gs y).getD u false := by
    refine ⟨List.replicate 6 false, List.replicate 6 true, by simp, by simp, ?_⟩
    rw [binary_uniform 6 gs hg hb false u huv, binary_uniform 6 gs hg hb true u huv]
    decide
  obtain ⟨r, hr, hρr, hR'⟩ :=
    ref_output_of_nonconstant 6 ts (ρ o) RValue (hvalid o ho) hR R_nonconstant
  obtain ⟨v, hv, hρv, hU'⟩ := ref_output_of_nonconstant 6 ts (ρ u)
    (fun x => (run gs x).getD u false) (hvalid u huv) hU hUnon
  apply R_minimum_no_Q_dominator ts (binaryList_mono ts ht) r v hr hv (by omega) hR'
  intro x hx hqv
  rw [hU' x hx]
  exact hdom x hx hqv

lemma KJ_output_gate (gs : List Gate) (q : ℕ) (L : List Bool → Bool)
    (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    6 ≤ q := by
  by_contra hqn
  have hq : q < 6 := by omega
  by_cases hq0 : q = 0
  · subst q
    have h := houtput [true, false, false, false, false, false] rfl
    rw [run_input _ _ _ (by simp)] at h
    rcases hL with rfl | rfl <;> simp [K, J] at h
  · let x := setInput 6 {q}
    have hx : x.length = 6 := by simp [x, setInput]
    have h0 : x.getD 0 false = false := by
      rw [getD_setInput 6 {q} 0 (by omega)]
      simp [Ne.symm hq0]
    have hqtrue : x.getD q false = true := by
      rw [getD_setInput 6 {q} q hq]
      simp
    have h := houtput x hx
    rw [run_input _ _ _ (by omega), hqtrue] at h
    rcases hL with rfl | rfl <;> simp [K, J, h0, -List.getD_eq_getElem?_getD] at h

lemma HKJ_six_gate_nested (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) :
    gs.length = 6 ∧ (coneGates 6 gs o).card = 6 ∧ q ∈ Cone 6 gs o ∧ q < o := by
  have hupper := coneGates_card_le 6 gs o ho
  have hnot : ¬ (coneGates 6 gs o).card ≤ 5 :=
    HKJ_small_H_cone_impossible gs hg hb o q ho hq hH L hL houtput hsize
  have hlen : gs.length = 6 := by omega
  have hcard : (coneGates 6 gs o).card = 6 := by omega
  have hfull := coneGates_eq_range 6 gs o ho (by omega)
  have hqn := KJ_output_gate gs q L hL houtput
  have hqc : q ∈ Cone 6 gs o := by
    apply ((mem_coneGates 6 gs o q ho).mp ?_).1
    rw [hfull]
    exact Finset.mem_Ico.mpr ⟨hqn, hq⟩
  have hne : q ≠ o := by
    intro heq
    have hh := hH [true, false, false, true, false, false] rfl
    have hl := houtput [true, false, false, true, false, false] rfl
    rw [heq, hh] at hl
    rcases hL with rfl | rfl <;> simp [H, K, J] at hl
  have hle := cone_le_root 6 gs o q hqc
  exact ⟨hlen, hcard, hqc, by omega⟩

lemma run_take_agree (n : ℕ) (gs : List Gate) (j : ℕ) (hj : j ≤ gs.length)
    (x : List Bool) (hx : x.length = n) (w : ℕ) (hw : w < n + j) :
    (run (gs.take j) x).getD w false = (run gs x).getD w false := by
  have he : run gs x = run (gs.drop j) (run (gs.take j) x) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [run_append]
  rw [he, run_input (gs.drop j) (run (gs.take j) x) w (by
    simpa only [run_length, hx, List.length_take, Nat.min_eq_left hj] using hw)]

lemma backList_take (n : ℕ) (gs : List Gate) (hb : BackList n gs) (j : ℕ) :
    BackList n (gs.take j) := by
  have h := (backList_append n (gs.take j) (gs.drop j)).mp
    (by simpa only [List.take_append_drop] using hb)
  exact h.1

lemma monoList_take (gs : List Gate) (hg : MonoList gs) (j : ℕ) :
    MonoList (gs.take j) := by
  intro g h
  exact hg g (List.mem_of_mem_take h)

lemma J_has_a_user (gs : List Gate) (q : ℕ) (hq : q < 6 + gs.length)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x) :
    ∃ g ∈ gs, 0 ∈ g.inputs := by
  have hqn := KJ_output_gate gs q J (Or.inr rfl) hJ
  have h0 : 0 ∈ Cone 6 gs q := essential_of_set 6 gs q 0 J hJ
    [false, false, false, true, false, false] rfl rfl rfl
  obtain ⟨w, hw, hwn, g, hget, huser, hlt⟩ :=
    cone_predecessor 6 gs q 0 h0 (by omega)
  exact ⟨g, List.mem_of_getElem? hget, huser⟩

lemma H_K_direct_impossible (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hon : 6 ≤ o) (hqo : q < o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (g : Gate) (hget : gs[o - 6]? = some g) (huser : q ∈ g.inputs) : False := by
  rcases direct_input_comparable 6 gs hg o q ho hon hqo g hget huser with h | h
  · have ht : (run gs [true, true, false, false, true, false]).getD o false = true :=
      hH _ rfl
    have hf : (run gs [true, true, false, false, true, false]).getD q false = false :=
      hK _ rfl
    have he := h _ rfl ht
    rw [hf] at he
    contradiction
  · have ht : (run gs [true, false, false, true, false, false]).getD q false = true :=
      hK _ rfl
    have hf : (run gs [true, false, false, true, false, false]).getD o false = false :=
      hH _ rfl
    have he := h _ rfl ht
    rw [hf] at he
    contradiction

lemma H_J_direct_impossible (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hon : 6 ≤ o) (hqo : q < o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (hsize : gs.length ≤ 6)
    (g : Gate) (hget : gs[o - 6]? = some g) (huser : q ∈ g.inputs) : False := by
  have hop := direct_input_forces_and 6 gs hg o q ho hon hqo g hget huser
    [true, false, false, true, false, false] rfl (hJ _ rfl) (hH _ rfl)
  obtain ⟨w, hwo, hfactor⟩ := direct_and_factor 6 gs hg o q ho hon hqo g hget huser hop
    [true, true, false, false, true, false] rfl (hH _ rfl)
  let T : List Bool → Bool := fun x => (run gs (x.set 0 true)).getD w false
  have hT : ∀ x : List Bool, x.length = 6 → T x = RValue x := by
    apply Q_factor_rigidity T
    · intro x hx k hk ht
      apply run_mono gs hg (x.set 0 true) ((x.set k true).set 0 true) (by simp) _ w ht
      intro i hi hv
      rw [getD_set_entry (x.set k true) 0 true (by simp [hx])]
      by_cases hi0 : i = 0
      · rw [if_pos hi0]
      · rw [if_neg hi0, getD_set_entry x k true (by omega)]
        by_cases hik : i = k
        · rw [if_pos hik]
        · rw [if_neg hik]
          simpa only [getD_set_entry x 0 true (by omega), if_neg hi0] using hv
    · intro x hx
      have he := hfactor (x.set 0 true) (by simp [hx])
      rw [hH _ (by simp [hx]), hJ _ (by simp [hx]),
        H_restrict_a x hx, J_restrict_a x hx] at he
      exact he.symm
  let ps := gs.take (o - 6)
  have hj : o - 6 ≤ gs.length := by omega
  have hlen : ps.length = o - 6 := by simp [ps, Nat.min_eq_left hj]
  have hpm : MonoList ps := monoList_take gs hg (o - 6)
  have hpb : BackList 6 ps := backList_take 6 gs hb (o - 6)
  have hqv : q < 6 + ps.length := by omega
  have hwv : w < 6 + ps.length := by omega
  have hJp (x : List Bool) (hx : x.length = 6) :
      (run ps x).getD q false = J x :=
    (run_take_agree 6 gs (o - 6) hj x hx q (by omega)).trans (hJ x hx)
  obtain ⟨ga, hga, husera⟩ := J_has_a_user ps q hqv hJp
  have hsave := removableCount_user 0 ps ga hga husera
  have hQp (x : List Bool) (hx : x.length = 6) :
      (run ps (x.set 0 true)).getD q false = QValue x :=
    (hJp _ (by simp [hx])).trans (J_restrict_a x hx)
  have hRp (x : List Bool) (hx : x.length = 6) :
      (run ps (x.set 0 true)).getD w false = RValue x :=
    (run_take_agree 6 gs (o - 6) hj _ (by simp [hx]) w (by omega)).trans (hT x hx)
  obtain ⟨ts, q', w', htm, htb, hcount, hq', hw', hQ, hR⟩ :=
    restrict_two_outputs 6 ps hpm hpb 0 true (by omega) q w hqv hwv QValue RValue
      hQp hRp Q_nonconstant R_nonconstant
  have hlower := RQ_joint_lower ts (binaryList_mono ts htm) w' q' hw' hq' hR hQ
  omega

lemma HKJ_nested_large_cone_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length) (hqo : q < o)
    (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) (hlarge : 5 ≤ (coneGates 6 gs q).card) : False := by
  have hon := output_gate_of_cone_positive 6 gs o ho
    (by have h := H_cone_lower gs hg o ho hH; omega)
  have hupper := proper_cone_gate_bound 6 gs o q ho hon hqo
  obtain ⟨g, hget, huser⟩ := one_outside_parent 6 gs o q ho hon hqo hqc (by omega)
  rcases hL with rfl | rfl
  · exact H_K_direct_impossible gs hg o q ho hon hqo hH houtput g hget huser
  · exact H_J_direct_impossible gs hg hb o q ho hon hqo hH houtput hsize g hget huser

lemma HKJ_six_gate_auxiliary_cone_small (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) : (coneGates 6 gs q).card ≤ 4 := by
  obtain ⟨hlen, hcard, hqc, hqo⟩ := HKJ_six_gate_nested gs hg hb o q ho hq hH L hL houtput hsize
  by_contra hlarge
  exact HKJ_nested_large_cone_impossible gs (binaryList_mono gs hg) hb o q ho hqo hqc
    hH L hL houtput hsize (by omega)

lemma K_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x) :
    ({0, 1, 3, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h0 := essential_of_set 6 gs o 0 K hf
    [false, false, false, true, false, false] rfl rfl rfl
  have h1 := essential_of_set 6 gs o 1 K hf
    [true, false, false, false, false, true] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 K hf
    [true, false, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 K hf
    [true, true, false, false, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 0 ho).mpr ⟨h0, by omega⟩
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma K_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x) :
    3 ≤ (coneGates 6 gs o).card := by
  have hcard : 4 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (K_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma K_setInput (s : Finset ℕ) :
    K (setInput 6 s) = true ↔
      ({0, 3} : Finset ℕ) ⊆ s ∨ ({0, 1, 5} : Finset ℕ) ⊆ s := by
  unfold K
  rw [getD_setInput 6 s 0 (by omega), getD_setInput 6 s 3 (by omega),
    getD_setInput 6 s 1 (by omega), getD_setInput 6 s 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  tauto

lemma K_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = K x) :
    formulaTerms φ = ({{0, 3}, {0, 1, 5}} : Finset (Finset ℕ)) := by
  apply formulaTerms_of_semantics φ hp ht K hf
  · intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl
    · rcases ht with rfl | rfl
      · rfl
      · have h := hst (show 3 ∈ ({0, 3} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl
      · have h := hst (show 1 ∈ ({0, 1, 5} : Finset ℕ) by simp)
        simp at h
      · rfl
  · intro s
    rw [K_setInput]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨{0, 3}, Or.inl rfl, h⟩
      · exact ⟨{0, 1, 5}, Or.inr rfl, h⟩
    · rintro ⟨t, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h

lemma K_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {0, 1, 3, 5}) (hl : φ.leaves = 4)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = K x) :
    ∃ χ ψ : DMFormula 6, AndJoin χ (.lit 1 true) (.lit 5 true) ∧
      OrJoin ψ (.lit 3 true) χ ∧ AndJoin φ (.lit 0 true) ψ := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  have hterms := K_formulaTerms φ hp ht hf
  have hne : ({0, 3} : Finset ℕ) ≠ {0, 1, 5} := by
    intro heq
    have h : 3 ∈ ({0, 1, 5} : Finset ℕ) := by rw [← heq]; simp
    simp at h
  have hor := formula_one_or_of_two_terms φ ht (by rw [hterms] <;> simp [hne])
  obtain ⟨C, p, q, hoc, hp0, hq0, hC, hin, hterms'⟩ := one_or_core φ ht hor
  have hpos : Positive (.or p q) := occurs_positive _ φ hp hoc
  have htc := occurs_tight (.or p q) φ ht hoc
  obtain ⟨htp, htq, hdis⟩ := formula_tight_pair p q htc
  obtain ⟨hc, hpq⟩ := pair_core_recovery C (formulaInputs p) (formulaInputs q)
    {0, 3} {0, 1, 5} hC hdis hne (hterms'.symm.trans hterms)
  have hc' : C = {0} := by
    rw [hc]
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hleft : ({0, 3} : Finset ℕ) \ C = {3} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hright : ({0, 1, 5} : Finset ℕ) \ C = {1, 5} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcore : ∃ χ : DMFormula 6, AndJoin χ (.lit 1 true) (.lit 5 true) ∧
      OrJoin (.or p q) (.lit 3 true) χ := by
    rw [hleft, hright] at hpq
    rcases hpq with ⟨hip, hiq⟩ | ⟨hip, hiq⟩
    · have hp' := singleton_positive_shape p (3 : Fin 6) hpos.1 htp hip
      exact ⟨q, pair_zero_or_shape q (1 : Fin 6) 5 (by simp) hpos.2 hq0 htq hiq,
        Or.inl (by rw [hp'])⟩
    · have hq' := singleton_positive_shape q (3 : Fin 6) hpos.2 htq hiq
      exact ⟨p, pair_zero_or_shape p (1 : Fin 6) 5 (by simp) hpos.1 hp0 htp hip,
        Or.inr (by rw [hq'])⟩
  obtain ⟨χ, hχ, hj⟩ := hcore
  have hci : formulaInputs (.or p q) = {1, 3, 5} := by
    rcases hj with heq | heq <;> rw [heq]
    all_goals
      rcases hχ with hχ | hχ <;>
        simp [hχ, formulaInputs, Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]
  have hcl : (DMFormula.or p q).leaves = 3 := by rw [← htc, hci] <;> simp
  have hcor : orNodes (.or p q) = 1 := by simp [orNodes, hp0, hq0]
  obtain ⟨i, hiφ⟩ := one_and_extension (.or p q) φ hp hoc (by omega) (by omega)
  have heq := andJoin_inputs φ (.lit i true) (.or p q) hiφ
  have heq' : ({0, 1, 3, 5} : Finset ℕ) = {i.val} ∪ {1, 3, 5} := by
    change formulaInputs φ = {i.val} ∪ formulaInputs (.or p q) at heq
    simpa only [hi, hci] using heq
  have hmem : 0 ∈ ({i.val} ∪ {1, 3, 5} : Finset ℕ) := by rw [← heq']; simp
  have hiv : i.val = 0 := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hii : i = (0 : Fin 6) := Fin.ext hiv
  exact ⟨χ, .or p q, hχ, hj, by simpa only [hii] using hiφ⟩

lemma K_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x)
    (hthree : (coneGates 6 gs o).card = 3) :
    ∃ u v : ℕ, BinaryAt gs u .and 1 5 ∧ BinaryAt gs v .or 3 u ∧
      BinaryAt gs o .and 0 v := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {0, 1, 3, 5} (K_inputs_subset gs o ho hf) (by simp [hthree])
  obtain ⟨χ, ψ, hχ, hψ, hφ⟩ := K_formula_shape φ hp hi (by simpa using hl)
    (fun x hx => (he x hx).trans (hf x hx))
  obtain ⟨a, v, hroot, ha, hv⟩ := follows_andJoin gs o φ (.lit 0 true) ψ hw hφ
  obtain ⟨d, u, hv', hd, hu⟩ := follows_orJoin gs v ψ (.lit 3 true) χ hv hψ
  obtain ⟨b, f, hu', hb, hf'⟩ := follows_andJoin gs u χ (.lit 1 true) (.lit 5 true) hu hχ
  have ha' : a = 0 := ha.1
  have hd' : d = 3 := hd.1
  have hb' : b = 1 := hb.1
  have hf'' : f = 5 := hf'.1
  exact ⟨u, v, by simpa only [hb', hf''] using hu',
    by simpa only [hd'] using hv', by simpa only [ha'] using hroot⟩

lemma K_wiring_cone (gs : List Gate) (o u v : ℕ)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) (z : ℕ) :
    z ∈ Cone 6 gs o ↔
      z = o ∨ z = v ∨ z = u ∨ z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 5 := by
  rw [binaryAt_cone_iff gs o .and 0 v hw z,
    binaryAt_cone_iff gs v .or 3 u hv z,
    binaryAt_cone_iff gs u .and 1 5 hu z,
    cone_input_eq 6 gs 0 (by omega), cone_input_eq 6 gs 1 (by omega),
    cone_input_eq 6 gs 3 (by omega), cone_input_eq 6 gs 5 (by omega)]
  simp only [Set.mem_singleton_iff]
  tauto

lemma K_wiring_gate_set (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) : coneGates 6 gs o = {u, v, o} := by
  have hun := hu.1
  have hvn := hv.1
  have hon := hw.1
  ext z
  rw [mem_coneGates 6 gs o z ho, K_wiring_cone gs o u v hu hv hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma K_wiring_values (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD u false = (x.getD 1 false && x.getD 5 false) ∧
    (run gs x).getD v false = PValue x ∧ (run gs x).getD o false = K x := by
  have hub : u < 6 + gs.length := hv.2.2.1.trans (hw.2.2.1.trans ho)
  have hvb : v < 6 + gs.length := hw.2.2.1.trans ho
  have heU := binaryAt_run gs u .and 1 5 hu hub (Or.inl rfl) x hx
  have hU : (run gs x).getD u false = (x.getD 1 false && x.getD 5 false) := by
    rw [run_input gs x 1 (by omega), run_input gs x 5 (by omega)] at heU
    simpa [GateOp.eval] using heU
  have heV := binaryAt_run gs v .or 3 u hv hvb (Or.inr rfl) x hx
  have hV : (run gs x).getD v false = PValue x := by
    rw [run_input gs x 3 (by omega), hU] at heV
    simpa [PValue, GateOp.eval] using heV
  refine ⟨hU, hV, ?_⟩
  have heK := binaryAt_run gs o .and 0 v hw ho (Or.inl rfl) x hx
  rw [run_input gs x 0 (by omega), hV] at heK
  simpa [K, PValue, GateOp.eval] using heK

lemma K_three_extension_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = H x)
    (hthree : (coneGates 6 gs o).card = 3) : 7 ≤ gs.length := by
  obtain ⟨u, v, hu, hv, hw⟩ := K_minimum_wiring gs hg o ho hK hthree
  let A := coneGates 6 gs o
  let B := stopBoundary 6 gs A q
  have hA : A = {u, v, o} := K_wiring_gate_set gs o u v ho hu hv hw
  have he := K_wiring_values gs o u v ho hu hv hw
  have hit (k : ℕ) (x : List Bool) (D : Finset ℕ)
      (hx : x.length = 6) (h0 : H x = false) (h1 : H (x.set k true) = true)
      (hU : u ∈ D ∨ (x.getD 1 false && x.getD 5 false) =
        ((x.set k true).getD 1 false && (x.set k true).getD 5 false))
      (hV : v ∈ D ∨ PValue x = PValue (x.set k true))
      (hO : o ∈ D ∨ K x = K (x.set k true)) :
      ∃ w ∈ B, w ∈ insert k D := by
    apply stop_hit_of_set 6 gs A q k hq H hH x hx h0 h1 D
    intro w hwA hwD
    have hy : (x.set k true).length = 6 := by simp [hx]
    rw [hA] at hwA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl | rfl
    · exact (he x hx).1.trans ((hU.resolve_left hwD).trans (he _ hy).1.symm)
    · exact (he x hx).2.1.trans ((hV.resolve_left hwD).trans (he _ hy).2.1.symm)
    · exact (he x hx).2.2.trans ((hO.resolve_left hwD).trans (he _ hy).2.2.symm)
  obtain ⟨a, ha, ha'⟩ := hit 0 [false, true, false, false, true, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨b, hb, hb'⟩ := hit 1 [true, false, false, false, true, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨e, heB, he'⟩ := hit 4 [true, true, false, false, false, false] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨d, hd, hd'⟩ := hit 3 [true, true, false, false, false, true] ∅
    rfl rfl rfl (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨f, hf, hf'⟩ := hit 5 [true, true, false, true, false, false] {u}
    rfl rfl rfl (Or.inl (by simp)) (Or.inr rfl) (Or.inr rfl)
  have ha0 : a = 0 := by simpa using ha'
  have hb1 : b = 1 := by simpa using hb'
  have he4 : e = 4 := by simpa using he'
  have hd3 : d = 3 := by simpa using hd'
  have hf5 : f = 5 ∨ f = u := by simpa using hf'
  have hun := hu.1
  have hfixed : ({0, 1, 3, 4, f} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · simpa only [ha0] using ha
    · simpa only [hb1] using hb
    · simpa only [hd3] using hd
    · simpa only [he4] using heB
    · exact hf
  have hcard : 5 ≤ B.card := by
    have hf0 : (0 : ℕ) ≠ f := by omega
    have hf1 : (1 : ℕ) ≠ f := by omega
    have hf3 : (3 : ℕ) ≠ f := by omega
    have hf4 : (4 : ℕ) ≠ f := by omega
    simpa [hf0, hf1, hf3, hf4] using Finset.card_le_card hfixed
  have hupper := stop_boundary_total_bound 6 gs hg A (coneGates_subset_range 6 gs o ho) q hq
  change B.card + (coneGates 6 gs o).card ≤ gs.length + 1 at hupper
  omega

lemma HK_six_gate_K_cone_four (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hsize : gs.length ≤ 6) : (coneGates 6 gs q).card = 4 := by
  have hm := binaryList_mono gs hg
  have hupper := HKJ_six_gate_auxiliary_cone_small gs hg hb o q ho hq hH K (Or.inl rfl) hK hsize
  have hlower := K_cone_lower gs hm q hq hK
  have hnot : (coneGates 6 gs q).card ≠ 3 := by
    intro heq
    have h := K_three_extension_lower gs hm q o hq ho hK hH heq
    omega
  omega

lemma formulaInput_in_term {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) (k : ℕ) (hk : k ∈ formulaInputs φ) :
    ∃ s ∈ formulaTerms φ, k ∈ s := by
  induction φ with
  | lit i b => exact ⟨{i.val}, by simp [formulaTerms], hk⟩
  | and φ ψ ihφ ihψ =>
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      rcases Finset.mem_union.mp hk with hk | hk
      · obtain ⟨s, hs, hks⟩ := ihφ htφ hk
        obtain ⟨t, ht⟩ := Finset.card_pos.mp
          (show 0 < (formulaTerms ψ).card by have h := orNodes_bound ψ htψ; omega)
        exact ⟨s ∪ t, (mem_formulaTerms_and φ ψ _).mpr ⟨s, hs, t, ht, rfl⟩,
          Finset.mem_union.mpr (Or.inl hks)⟩
      · obtain ⟨t, ht, hkt⟩ := ihψ htψ hk
        obtain ⟨s, hs⟩ := Finset.card_pos.mp
          (show 0 < (formulaTerms φ).card by have h := orNodes_bound φ htφ; omega)
        exact ⟨s ∪ t, (mem_formulaTerms_and φ ψ _).mpr ⟨s, hs, t, ht, rfl⟩,
          Finset.mem_union.mpr (Or.inr hkt)⟩
  | or φ ψ ihφ ihψ =>
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      rcases Finset.mem_union.mp hk with hk | hk
      · obtain ⟨s, hs, hks⟩ := ihφ htφ hk
        exact ⟨s, Finset.mem_union.mpr (Or.inl hs), hks⟩
      · obtain ⟨s, hs, hks⟩ := ihψ htψ hk
        exact ⟨s, Finset.mem_union.mpr (Or.inr hs), hks⟩

lemma tight_formula_variable_essential {n : ℕ} (φ : DMFormula n) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves) (k : ℕ) (hk : k ∈ formulaInputs φ) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      (∀ i < n, i ≠ k → x.getD i false = y.getD i false) ∧
      φ.eval (fun i => x.getD i.val false) ≠ φ.eval (fun i => y.getD i.val false) := by
  obtain ⟨s, hs, hks⟩ := formulaInput_in_term φ ht k hk
  refine ⟨setInput n s, setInput n (s.erase k), by simp [setInput], by simp [setInput], ?_, ?_⟩
  · intro i hi hik
    rw [getD_setInput n s i hi, getD_setInput n (s.erase k) i hi]
    simp [Finset.mem_erase, hik]
  · have hone : φ.eval (fun i => (setInput n s).getD i.val false) = true := by
      rw [formula_eval_setInput]
      apply (formulaTerms_eval φ hp (fun i => decide (i ∈ s))).mpr
      exact ⟨s, hs, fun i hi => by simpa using hi⟩
    have hzero : φ.eval (fun i => (setInput n (s.erase k)).getD i.val false) ≠ true := by
      rw [formula_eval_setInput]
      intro h
      obtain ⟨t, ht', hts⟩ :=
        (formulaTerms_eval φ hp (fun i => decide (i ∈ s.erase k))).mp h
      have hsub : t ⊆ s.erase k := by
        intro i hi
        simpa using hts i hi
      have heq : t = s := formulaTerms_reduced φ ht t ht' s hs
        (fun i hi => (Finset.mem_erase.mp (hsub hi)).2)
      have hk' := hsub (by simpa only [heq] using hks)
      exact (Finset.mem_erase.mp hk').1 rfl
    intro heq
    exact hzero (heq.symm.trans hone)

lemma saturated_cone_variable_essential (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (o : ℕ) (ho : o < n + gs.length)
    (hsat : (coneInputs n gs o).card = (coneGates n gs o).card + 1)
    (k : ℕ) (hk : k ∈ coneInputs n gs o) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      (∀ i < n, i ≠ k → x.getD i false = y.getD i false) ∧
      (run gs x).getD o false ≠ (run gs y).getD o false := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs n gs hg o ho
    (coneInputs n gs o) (Finset.Subset.refl _) hsat
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := tight_formula_variable_essential φ hp
    (by rw [hi, hl]) k (by simpa only [hi] using hk)
  refine ⟨x, y, hx, hy, hxy, ?_⟩
  simpa only [he x hx, he y hy] using hne

lemma K_four_inputs (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x)
    (hfour : (coneGates 6 gs o).card = 4) :
    coneInputs 6 gs o = {0, 1, 3, 5} := by
  have hsub := K_inputs_subset gs o ho hK
  apply Finset.Subset.antisymm _ hsub
  intro k hk
  by_contra hnot
  have hbig : insert k ({0, 1, 3, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hk
    · exact hsub hi
  have hlower : 5 ≤ (coneInputs 6 gs o).card := by
    simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hbig
  have hupper := cone_card_bound 6 gs hg o ho
  have hsat : (coneInputs 6 gs o).card = (coneGates 6 gs o).card + 1 := by omega
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := saturated_cone_variable_essential 6 gs hg o ho hsat k hk
  apply hne
  rw [hK x hx, hK y hy]
  have h0 : (0 : ℕ) ≠ k := by intro heq; apply hnot; simp [← heq]
  have h1 : (1 : ℕ) ≠ k := by intro heq; apply hnot; simp [← heq]
  have h3 : (3 : ℕ) ≠ k := by intro heq; apply hnot; simp [← heq]
  have h5 : (5 : ℕ) ≠ k := by intro heq; apply hnot; simp [← heq]
  simp only [K, hxy 0 (by omega) h0, hxy 1 (by omega) h1,
    hxy 3 (by omega) h3, hxy 5 (by omega) h5]

lemma K_four_avoids (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x)
    (hfour : (coneGates 6 gs o).card = 4) :
    2 ∉ Cone 6 gs o ∧ 4 ∉ Cone 6 gs o := by
  have hi := K_four_inputs gs hg o ho hK hfour
  constructor
  · intro h
    have hm := (mem_coneInputs 6 gs o 2 ho).mpr ⟨h, by omega⟩
    simp [hi] at hm
  · intro h
    have hm := (mem_coneInputs 6 gs o 4 ho).mpr ⟨h, by omega⟩
    simp [hi] at hm

def RefAvoid (k : ℕ) : Bool ⊕ ℕ → Prop
  | .inl _ => True
  | .inr i => i ≠ k

def AvoidInput (k : ℕ) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, k ∉ g.inputs

lemma avoidInput_append (k : ℕ) (gs hs : List Gate) :
    AvoidInput k (gs ++ hs) ↔ AvoidInput k gs ∧ AvoidInput k hs := by
  simp only [AvoidInput, List.mem_append, or_imp, forall_and]

lemma reducePair_avoids (k n : ℕ) (a : Bool) (r s : Bool ⊕ ℕ)
    (hkn : k < n) (hr : RefAvoid k r) (hs : RefAvoid k s) :
    AvoidInput k (reducePair a n r s).1 ∧
      RefAvoid k (reducePair a n r s).2 := by
  cases r with
  | inl b =>
      simp only [reducePair]
      split_ifs <;> simp_all [AvoidInput, RefAvoid]
  | inr i =>
      cases s with
      | inl b =>
          have hi : i ≠ k := hr
          simp only [reducePair]
          split_ifs <;> simp [AvoidInput, RefAvoid, hi]
      | inr j =>
          have hi : i ≠ k := hr
          have hj : j ≠ k := hs
          by_cases hij : i = j
          · simp [reducePair, hij, AvoidInput, RefAvoid, hj]
          · have hn : n ≠ k := by omega
            simp [reducePair, hij, AvoidInput, RefAvoid, Ne.symm hi, Ne.symm hj, hn]

lemma reduceRefs_avoids (k n : ℕ) (a : Bool) (rs : List (Bool ⊕ ℕ))
    (hkn : k < n) (hr : ∀ r ∈ rs, RefAvoid k r) :
    AvoidInput k (reduceRefs a n rs).1 ∧
      RefAvoid k (reduceRefs a n rs).2 := by
  cases rs with
  | nil => simp [reduceRefs, AvoidInput, RefAvoid]
  | cons r rs =>
      cases rs with
      | nil => exact ⟨by simp [reduceRefs, AvoidInput], hr r (by simp)⟩
      | cons s rs =>
          cases rs with
          | nil =>
              exact reducePair_avoids k n a r s hkn (hr r (by simp)) (hr s (by simp))
          | cons t ts => simp [reduceRefs, AvoidInput, RefAvoid]

lemma emitGate_avoids (k n : ℕ) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hkn : k < n) (hρ : ∀ i ∈ g.inputs, RefAvoid k (ρ i)) :
    AvoidInput k (emitGate n ρ g).1 ∧ RefAvoid k (emitGate n ρ g).2 := by
  apply reduceRefs_avoids k n (andFlag g.op) (g.inputs.map ρ) hkn
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact hρ i hi

lemma compact_avoids (m n k : ℕ) (gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (hb : BackList m gs) (hkn : k < n)
    (hρ : ∀ i < m, RefAvoid k (ρ i)) :
    AvoidInput k (compact m n gs ρ).1 ∧
      ∀ i < m + gs.length, RefAvoid k ((compact m n gs ρ).2 i) := by
  induction gs generalizing m n ρ with
  | nil =>
      exact ⟨by simp [compact, AvoidInput], by simpa [compact] using hρ⟩
  | cons g gs ih =>
      obtain ⟨hbg, hbgs⟩ := hb
      let e := emitGate n ρ g
      have he := emitGate_avoids k n ρ g hkn (fun i hi => hρ i (hbg i hi))
      have hρ' : ∀ i < m + 1, RefAvoid k (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa using he.2
        · rw [Function.update_of_ne him]
          exact hρ i (by omega)
      have ht := ih (m + 1) (n + e.1.length) (Function.update ρ m e.2)
        hbgs (by omega) hρ'
      refine ⟨(avoidInput_append k e.1 _).mpr ⟨he.1, ht.1⟩, ?_⟩
      intro i hi
      exact ht.2 i (by simp only [List.length_cons] at hi; omega)

lemma restrictGates_avoids (n k : ℕ) (gs : List Gate) (b : Bool)
    (hb : BackList n gs) (hk : k < n) :
    AvoidInput k (restrictGates n gs k b).1 ∧
      ∀ i < n + gs.length, RefAvoid k ((restrictGates n gs k b).2 i) := by
  apply compact_avoids n n k gs (fixInputRef k b) hb hk
  intro i hi
  by_cases hik : i = k
  · subst i
    simp [fixInputRef, RefAvoid]
  · simp [fixInputRef, Function.update_of_ne hik, RefAvoid, hik]

lemma avoidInput_clean (n k : ℕ) (gs : List Gate) (o : ℕ)
    (ha : AvoidInput k gs) (ho : o ≠ k) : Clean n k gs o := by
  refine ⟨{w | w ≠ k}, ho, fun w hw _ => hw, ?_⟩
  intro w hw hn g hg i hi hiw
  have hmem : g ∈ gs := List.mem_of_getElem? hg
  exact fun hik => ha g hmem (hik ▸ hi)

lemma restrict_two_outputs_clean (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (k : ℕ) (b : Bool) (hk : k < n)
    (o q : ℕ) (ho : o < n + gs.length) (hq : q < n + gs.length)
    (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs (x.set k b)).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs (x.set k b)).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ hs : List Gate, ∃ o' q' : ℕ,
      BinaryList hs ∧ BackList n hs ∧ hs.length + removableCount k gs ≤ gs.length ∧
      AvoidInput k hs ∧ Clean n k hs o' ∧ Clean n k hs q' ∧
      o' < n + hs.length ∧ q' < n + hs.length ∧
      (∀ x : List Bool, x.length = n → (run hs x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run hs x).getD q' false = h x) := by
  let t := restrictGates n gs k b
  have ht := restrictGates_spec n gs hg hb k b hk
  have ha := restrictGates_avoids n k gs b hb hk
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n t.1 (t.2 o) f
    (ht.2.2.2.1 o ho) (fun x hx => (ht.2.2.2.2 x hx o ho).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n t.1 (t.2 q) h
    (ht.2.2.2.1 q hq) (fun x hx => (ht.2.2.2.2 x hx q hq).trans (hh x hx)) hhn
  have hoa : o' ≠ k := by
    have h := ha.2 o ho
    change RefAvoid k (t.2 o) at h
    simpa [hro, RefAvoid] using h
  have hqa : q' ≠ k := by
    have h := ha.2 q hq
    change RefAvoid k (t.2 q) at h
    simpa [hrq, RefAvoid] using h
  exact ⟨t.1, o', q', ht.1, ht.2.1, ht.2.2.1, ha.1,
    avoidInput_clean n k t.1 o' ha.1 hoa, avoidInput_clean n k t.1 q' ha.1 hqa,
    ho', hq', hfo, hhq⟩

lemma H_restrict_c (x : List Bool) (hx : x.length = 6) (b : Bool) :
    H (x.set 2 b) = H x := by
  simp [H, getD_set_entry x 2 b (by omega)]

lemma K_restrict_c (x : List Bool) (hx : x.length = 6) (b : Bool) :
    K (x.set 2 b) = K x := by
  simp [K, getD_set_entry x 2 b (by omega)]

lemma J_restrict_c (x : List Bool) (hx : x.length = 6) (b : Bool) :
    J (x.set 2 b) = J x := by
  simp [J, getD_set_entry x 2 b (by omega)]

lemma H_nonconstant : ∃ x y : List Bool,
    x.length = 6 ∧ y.length = 6 ∧ H x ≠ H y := by
  exact ⟨[false, false, false, false, false, false],
    [true, true, false, false, true, false], rfl, rfl, by simp [H]⟩

lemma KJ_nonconstant (L : List Bool → Bool) (hL : L = K ∨ L = J) :
    ∃ x y : List Bool, x.length = 6 ∧ y.length = 6 ∧ L x ≠ L y := by
  refine ⟨[false, false, false, false, false, false],
    [true, false, false, true, false, false], rfl, rfl, ?_⟩
  rcases hL with rfl | rfl <;> simp [K, J]

lemma HKJ_clean_reduction (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      BinaryList ts ∧ BackList 6 ts ∧ ts.length ≤ gs.length ∧
      AvoidInput 2 ts ∧ Clean 6 2 ts o' ∧ Clean 6 2 ts q' ∧
      o' < 6 + ts.length ∧ q' < 6 + ts.length ∧
      (∀ x : List Bool, x.length = 6 → (run ts x).getD o' false = H x) ∧
      (∀ x : List Bool, x.length = 6 → (run ts x).getD q' false = L x) := by
  have hf (x : List Bool) (hx : x.length = 6) :
      (run gs (x.set 2 false)).getD o false = H x := by
    rw [hH _ (by simp [hx]), H_restrict_c x hx]
  have hh (x : List Bool) (hx : x.length = 6) :
      (run gs (x.set 2 false)).getD q false = L x := by
    rw [houtput _ (by simp [hx])]
    rcases hL with rfl | rfl
    · exact K_restrict_c x hx false
    · exact J_restrict_c x hx false
  obtain ⟨ts, o', q', ht, htb, hsize, ha, hoc, hqc, ho', hq', hfo, hhq⟩ :=
    restrict_two_outputs_clean 6 gs hg hb 2 false (by omega) o q ho hq H L hf hh
      H_nonconstant (KJ_nonconstant L hL)
  exact ⟨ts, o', q', ht, htb, by omega, ha, hoc, hqc, ho', hq', hfo, hhq⟩

lemma HKJ_lower_of_clean_nested
    (hnested : ∀ (ts : List Gate), BinaryList ts → BackList 6 ts →
      ∀ o q : ℕ, o < 6 + ts.length → q < 6 + ts.length → Clean 6 2 ts o →
      (∀ x : List Bool, x.length = 6 → (run ts x).getD o false = H x) →
      ∀ L : List Bool → Bool, (L = K ∨ L = J) →
      (∀ x : List Bool, x.length = 6 → (run ts x).getD q false = L x) →
      q ∈ Cone 6 ts o → q < o → ts.length ≤ 6 → False)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) :
    7 ≤ gs.length := by
  by_contra hsize
  have hsmall : gs.length ≤ 6 := by omega
  obtain ⟨ts, o', q', ht, htb, hcount, ha, hoc, hqc, ho', hq', hH', hL'⟩ :=
    HKJ_clean_reduction gs hg hb o q ho hq hH L hL houtput
  have hts : ts.length ≤ 6 := by omega
  obtain ⟨hlen, hcone, hqo, hlt⟩ :=
    HKJ_six_gate_nested ts ht htb o' q' ho' hq' hH' L hL hL' hts
  exact hnested ts ht htb o' q' ho' hq' hoc hH' L hL hL' hqo hlt hts

lemma bool_eq_of_true_iff (a b : Bool) (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

lemma F_restrict_c_false (x : List Bool) (hx : x.length = 6) :
    F (x.set 2 false) = H x := by
  apply bool_eq_of_true_iff
  simp [F, H, getD_set_entry x 2 false (by omega), -List.getD_eq_getElem?_getD,
    Bool.and_eq_true, Bool.or_eq_true] <;> tauto

lemma F_restrict_c_true (x : List Bool) (hx : x.length = 6) :
    F (x.set 2 true) = J x := by
  apply bool_eq_of_true_iff
  simp [F, J, getD_set_entry x 2 true (by omega), -List.getD_eq_getElem?_getD,
    Bool.and_eq_true, Bool.or_eq_true] <;> tauto

lemma K_implies_J (x : List Bool) (h : K x = true) : J x = true := by
  simp only [K, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [J, Bool.and_eq_true, Bool.or_eq_true]
  tauto

lemma J_not_K_coordinates (x : List Bool) (hj : J x = true) (hk : K x = false) :
    x.getD 0 false = true ∧ x.getD 1 false = true ∧
    x.getD 3 false = false ∧ x.getD 4 false = true ∧ x.getD 5 false = false := by
  have ha := (Bool.and_eq_true_iff.mp hj).1
  have hd : x.getD 3 false = false := by
    cases hd : x.getD 3 false with
    | false => rfl
    | true => simp [K, ha, hd, -List.getD_eq_getElem?_getD] at hk
  have hbe : x.getD 1 false = true ∧
      (x.getD 4 false = true ∨ x.getD 5 false = true) := by
    simpa [J, ha, hd, Bool.and_eq_true, Bool.or_eq_true, -List.getD_eq_getElem?_getD] using hj
  have hf : x.getD 5 false = false := by
    cases hf : x.getD 5 false with
    | false => rfl
    | true => simp [K, ha, hbe.1, hf, -List.getD_eq_getElem?_getD] at hk
  have he : x.getD 4 false = true := hbe.2.resolve_right (by rw [hf]; decide)
  exact ⟨ha, hbe.1, hd, he, hf⟩

lemma list_eq_of_getD (x y : List Bool) (hlen : x.length = y.length)
    (hget : ∀ i < x.length, x.getD i false = y.getD i false) : x = y := by
  apply List.ext_getElem hlen
  intro i hi hj
  have h := hget i hi
  simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h

lemma J_not_K_point (x : List Bool) (hx : x.length = 6)
    (hj : J x = true) (hk : K x = false) :
    x.set 2 false = setInput 6 {0, 1, 4} := by
  obtain ⟨ha, hb, hd, he, hf⟩ := J_not_K_coordinates x hj hk
  apply list_eq_of_getD _ _ (by simp [hx, setInput])
  intro i hi
  have hi6 : i < 6 := by simpa [hx] using hi
  rw [getD_set_entry x 2 false (by omega), getD_setInput 6 {0, 1, 4} i hi6]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha, hb, hd, he, hf, -List.getD_eq_getElem?_getD]

lemma cofactor_coefficient_K_or_J (D : List Bool → Bool)
    (hmono : ∀ x y : List Bool, x.length = 6 → y.length = 6 →
      (∀ i < 6, x.getD i false = true → y.getD i false = true) →
      D x = true → D y = true)
    (hfree : ∀ x : List Bool, x.length = 6 → D (x.set 2 false) = D x)
    (hjoin : ∀ x : List Bool, x.length = 6 → (H x || D x) = J x) :
    (∀ x : List Bool, x.length = 6 → D x = K x) ∨
      (∀ x : List Bool, x.length = 6 → D x = J x) := by
  have hupper (x : List Bool) (hx : x.length = 6) (hd : D x = true) : J x = true := by
    rw [← hjoin x hx, hd]
    simp
  have had : D (setInput 6 {0, 3}) = true := by
    have h := hjoin (setInput 6 {0, 3}) (by simp [setInput])
    change (false || D _) = true at h
    exact h
  have habf : D (setInput 6 {0, 1, 5}) = true := by
    have h := hjoin (setInput 6 {0, 1, 5}) (by simp [setInput])
    change (false || D _) = true at h
    exact h
  have hlower (x : List Bool) (hx : x.length = 6) (hk : K x = true) : D x = true := by
    obtain ⟨ha, hrest⟩ := Bool.and_eq_true_iff.mp hk
    rcases Bool.or_eq_true_iff.mp hrest with hd | hbf
    · apply hmono (setInput 6 {0, 3}) x (by simp [setInput]) hx _ had
      intro i hi hit
      rw [getD_setInput 6 {0, 3} i hi] at hit
      have him : i = 0 ∨ i = 3 := by simpa using hit
      rcases him with rfl | rfl
      · exact ha
      · exact hd
    · obtain ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hbf
      apply hmono (setInput 6 {0, 1, 5}) x (by simp [setInput]) hx _ habf
      intro i hi hit
      rw [getD_setInput 6 {0, 1, 5} i hi] at hit
      have him : i = 0 ∨ i = 1 ∨ i = 5 := by simpa using hit
      rcases him with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hf
  have hexcept (x : List Bool) (hx : x.length = 6) (hj : J x = true) (hk : K x = false) :
      D x = D (setInput 6 {0, 1, 4}) := by
    rw [← hfree x hx, J_not_K_point x hx hj hk]
  cases hp : D (setInput 6 {0, 1, 4}) with
  | false =>
      left
      intro x hx
      apply bool_eq_of_true_iff
      constructor
      · intro hd
        cases hk : K x with
        | true => rfl
        | false =>
            have he := hexcept x hx (hupper x hx hd) hk
            rw [hd, hp] at he
            contradiction
      · exact hlower x hx
  | true =>
      right
      intro x hx
      apply bool_eq_of_true_iff
      constructor
      · exact hupper x hx
      · intro hj
        cases hk : K x with
        | true => exact hlower x hx hk
        | false => exact (hexcept x hx hj hk).trans hp

lemma clean_wire_coefficient_K_or_J (gs : List Gate) (hg : MonoList gs) (w : ℕ)
    (hclean : Clean 6 2 gs w)
    (hjoin : ∀ x : List Bool, x.length = 6 → (H x || (run gs x).getD w false) = J x) :
    (∀ x : List Bool, x.length = 6 → (run gs x).getD w false = K x) ∨
      (∀ x : List Bool, x.length = 6 → (run gs x).getD w false = J x) := by
  apply cofactor_coefficient_K_or_J (fun x => (run gs x).getD w false) _ _ hjoin
  · intro x y hx hy hxy hd
    exact run_mono gs hg x y (by omega) (by simpa only [hx] using hxy) w hd
  · intro x hx
    apply run_agree_clean 6 2 gs w hclean (x.set 2 false) x (by simp [hx]) hx
    intro i hi hik
    rw [getD_set_entry x 2 false (by omega), if_neg hik]

def chainValue : List (Bool × Bool) → Bool → Bool
  | [], c => c
  | (a, u) :: ss, c => chainValue ss (binaryValue a c u)

def chainCoefficient : List (Bool × Bool) → Bool
  | [] => true
  | (a, u) :: ss => if a then u && chainCoefficient ss else chainCoefficient ss

lemma chainValue_coefficient (ss : List (Bool × Bool)) (c : Bool) :
    chainValue ss c = (chainValue ss false || (c && chainCoefficient ss)) := by
  induction ss generalizing c with
  | nil => simp [chainValue, chainCoefficient]
  | cons p ss ih =>
      obtain ⟨a, u⟩ := p
      simp only [chainValue]
      rw [ih (binaryValue a c u), ih (binaryValue a false u)]
      apply bool_eq_of_true_iff
      cases a <;>
        simp [chainCoefficient, binaryValue, Bool.and_eq_true, Bool.or_eq_true] <;> tauto

def JointHKJLower : Prop :=
  ∀ (gs : List Gate), MonoList gs → BackList 6 gs →
    ∀ o q : ℕ, o < 6 + gs.length → q < 6 + gs.length →
    (∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) →
    ∀ L : List Bool → Bool, (L = K ∨ L = J) →
    (∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x) →
    7 ≤ gs.length

lemma cone_member_clean (n k : ℕ) (gs : List Gate) (o u : ℕ)
    (hclean : Clean n k gs o) (hu : u ∈ Cone n gs o) : Clean n k gs u := by
  apply (clean_iff_cone n k gs u).mpr
  intro w hw hwn
  exact (clean_iff_cone n k gs o).mp hclean w (cone_trans n gs o u hu hw) hwn

lemma two_cone_operands_extension (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : u ∈ Cone 6 gs o) (hv : v ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (hprod : ∀ x : List Bool, x.length = 6 →
      ((run gs x).getD u false && (run gs x).getD v false) = L x) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      MonoList ts ∧ BackList 6 ts ∧ ts.length ≤ (coneGates 6 gs o).card + 1 ∧
      o' < 6 + ts.length ∧ q' < 6 + ts.length ∧
      (∀ x : List Bool, x.length = 6 → (run ts x).getD o' false = H x) ∧
      (∀ x : List Bool, x.length = 6 → (run ts x).getD q' false = L x) := by
  obtain ⟨ps, ρ, hp, hpb, hsize, hvalid, heval⟩ := prune_cone 6 gs hg hb o ho
  let e := reducePair true (6 + ps.length) (ρ u) (ρ v)
  have he := reducePair_spec true (6 + ps.length) (ρ u) (ρ v) (hvalid u hu) (hvalid v hv)
  have hoc := cone_self 6 gs o
  have hρo := hvalid o hoc
  have hρo' : RefValid (6 + (ps ++ e.1).length) (ρ o) :=
    refValid_mono (6 + ps.length) _ (by simp only [List.length_append] <;> omega) (ρ o) hρo
  have hρq : RefValid (6 + (ps ++ e.1).length) e.2 := by
    simpa only [List.length_append, Nat.add_assoc] using he.2.2.2.1
  have hHo (x : List Bool) (hx : x.length = 6) :
      refValue (run (ps ++ e.1) x) (ρ o) = H x := by
    rw [run_append, refValue_run e.1 (run ps x) (ρ o)
      (by simpa [run_length, hx] using hρo)]
    exact (heval x hx o hoc).trans (hH x hx)
  have hLq (x : List Bool) (hx : x.length = 6) :
      refValue (run (ps ++ e.1) x) e.2 = L x := by
    rw [run_append]
    have h := he.2.2.2.2 (run ps x) (by simp [run_length, hx])
    change refValue (run e.1 (run ps x)) e.2 = _ at h
    rw [h]
    simp only [binaryValue, if_true, heval x hx u hu, heval x hx v hv]
    exact hprod x hx
  obtain ⟨o', ho', hro, hHo'⟩ :=
    ref_output_of_nonconstant 6 (ps ++ e.1) (ρ o) H hρo' hHo H_nonconstant
  obtain ⟨q', hq', hrq, hLq'⟩ :=
    ref_output_of_nonconstant 6 (ps ++ e.1) e.2 L hρq hLq (KJ_nonconstant L hL)
  refine ⟨ps ++ e.1, o', q',
    (monoList_append _ _).mpr ⟨binaryList_mono ps hp, he.1⟩,
    (backList_append _ _ _).mpr ⟨hpb, he.2.1⟩, ?_, ho', hq', hHo', hLq'⟩
  have hlen : e.1.length ≤ 1 := he.2.2.1
  simp only [List.length_append]
  omega

lemma two_cone_operands_impossible (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : u ∈ Cone 6 gs o) (hv : v ∈ Cone 6 gs o) (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hsize : (coneGates 6 gs o).card ≤ 5)
    (hjoin : ∀ x : List Bool, x.length = 6 →
      (H x || ((run gs x).getD u false && (run gs x).getD v false)) = J x) : False := by
  let D := fun x : List Bool => (run gs x).getD u false && (run gs x).getD v false
  have hDu := cone_member_clean 6 2 gs o u hc hu
  have hDv := cone_member_clean 6 2 gs o v hc hv
  have hfree (x : List Bool) (hx : x.length = 6) : D (x.set 2 false) = D x := by
    have heq (w : ℕ) (hw : Clean 6 2 gs w) :
        (run gs (x.set 2 false)).getD w false = (run gs x).getD w false := by
      apply run_agree_clean 6 2 gs w hw _ _ (by simp [hx]) hx
      intro i hi hik
      rw [getD_set_entry x 2 false (by omega), if_neg hik]
    dsimp [D]
    rw [heq u hDu, heq v hDv]
  have hmono (x y : List Bool) (hx : x.length = 6) (hy : y.length = 6)
      (hxy : ∀ i < 6, x.getD i false = true → y.getD i false = true)
      (hd : D x = true) : D y = true := by
    obtain ⟨hu', hv'⟩ := Bool.and_eq_true_iff.mp hd
    have hm := run_mono gs hg x y (by omega) (by simpa only [hx] using hxy)
    exact Bool.and_eq_true_iff.mpr ⟨hm u hu', hm v hv'⟩
  have hclass := cofactor_coefficient_K_or_J D hmono hfree hjoin
  have hex : ∃ L : List Bool → Bool, (L = K ∨ L = J) ∧
      ∀ x : List Bool, x.length = 6 → D x = L x := by
    rcases hclass with hK | hJ
    · exact ⟨K, Or.inl rfl, hK⟩
    · exact ⟨J, Or.inr rfl, hJ⟩
  obtain ⟨L, hL, hprod⟩ := hex
  obtain ⟨ts, o', q', ht, htb, hcount, ho', hq', hHo, hLq⟩ :=
    two_cone_operands_extension gs hg hb o u v ho hu hv hH L hL hprod
  have hlower := hjoint ts ht htb o' q' ho' hq' hHo L hL hLq
  omega

def chainAndWires : List (Bool × ℕ) → List ℕ
  | [] => []
  | (a, u) :: ss => if a then u :: chainAndWires ss else chainAndWires ss

def wireSteps (gs : List Gate) (ss : List (Bool × ℕ)) (x : List Bool) : List (Bool × Bool) :=
  ss.map fun p => (p.1, (run gs x).getD p.2 false)

lemma chainAndWires_mem (ss : List (Bool × ℕ)) (w : ℕ) (hw : w ∈ chainAndWires ss) :
    (true, w) ∈ ss := by
  revert hw
  induction ss with
  | nil => simp [chainAndWires]
  | cons p ss ih =>
      intro hw
      obtain ⟨a, u⟩ := p
      cases a with
      | false => exact List.mem_cons_of_mem _ (ih (by simpa [chainAndWires] using hw))
      | true =>
          have hm : w = u ∨ w ∈ chainAndWires ss := by simpa [chainAndWires] using hw
          rcases hm with rfl | hm
          · simp
          · exact List.mem_cons_of_mem _ (ih hm)

lemma chainAndWires_length_le (ss : List (Bool × ℕ)) :
    (chainAndWires ss).length ≤ ss.length := by
  induction ss with
  | nil => simp [chainAndWires]
  | cons p ss ih =>
      obtain ⟨a, u⟩ := p
      cases a <;> simp [chainAndWires] <;> omega

lemma chain_no_ands (gs : List Gate) (ss : List (Bool × ℕ))
    (hempty : chainAndWires ss = []) (x : List Bool) :
    chainValue (wireSteps gs ss x) true = true := by
  revert hempty
  induction ss with
  | nil => intro _; rfl
  | cons p ss ih =>
      intro hempty
      obtain ⟨a, u⟩ := p
      cases a with
      | false =>
          have ht : chainAndWires ss = [] := by simpa [chainAndWires] using hempty
          simpa [wireSteps, chainValue, binaryValue] using ih ht
      | true => simp [chainAndWires] at hempty

lemma chain_all_ands (gs : List Gate) (ss : List (Bool × ℕ))
    (hfull : (chainAndWires ss).length = ss.length) (x : List Bool) :
    chainValue (wireSteps gs ss x) false = false := by
  revert hfull
  induction ss with
  | nil => intro _; rfl
  | cons p ss ih =>
      intro hfull
      obtain ⟨a, u⟩ := p
      cases a with
      | false =>
          have hbound := chainAndWires_length_le ss
          simp only [chainAndWires, Bool.false_eq_true, if_false, List.length_cons] at hfull
          omega
      | true =>
          have ht : (chainAndWires ss).length = ss.length := by
            simpa [chainAndWires] using hfull
          simpa [wireSteps, chainValue, binaryValue] using ih ht

lemma chainCoefficient_wires (gs : List Gate) (ss : List (Bool × ℕ)) (x : List Bool) :
    chainCoefficient (wireSteps gs ss x) =
      (chainAndWires ss).all (fun i => (run gs x).getD i false) := by
  induction ss with
  | nil => rfl
  | cons p ss ih =>
      obtain ⟨a, u⟩ := p
      cases a with
      | false => simpa [wireSteps, chainAndWires, chainCoefficient] using ih
      | true =>
          simpa [wireSteps, chainAndWires, chainCoefficient] using
            congrArg (fun b => (run gs x).getD u false && b) ih

lemma wireSteps_set_clean (gs : List Gate) (ss : List (Bool × ℕ))
    (hclean : ∀ p ∈ ss, Clean 6 2 gs p.2) (x : List Bool) (hx : x.length = 6) (b : Bool) :
    wireSteps gs ss (x.set 2 b) = wireSteps gs ss x := by
  apply List.map_congr_left
  intro p hp
  apply congrArg (fun z : Bool => (p.1, z))
  apply run_agree_clean 6 2 gs p.2 (hclean p hp) _ _ (by simp [hx]) hx
  intro i hi hik
  rw [getD_set_entry x 2 b (by omega), if_neg hik]

lemma chain_F_cofactors (gs : List Gate) (ss : List (Bool × ℕ))
    (hclean : ∀ p ∈ ss, Clean 6 2 gs p.2)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x)
    (x : List Bool) (hx : x.length = 6) :
    chainValue (wireSteps gs ss x) false = H x ∧
      chainValue (wireSteps gs ss x) true = J x := by
  have hzero := hchain (x.set 2 false) (by simp [hx])
  have hone := hchain (x.set 2 true) (by simp [hx])
  rw [wireSteps_set_clean gs ss hclean x hx false,
    getD_set_entry x 2 false (by omega), if_pos rfl, F_restrict_c_false x hx] at hzero
  rw [wireSteps_set_clean gs ss hclean x hx true,
    getD_set_entry x 2 true (by omega), if_pos rfl, F_restrict_c_true x hx] at hone
  exact ⟨hzero, hone⟩

lemma chain_F_coefficient_length (gs : List Gate) (ss : List (Bool × ℕ))
    (hlen : ss.length ≤ 3) (hclean : ∀ p ∈ ss, Clean 6 2 gs p.2)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x) :
    1 ≤ (chainAndWires ss).length ∧ (chainAndWires ss).length ≤ 2 := by
  have hne : chainAndWires ss ≠ [] := by
    intro he
    have h := (chain_F_cofactors gs ss hclean hchain
      [false, false, false, false, false, false] rfl).2
    rw [chain_no_ands gs ss he] at h
    simp [J] at h
  have hproper : (chainAndWires ss).length ≠ ss.length := by
    intro he
    have h := (chain_F_cofactors gs ss hclean hchain
      [true, true, false, false, true, false] rfl).1
    rw [chain_all_ands gs ss he] at h
    simp [H] at h
  have hbound := chainAndWires_length_le ss
  have hpos : 0 < (chainAndWires ss).length := List.length_pos_iff.mpr hne
  omega

lemma three_gate_chain_impossible (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o : ℕ) (ho : o < 6 + gs.length) (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hsize : (coneGates 6 gs o).card ≤ 5)
    (ss : List (Bool × ℕ)) (hlen : ss.length ≤ 3)
    (hinputs : ∀ p ∈ ss, p.2 ∈ Cone 6 gs o)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x) : False := by
  have hclean (p : Bool × ℕ) (hp : p ∈ ss) : Clean 6 2 gs p.2 :=
    cone_member_clean 6 2 gs o p.2 hc (hinputs p hp)
  obtain ⟨hpos, htwo⟩ := chain_F_coefficient_length gs ss hlen hclean hchain
  have hjoin (x : List Bool) (hx : x.length = 6) :
      (H x || (chainAndWires ss).all (fun i => (run gs x).getD i false)) = J x := by
    have hcf := chain_F_cofactors gs ss hclean hchain x hx
    have he := chainValue_coefficient (wireSteps gs ss x) true
    rw [hcf.1, hcf.2, Bool.true_and, chainCoefficient_wires] at he
    exact he.symm
  have hmem (w : ℕ) (hw : w ∈ chainAndWires ss) : w ∈ Cone 6 gs o :=
    hinputs (true, w) (chainAndWires_mem ss w hw)
  cases heq : chainAndWires ss with
  | nil => simp [heq] at hpos
  | cons u us =>
      cases us with
      | nil =>
          have hu : u ∈ Cone 6 gs o := hmem u (by simp [heq])
          apply two_cone_operands_impossible hjoint gs hg hb o u u ho hu hu hc hH hsize
          intro x hx
          simpa [heq] using hjoin x hx
      | cons v vs =>
          cases vs with
          | nil =>
              have hu : u ∈ Cone 6 gs o := hmem u (by simp [heq])
              have hv : v ∈ Cone 6 gs o := hmem v (by simp [heq])
              apply two_cone_operands_impossible hjoint gs hg hb o u v ho hu hv hc hH hsize
              intro x hx
              simpa [heq] using hjoin x hx
          | cons w ws => simp [heq] at htwo

lemma one_cone_operand_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o u : ℕ) (ho : o < 6 + gs.length) (hu : u ∈ Cone 6 gs o)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hjoin : ∀ x : List Bool, x.length = 6 →
      (H x || (run gs x).getD u false) = J x) :
    7 ≤ (coneGates 6 gs o).card := by
  have hclass := clean_wire_coefficient_K_or_J gs hg u
    (cone_member_clean 6 2 gs o u hc hu) hjoin
  have hex : ∃ L : List Bool → Bool, (L = K ∨ L = J) ∧
      ∀ x : List Bool, x.length = 6 → (run gs x).getD u false = L x := by
    rcases hclass with hK | hJ
    · exact ⟨K, Or.inl rfl, hK⟩
    · exact ⟨J, Or.inr rfl, hJ⟩
  obtain ⟨L, hL, hLu⟩ := hex
  obtain ⟨ts, o', q', ht, htb, hcount, ho', hq', hHo, hLq⟩ :=
    prune_cone_two_outputs 6 gs hg hb o u ho hu H L hH hLu H_nonconstant
      (KJ_nonconstant L hL)
  exact (hjoint ts (binaryList_mono ts ht) htb o' q' ho' hq' hHo L hL hLq).trans hcount

lemma chain_F_has_or (gs : List Gate) (ss : List (Bool × ℕ))
    (hclean : ∀ p ∈ ss, Clean 6 2 gs p.2)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x) :
    (chainAndWires ss).length < ss.length := by
  have hbound := chainAndWires_length_le ss
  have hne : (chainAndWires ss).length ≠ ss.length := by
    intro heq
    have h := (chain_F_cofactors gs ss hclean hchain
      [true, true, false, false, true, false] rfl).1
    rw [chain_all_ands gs ss heq] at h
    simp [H] at h
  omega

lemma two_gate_chain_cone_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o : ℕ) (ho : o < 6 + gs.length) (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (ss : List (Bool × ℕ)) (hlen : ss.length ≤ 2)
    (hinputs : ∀ p ∈ ss, p.2 ∈ Cone 6 gs o)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x) :
    7 ≤ (coneGates 6 gs o).card := by
  have hclean (p : Bool × ℕ) (hp : p ∈ ss) : Clean 6 2 gs p.2 :=
    cone_member_clean 6 2 gs o p.2 hc (hinputs p hp)
  obtain ⟨hpos, htwo⟩ := chain_F_coefficient_length gs ss (by omega) hclean hchain
  have hproper := chain_F_has_or gs ss hclean hchain
  have hone : (chainAndWires ss).length = 1 := by omega
  have hsingle : ∃ u : ℕ, chainAndWires ss = [u] := by
    cases heq : chainAndWires ss with
    | nil => simp [heq] at hone
    | cons u us =>
        cases us with
        | nil => exact ⟨u, rfl⟩
        | cons v vs => simp [heq] at hone
  obtain ⟨u, hu⟩ := hsingle
  have huc : u ∈ Cone 6 gs o :=
    hinputs (true, u) (chainAndWires_mem ss u (by simp [hu]))
  apply one_cone_operand_lower hjoint gs hg hb o u ho huc hc hH
  intro x hx
  have hcf := chain_F_cofactors gs ss hclean hchain x hx
  have he := chainValue_coefficient (wireSteps gs ss x) true
  rw [hcf.1, hcf.2, Bool.true_and, chainCoefficient_wires] at he
  simpa [hu] using he.symm

lemma F_c_in_cone (gs : List Gate) (q : ℕ)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x) :
    2 ∈ Cone 6 gs q :=
  essential_of_set 6 gs q 2 F hF
    [true, false, false, true, false, false] rfl rfl rfl

lemma F_output_gate (gs : List Gate) (q : ℕ)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x) : 6 ≤ q := by
  have hc := F_c_in_cone gs q hF
  have ha := essential_of_set 6 gs q 0 F hF
    [false, false, true, true, false, false] rfl rfl rfl
  by_contra hq
  have hsmall : q < 6 := by omega
  rw [cone_input_eq 6 gs q hsmall] at ha hc
  have hqa : 0 = q := ha
  have hqc : 2 = q := hc
  omega

lemma F_outside_clean_cone (gs : List Gate) (o q : ℕ) (hc : Clean 6 2 gs o)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x) :
    q ∉ Cone 6 gs o := by
  intro hq
  have hcq := cone_member_clean 6 2 gs o q hc hq
  exact (clean_iff_cone 6 2 gs q).mp hcq 2 (F_c_in_cone gs q hF) (by omega) rfl

lemma F_no_direct_c (gs : List Gate) (hg : MonoList gs) (q : ℕ)
    (hq : q < 6 + gs.length)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (g : Gate) (hget : gs[q - 6]? = some g) : 2 ∉ g.inputs := by
  intro huser
  have hqn := F_output_gate gs q hF
  have h := direct_input_comparable 6 gs hg q 2 hq hqn (by omega) g hget huser
  rcases h with h | h
  · have he := h [true, true, false, false, true, false] rfl
      (by rw [hF _ rfl] <;> rfl)
    rw [run_input _ _ _ (by simp)] at he
    contradiction
  · have he := h [false, false, true, false, false, false] rfl
      (by rw [run_input _ _ _ (by simp)] <;> rfl)
    rw [hF _ rfl] at he
    contradiction

lemma F_two_outside_lower (gs : List Gate) (hg : MonoList gs) (o q : ℕ)
    (ho : o < 6 + gs.length) (hq : q < 6 + gs.length) (hc : Clean 6 2 gs o)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x) :
    (coneGates 6 gs o).card + 2 ≤ gs.length := by
  classical
  let A := coneGates 6 gs o
  let B := Finset.Ico 6 (6 + gs.length) \ A
  have hA := coneGates_subset_range 6 gs o ho
  have hpart : B.card + A.card = gs.length := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card hA
  have hqn := F_output_gate gs q hF
  have hqo := F_outside_clean_cone gs o q hc hF
  have hqB : q ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hqn, hq⟩, ?_⟩
    intro hqa
    exact hqo ((mem_coneGates 6 gs o q ho).mp hqa).1
  obtain ⟨w, hwq, hwn, g, hget, hcuser, hcw⟩ :=
    cone_predecessor 6 gs q 2 (F_c_in_cone gs q hF) (by omega)
  have hwo : w ∉ Cone 6 gs o := by
    intro hwo
    have hccone := cone_closed 6 gs o w hwo hwn g hget 2 hcuser hcw
    exact (clean_iff_cone 6 2 gs o).mp hc 2 hccone (by omega) rfl
  have hwv := cone_bounded 6 gs q hq w hwq
  have hwB : w ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hwn, hwv⟩, ?_⟩
    intro hwa
    exact hwo ((mem_coneGates 6 gs o w ho).mp hwa).1
  have hwne : w ≠ q := by
    intro heq
    subst w
    exact F_no_direct_c gs hg q hq hF g hget hcuser
  have hpair : ({w, q} : Finset ℕ) ⊆ B := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hwB
    · exact hqB
  have hcard := Finset.card_le_card hpair
  have hp : ({w, q} : Finset ℕ).card = 2 := by simp [hwne]
  rw [hp] at hcard
  change A.card + 2 ≤ gs.length
  omega

lemma binary_member_operand (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (w i : ℕ) (hwn : 6 ≤ w) (hw : w < 6 + gs.length)
    (g : Gate) (hget : gs[w - 6]? = some g) (hi : i ∈ g.inputs) :
    ∃ a : Bool, ∃ u : ℕ, BinaryAt gs w (binaryOp a) i u ∧ i ≠ u := by
  obtain ⟨a, r, s, hop, hin, hrs⟩ := hg g (List.mem_of_getElem? hget)
  have hr : r < w := by
    have h := (backList_iff_lookup 6 gs).mp hb (w - 6) g hget r (by simp [hin])
    simpa only [Nat.add_sub_of_le hwn] using h
  have hs : s < w := by
    have h := (backList_iff_lookup 6 gs).mp hb (w - 6) g hget s (by simp [hin])
    simpa only [Nat.add_sub_of_le hwn] using h
  have hir : i = r ∨ i = s := by simpa [hin] using hi
  rcases hir with rfl | rfl
  · exact ⟨a, s, ⟨hwn, hr, hs, g, hget, hop, Or.inl hin⟩, hrs⟩
  · exact ⟨a, r, ⟨hwn, hs, hr, g, hget, hop, Or.inr hin⟩, Ne.symm hrs⟩

lemma H_contains_other_inputs (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (i : ℕ) (hi : i < 6) (hic : i ≠ 2) : i ∈ Cone 6 gs o := by
  have hm : i ∈ ({0, 1, 3, 4, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ((mem_coneInputs 6 gs o i ho).mp (H_inputs_subset gs o ho hH hm)).1

lemma two_outside_chain (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ (coneGates 6 gs o).card + 2) :
    ∃ ss : List (Bool × ℕ), ss.length = 2 ∧
      (∀ p ∈ ss, p.2 ∈ Cone 6 gs o) ∧
      ∀ x : List Bool, x.length = 6 →
        chainValue (wireSteps gs ss x) (x.getD 2 false) = F x := by
  classical
  let A := coneGates 6 gs o
  let B := Finset.Ico 6 (6 + gs.length) \ A
  have hm := binaryList_mono gs hg
  have hpart : B.card + A.card = gs.length := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (coneGates_subset_range 6 gs o ho)
  have hqn := F_output_gate gs q hF
  have hqo := F_outside_clean_cone gs o q hc hF
  have hqB : q ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hqn, hq⟩, ?_⟩
    intro hqa
    exact hqo ((mem_coneGates 6 gs o q ho).mp hqa).1
  obtain ⟨w, hwq, hwn, g, hget, hcuser, hcw⟩ :=
    cone_predecessor 6 gs q 2 (F_c_in_cone gs q hF) (by omega)
  have hwv := cone_bounded 6 gs q hq w hwq
  have hwo : w ∉ Cone 6 gs o := by
    intro hwo
    have hccone := cone_closed 6 gs o w hwo hwn g hget 2 hcuser hcw
    exact (clean_iff_cone 6 2 gs o).mp hc 2 hccone (by omega) rfl
  have hwB : w ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hwn, hwv⟩, ?_⟩
    intro hwa
    exact hwo ((mem_coneGates 6 gs o w ho).mp hwa).1
  have hwne : w ≠ q := by
    intro heq
    subst w
    exact F_no_direct_c gs hm q hq hF g hget hcuser
  have hwlt : w < q := by
    have hle := cone_le_root 6 gs q w hwq
    omega
  have hpair : ({w, q} : Finset ℕ) ⊆ B := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hwB
    · exact hqB
  have hBeq : ({w, q} : Finset ℕ) = B := by
    apply Finset.eq_of_subset_of_card_le hpair
    have hpc : ({w, q} : Finset ℕ).card = 2 := by simp [hwne]
    rw [hpc]
    change gs.length ≤ A.card + 2 at hsize
    omega
  have hsplit (i : ℕ) (hi : i < 6 + gs.length) :
      i ∈ Cone 6 gs o ∨ i = 2 ∨ i = w ∨ i = q := by
    by_cases hic : i ∈ Cone 6 gs o
    · exact Or.inl hic
    · by_cases hin : i < 6
      · by_cases hi2 : i = 2
        · exact Or.inr (Or.inl hi2)
        · exact False.elim (hic (H_contains_other_inputs gs o ho hH i hin hi2))
      · have hiB : i ∈ B := by
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hi⟩, ?_⟩
          intro hia
          exact hic ((mem_coneGates 6 gs o i ho).mp hia).1
        rw [← hBeq] at hiB
        exact Or.inr (Or.inr (by simpa using hiB))
  obtain ⟨z, hzq, hzn, gq, hqget, hwuser, hwz⟩ :=
    cone_predecessor 6 gs q w hwq hwne
  have hzo : z ∉ Cone 6 gs o := by
    intro hzo
    exact hwo (cone_closed 6 gs o z hzo hzn gq hqget w hwuser hwz)
  have hzB : z ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hzn, cone_bounded 6 gs q hq z hzq⟩, ?_⟩
    intro hza
    exact hzo ((mem_coneGates 6 gs o z ho).mp hza).1
  have hzqeq : z = q := by
    rw [← hBeq] at hzB
    have hcases : z = w ∨ z = q := by simpa using hzB
    rcases hcases with hzw | hzq
    · omega
    · exact hzq
  subst z
  obtain ⟨a, u, hwbin, hcu⟩ := binary_member_operand gs hg hb w 2 hwn hwv g hget hcuser
  obtain ⟨b, v, hqbin, hwvne⟩ := binary_member_operand gs hg hb q w hqn hq gq hqget hwuser
  have huw : u < w := hwbin.2.2.1
  have hvq : v < q := hqbin.2.2.1
  have hu : u ∈ Cone 6 gs o := by
    rcases hsplit u (by omega) with hu | hu | hu | hu
    · exact hu
    · omega
    · omega
    · omega
  have hvc : v ≠ 2 := by
    intro heq
    obtain ⟨g', hget', hop', hins'⟩ := hqbin.2.2.2
    have hmem : v ∈ g'.inputs := by rcases hins' with h | h <;> simp [h]
    exact F_no_direct_c gs hm q hq hF g' hget' (heq ▸ hmem)
  have hv : v ∈ Cone 6 gs o := by
    rcases hsplit v (by omega) with hv | hv | hv | hv
    · exact hv
    · exact False.elim (hvc hv)
    · omega
    · omega
  refine ⟨[(a, u), (b, v)], rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hu
    · exact hv
  · intro x hx
    have hwe : (run gs x).getD w false =
        binaryValue a (x.getD 2 false) ((run gs x).getD u false) := by
      have h := binaryAt_run gs w (binaryOp a) 2 u hwbin hwv
        (by cases a <;> simp [binaryOp]) x hx
      rw [run_input gs x 2 (by omega)] at h
      cases a <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    have hqe : (run gs x).getD q false =
        binaryValue b ((run gs x).getD w false) ((run gs x).getD v false) := by
      have h := binaryAt_run gs q (binaryOp b) w v hqbin hq
        (by cases b <;> simp [binaryOp]) x hx
      cases b <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    simp only [wireSteps, List.map_cons, List.map_nil, chainValue]
    rw [← hwe, ← hqe, hF x hx]

lemma five_plus_three (hjoint : JointHKJLower)
    (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) :
    gs.length = 8 ∧ (coneGates 6 gs o).card = 5 ∧
      (Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o).card = 3 := by
  have hm := binaryList_mono gs hg
  have hlower := H_small_candidate_cone_lower gs hm o q ho hq hH hF hsize
  have hnot : ¬ gs.length ≤ (coneGates 6 gs o).card + 2 := by
    intro hshort
    obtain ⟨ss, hlen, hins, he⟩ := two_outside_chain gs hg hb o q ho hq hc hH hF hshort
    have hseven := two_gate_chain_cone_lower hjoint gs hm hb o ho hc hH ss
      (by omega) hins he
    have htwo := F_two_outside_lower gs hm o q ho hq hc hF
    omega
  have hlen : gs.length = 8 := by omega
  have hcone : (coneGates 6 gs o).card = 5 := by omega
  have hpart := Finset.card_sdiff_add_card_eq_card (coneGates_subset_range 6 gs o ho)
  have htotal : (Finset.Ico 6 (6 + gs.length)).card = gs.length := by simp
  rw [htotal, hcone] at hpart
  exact ⟨hlen, hcone, by omega⟩

lemma clean_input (n k : ℕ) (gs : List Gate) (i : ℕ)
    (hi : i < n) (hik : i ≠ k) : Clean n k gs i := by
  apply (clean_iff_cone n k gs i).mpr
  intro w hw hwn
  rw [cone_input_eq n gs i hi] at hw
  have hwi : w = i := hw
  simpa [hwi] using hik

lemma clean_append_old (n k : ℕ) (ps ss : List Gate) (o : ℕ)
    (ho : o < n + ps.length) (hc : Clean n k ps o) :
    Clean n k (ps ++ ss) o := by
  have hcl : Closed n (ps ++ ss) (Cone n ps o) := by
    intro w hw hwn g hget i hi hiw
    have hwv := cone_bounded n ps o ho w hw
    have hj : w - n < ps.length := by omega
    have hget' : g ∈ ps[w - n]? := by
      simpa only [List.getElem?_append, if_pos hj] using hget
    exact cone_closed n ps o w hw hwn g hget' i hi hiw
  refine ⟨Cone n ps o, cone_self n ps o,
    (clean_iff_cone n k ps o).mp hc, hcl⟩

lemma clean_of_predecessors (n k : ℕ) (gs : List Gate) (w : ℕ)
    (hwn : n ≤ w) (g : Gate) (hget : gs[w - n]? = some g)
    (hp : ∀ i ∈ g.inputs, i < w → Clean n k gs i) : Clean n k gs w := by
  let S : Set ℕ := {i | i = w ∨ Clean n k gs i}
  refine ⟨S, Or.inl rfl, ?_, ?_⟩
  · intro i hi hin
    rcases hi with rfl | hi
    · omega
    · exact (clean_iff_cone n k gs i).mp hi i (cone_self n gs i) hin
  · intro v hv hvn g' hget' i hi hiv
    rcases hv with rfl | hv
    · have hgg : g' = g := Option.some.inj (hget'.symm.trans hget)
      subst g'
      exact Or.inr (hp i hi hiv)
    · exact Or.inr (cone_member_clean n k gs v i hv
        (cone_closed n gs v v (cone_self n gs v) hvn g' hget' i hi hiv))

def RefClean (n k : ℕ) (gs : List Gate) : Bool ⊕ ℕ → Prop
  | .inl _ => True
  | .inr i => Clean n k gs i

lemma refClean_append (n k : ℕ) (ps ss : List Gate) (r : Bool ⊕ ℕ)
    (hr : RefValid (n + ps.length) r) (hc : RefClean n k ps r) :
    RefClean n k (ps ++ ss) r := by
  cases r with
  | inl b => trivial
  | inr i => exact clean_append_old n k ps ss i hr hc

lemma reducePair_clean (n k : ℕ) (ps : List Gate) (a : Bool) (r s : Bool ⊕ ℕ)
    (hr : RefValid (n + ps.length) r) (hs : RefValid (n + ps.length) s)
    (hcr : RefClean n k ps r) (hcs : RefClean n k ps s) :
    RefClean n k (ps ++ (reducePair a (n + ps.length) r s).1)
      (reducePair a (n + ps.length) r s).2 := by
  cases r with
  | inl b =>
      simp only [reducePair]
      split_ifs
      · simpa using hcs
      · trivial
  | inr i =>
      cases s with
      | inl b =>
          simp only [reducePair]
          split_ifs
          · simpa using hcr
          · trivial
      | inr j =>
          by_cases hij : i = j
          · simpa [reducePair, hij] using hcr
          · simp only [reducePair, if_neg hij, RefClean]
            apply clean_of_predecessors n k
              (ps ++ [(⟨binaryOp a, [i, j]⟩ : Gate)]) (n + ps.length) (by omega)
              ⟨binaryOp a, [i, j]⟩ (by simp)
            intro u hu huw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact clean_append_old n k ps _ _ hr hcr
            · exact clean_append_old n k ps _ _ hs hcs

lemma reduceRefs_clean (n k : ℕ) (ps : List Gate) (a : Bool) (rs : List (Bool ⊕ ℕ))
    (hr : ∀ r ∈ rs, RefValid (n + ps.length) r)
    (hc : ∀ r ∈ rs, RefClean n k ps r) :
    RefClean n k (ps ++ (reduceRefs a (n + ps.length) rs).1)
      (reduceRefs a (n + ps.length) rs).2 := by
  cases rs with
  | nil => trivial
  | cons r rs =>
      cases rs with
      | nil => simpa [reduceRefs] using hc r (by simp)
      | cons s rs =>
          cases rs with
          | nil =>
              exact reducePair_clean n k ps a r s
                (hr r (by simp)) (hr s (by simp)) (hc r (by simp)) (hc s (by simp))
          | cons t ts => trivial

lemma emitGate_clean (n k : ℕ) (ps : List Gate) (ρ : ℕ → Bool ⊕ ℕ) (g : Gate)
    (hr : ∀ i ∈ g.inputs, RefValid (n + ps.length) (ρ i))
    (hc : ∀ i ∈ g.inputs, RefClean n k ps (ρ i)) :
    RefClean n k (ps ++ (emitGate (n + ps.length) ρ g).1)
      (emitGate (n + ps.length) ρ g).2 := by
  apply reduceRefs_clean n k ps (andFlag g.op) (g.inputs.map ρ)
  · intro r hr'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
    exact hr i hi
  · intro r hr'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
    exact hc i hi

lemma closed_cons_tail (m : ℕ) (g : Gate) (gs : List Gate) (S : Set ℕ)
    (hcl : Closed m (g :: gs) S) : Closed (m + 1) gs S := by
  intro w hw hwn h hget i hi hiw
  have hsub : w - m = (w - (m + 1)) + 1 := by omega
  apply hcl w hw (by omega) h _ i hi hiw
  simpa [hsub] using hget

lemma compact_clean (n k m : ℕ) (ps gs : List Gate) (ρ : ℕ → Bool ⊕ ℕ)
    (hg : MonoList gs) (hb : BackList m gs) (S : Set ℕ) (hcl : Closed m gs S)
    (hr : ∀ i < m, RefValid (n + ps.length) (ρ i))
    (hc : ∀ i ∈ S, i < m → RefClean n k ps (ρ i)) :
    ∀ i ∈ S, i < m + gs.length →
      RefClean n k (ps ++ (compact m (n + ps.length) gs ρ).1)
        ((compact m (n + ps.length) gs ρ).2 i) := by
  induction gs generalizing m ps ρ with
  | nil => simpa [compact] using hc
  | cons g gs ih =>
      obtain ⟨hbg, hbgs⟩ := hb
      let e := emitGate (n + ps.length) ρ g
      have hgm := hg g (by simp)
      have htail : MonoList gs := fun h hh => hg h (by simp [hh])
      have he := emitGate_spec (n + ps.length) ρ g hgm (fun i hi => hr i (hbg i hi))
      have hr' : ∀ i < m + 1,
          RefValid (n + (ps ++ e.1).length) (Function.update ρ m e.2 i) := by
        intro i hi
        by_cases him : i = m
        · subst i
          simpa [List.length_append, Nat.add_assoc] using he.2.2.2.1
        · rw [Function.update_of_ne him]
          exact refValid_mono (n + ps.length) _ (by simp only [List.length_append] <;> omega) (ρ i) (hr i (by omega))
      have hc' : ∀ i ∈ S, i < m + 1 →
          RefClean n k (ps ++ e.1) (Function.update ρ m e.2 i) := by
        intro i hi hiv
        by_cases him : i = m
        · subst i
          simp only [Function.update_self]
          apply emitGate_clean n k ps ρ g (fun u hu => hr u (hbg u hu))
          intro u hu
          have hum := hbg u hu
          exact hc u (hcl m hi (Nat.le_refl _) g (by simp) u hu hum) hum
        · rw [Function.update_of_ne him]
          exact refClean_append n k ps e.1 (ρ i) (hr i (by omega)) (hc i hi (by omega))
      have ht := ih (m + 1) (ps ++ e.1) (Function.update ρ m e.2)
        htail hbgs (closed_cons_tail m g gs S hcl) hr' hc'
      intro i hi hiv
      have hv := ht i hi (by simp only [List.length_cons] at hiv; omega)
      simpa only [compact, e, List.length_append, List.append_assoc, Nat.add_assoc] using hv

lemma compact_identity_clean (n k : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o : ℕ) (ho : o < n + gs.length) (hc : Clean n k gs o) :
    RefClean n k (compact n n gs Sum.inr).1 ((compact n n gs Sum.inr).2 o) := by
  obtain ⟨S, hos, hav, hcl⟩ := hc
  have h := compact_clean n k n [] gs Sum.inr hg hb S hcl
    (fun i hi => hi) (fun i hi hin => clean_input n k [] i hin (hav i hi hin)) o hos ho
  simpa using h

lemma simplify_two_outputs_clean (n k : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o q : ℕ) (ho : o < n + gs.length) (hq : q < n + gs.length)
    (hc : Clean n k gs o) (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs x).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length ≤ gs.length ∧ Clean n k ts o' ∧
      o' < n + ts.length ∧ q' < n + ts.length ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD q' false = h x) := by
  let t := compact n n gs Sum.inr
  have hinit : ∀ i < n, RefValid n (Sum.inr i) := fun i hi => hi
  have ht := compact_shape n n gs Sum.inr hg hb hinit
  have he : ∀ x : List Bool, x.length = n → ∀ i < n + gs.length,
      refValue (run t.1 x) (t.2 i) = (run gs x).getD i false := by
    intro x hx
    exact compact_simulation n n gs Sum.inr hg hb hinit x x hx hx (fun _ _ => rfl)
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n t.1 (t.2 o) f
    (ht.2.2.2 o ho) (fun x hx => (he x hx o ho).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n t.1 (t.2 q) h
    (ht.2.2.2 q hq) (fun x hx => (he x hx q hq).trans (hh x hx)) hhn
  have hclean := compact_identity_clean n k gs hg hb o ho hc
  change RefClean n k t.1 (t.2 o) at hclean
  rw [hro] at hclean
  exact ⟨t.1, o', q', compact_binary _ _ _ _, ht.2.1, ht.2.2.1,
    hclean, ho', hq', hfo, hhq⟩

lemma maskFrom_closed (n : ℕ) (gs : List Gate) (A : Finset ℕ)
    (S : Set ℕ) (hcl : Closed n gs S) : Closed n (maskFrom n A gs) S := by
  intro w hw hwn g hget i hi hiw
  rw [maskFrom_lookup] at hget
  cases hold : gs[w - n]? with
  | none => simp [hold] at hget
  | some g₀ =>
      have hidx : n + (w - n) = w := by omega
      by_cases hwA : w ∈ A
      · have hgg : g₀ = g := by simpa [hold, hidx, hwA] using hget
        subst g
        exact hcl w hw hwn g₀ hold i hi hiw
      · have hgg : (⟨GateOp.or, []⟩ : Gate) = g := by
          simpa [hold, hidx, hwA] using hget
        subst g
        simp at hi

lemma prune_closed_clean (n k : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (S : Set ℕ) (hcl : Closed n gs S)
    (A : Finset ℕ) (hkeep : ∀ w ∈ S, n ≤ w → w ∈ A) :
    ∃ hs : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList hs ∧ BackList n hs ∧ hs.length ≤ A.card ∧
      (∀ i < n + gs.length, RefValid (n + hs.length) (ρ i)) ∧
      (∀ i < n + gs.length, Clean n k gs i → RefClean n k hs (ρ i)) ∧
      (∀ x : List Bool, x.length = n → ∀ i ∈ S, i < n + gs.length →
        refValue (run hs x) (ρ i) = (run gs x).getD i false) := by
  let ms := maskFrom n A gs
  let t := compact n n ms Sum.inr
  have hm := maskFrom_mono n A gs hg
  have hback := maskFrom_back n A gs hb
  have hinit : ∀ i < n, RefValid n (Sum.inr i) := fun i hi => hi
  have ht := compact_shape n n ms Sum.inr hm hback hinit
  refine ⟨t.1, t.2, compact_binary _ _ _ _, ht.2.1, ?_, ?_, ?_, ?_⟩
  · exact (compact_mask_bound n n A gs Sum.inr hg hb hinit).trans (retainedCount_le n A gs)
  · intro i hi
    exact ht.2.2.2 i (by simpa [ms, maskFrom_length] using hi)
  · intro i hi hci
    obtain ⟨T, hiT, hav, hcT⟩ := hci
    exact compact_identity_clean n k ms hm hback i
      (by simpa [ms, maskFrom_length] using hi)
      ⟨T, hiT, hav, maskFrom_closed n gs A T hcT⟩
  · intro x hx i hi hiv
    have hc := compact_simulation n n ms Sum.inr hm hback hinit x x hx hx
      (fun _ _ => rfl) i (by simpa [ms, maskFrom_length] using hiv)
    exact hc.trans (maskFrom_agree n A gs S hcl hkeep x hx i hi)

lemma prune_pair_clean (n k : ℕ) (gs : List Gate) (hg : MonoList gs)
    (hb : BackList n gs) (o q : ℕ) (ho : o < n + gs.length) (hq : q < n + gs.length)
    (hc : Clean n k gs o) (f h : List Bool → Bool)
    (hf : ∀ x : List Bool, x.length = n → (run gs x).getD o false = f x)
    (hh : ∀ x : List Bool, x.length = n → (run gs x).getD q false = h x)
    (hfn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ f x ≠ f y)
    (hhn : ∃ x y : List Bool, x.length = n ∧ y.length = n ∧ h x ≠ h y) :
    ∃ ts : List Gate, ∃ o' q' : ℕ,
      BinaryList ts ∧ BackList n ts ∧
      ts.length ≤ (coneGates n gs o ∪ coneGates n gs q).card ∧ Clean n k ts o' ∧
      o' < n + ts.length ∧ q' < n + ts.length ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD o' false = f x) ∧
      (∀ x : List Bool, x.length = n → (run ts x).getD q' false = h x) := by
  classical
  let S := Cone n gs o ∪ Cone n gs q
  have hcl : Closed n gs S := by
    intro w hw hwn g hget i hi hiw
    rcases hw with hw | hw
    · exact Or.inl (cone_closed n gs o w hw hwn g hget i hi hiw)
    · exact Or.inr (cone_closed n gs q w hw hwn g hget i hi hiw)
  have hkeep : ∀ w ∈ S, n ≤ w → w ∈ coneGates n gs o ∪ coneGates n gs q := by
    intro w hw hwn
    rcases hw with hw | hw
    · exact Finset.mem_union_left _ ((mem_coneGates n gs o w ho).mpr ⟨hw, hwn⟩)
    · exact Finset.mem_union_right _ ((mem_coneGates n gs q w hq).mpr ⟨hw, hwn⟩)
  obtain ⟨ts, ρ, ht, htb, hcount, hvalid, hclean, heval⟩ :=
    prune_closed_clean n k gs hg hb S hcl _ hkeep
  have hos : o ∈ S := Or.inl (cone_self n gs o)
  have hqs : q ∈ S := Or.inr (cone_self n gs q)
  obtain ⟨o', ho', hro, hfo⟩ := ref_output_of_nonconstant n ts (ρ o) f
    (hvalid o ho) (fun x hx => (heval x hx o hos ho).trans (hf x hx)) hfn
  obtain ⟨q', hq', hrq, hhq⟩ := ref_output_of_nonconstant n ts (ρ q) h
    (hvalid q hq) (fun x hx => (heval x hx q hqs hq).trans (hh x hx)) hhn
  have hco := hclean o ho hc
  rw [hro] at hco
  exact ⟨ts, o', q', ht, htb, hcount, hco, ho', hq', hfo, hhq⟩

lemma F_nonconstant : ∃ x y : List Bool,
    x.length = 6 ∧ y.length = 6 ∧ F x ≠ F y := by
  exact ⟨[false, false, false, false, false, false],
    [true, false, true, true, false, false], rfl, rfl, by simp [F]⟩

lemma FH_eight_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x) :
    8 ≤ gs.length := by
  by_contra hnot
  obtain ⟨ts, o', q', ht, htb, hcount, hclean, ho', hq', hHo, hFq⟩ :=
    simplify_two_outputs_clean 6 2 gs hg hb o q ho hq hc H F hH hF
      H_nonconstant F_nonconstant
  have hsmall : ts.length ≤ 8 := by omega
  have he := (five_plus_three hjoint ts ht htb o' q' ho' hq' hclean hHo hFq hsmall).1
  omega

lemma FH_all_gates_used (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) :
    ∀ w, 6 ≤ w → w < 6 + gs.length →
      w ∈ Cone 6 gs o ∨ w ∈ Cone 6 gs q := by
  classical
  obtain ⟨ts, o', q', ht, htb, hcount, hclean, ho', hq', hHo, hFq⟩ :=
    prune_pair_clean 6 2 gs hg hb o q ho hq hc H F hH hF H_nonconstant F_nonconstant
  have hlower := FH_eight_lower hjoint ts (binaryList_mono ts ht) htb o' q'
    ho' hq' hclean hHo hFq
  let A := coneGates 6 gs o ∪ coneGates 6 gs q
  have hsub : A ⊆ Finset.Ico 6 (6 + gs.length) :=
    Finset.union_subset (coneGates_subset_range 6 gs o ho) (coneGates_subset_range 6 gs q hq)
  have heq : A = Finset.Ico 6 (6 + gs.length) := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hI : (Finset.Ico 6 (6 + gs.length)).card = gs.length := by simp
    rw [hI]
    change ts.length ≤ A.card at hcount
    omega
  intro w hwn hw
  have hm : w ∈ A := by rw [heq]; exact Finset.mem_Ico.mpr ⟨hwn, hw⟩
  rcases Finset.mem_union.mp hm with hm | hm
  · exact Or.inl ((mem_coneGates 6 gs o w ho).mp hm).1
  · exact Or.inr ((mem_coneGates 6 gs q w hq).mp hm).1

lemma not_clean_iff (n k : ℕ) (gs : List Gate) (w : ℕ) (hk : k < n) :
    ¬ Clean n k gs w ↔ k ∈ Cone n gs w := by
  classical
  rw [clean_iff_cone]
  constructor
  · intro h
    by_contra hnot
    apply h
    intro i hi hin hik
    subst i
    exact hnot hi
  · intro h hc
    exact hc k h hk rfl

noncomputable def dirtyGates (n k : ℕ) (gs : List Gate) : Finset ℕ := by
  classical
  exact (Finset.Ico n (n + gs.length)).filter (fun w => ¬ Clean n k gs w)

noncomputable def cleanGates (n k : ℕ) (gs : List Gate) : Finset ℕ := by
  classical
  exact (Finset.Ico n (n + gs.length)).filter (fun w => Clean n k gs w)

lemma clean_dirty_card (n k : ℕ) (gs : List Gate) :
    (cleanGates n k gs).card + (dirtyGates n k gs).card = gs.length := by
  classical
  simpa [cleanGates, dirtyGates] using
    Finset.card_filter_add_card_filter_not (s := Finset.Ico n (n + gs.length))
      (p := fun w => Clean n k gs w)

lemma valid_clean_closed (n k : ℕ) (gs : List Gate) :
    Closed n gs {w | w < n + gs.length ∧ Clean n k gs w} := by
  intro w hw hwn g hget i hi hiw
  exact ⟨Nat.lt_trans hiw hw.1, cone_member_clean n k gs w i hw.2
    (cone_closed n gs w w (cone_self n gs w) hwn g hget i hi hiw)⟩

lemma clean_pair_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o u : ℕ) (ho : o < 6 + gs.length) (hu : u < 6 + gs.length)
    (hc : Clean 6 2 gs o) (huc : Clean 6 2 gs u)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hjoin : ∀ x : List Bool, x.length = 6 →
      (H x || (run gs x).getD u false) = J x) :
    7 ≤ (cleanGates 6 2 gs).card := by
  classical
  let S : Set ℕ := {w | w < 6 + gs.length ∧ Clean 6 2 gs w}
  have hkeep : ∀ w ∈ S, 6 ≤ w → w ∈ cleanGates 6 2 gs := by
    intro w hw hwn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hwn, hw.1⟩, hw.2⟩
  have hclass := clean_wire_coefficient_K_or_J gs hg u huc hjoin
  have hex : ∃ L : List Bool → Bool, (L = K ∨ L = J) ∧
      ∀ x : List Bool, x.length = 6 → (run gs x).getD u false = L x := by
    rcases hclass with hK | hJ
    · exact ⟨K, Or.inl rfl, hK⟩
    · exact ⟨J, Or.inr rfl, hJ⟩
  obtain ⟨L, hL, hLu⟩ := hex
  obtain ⟨ts, ρ, ht, htb, hcount, hvalid, heval⟩ :=
    prune_closed 6 gs hg hb S (valid_clean_closed 6 2 gs) _ hkeep
  obtain ⟨o', ho', hro, hHo⟩ := ref_output_of_nonconstant 6 ts (ρ o) H
    (hvalid o ho) (fun x hx => (heval x hx o ⟨ho, hc⟩ ho).trans (hH x hx)) H_nonconstant
  obtain ⟨u', hu', hru, hLu'⟩ := ref_output_of_nonconstant 6 ts (ρ u) L
    (hvalid u hu) (fun x hx => (heval x hx u ⟨hu, huc⟩ hu).trans (hLu x hx))
    (KJ_nonconstant L hL)
  exact (hjoint ts (binaryList_mono ts ht) htb o' u' ho' hu' hHo L hL hLu').trans hcount

lemma two_clean_chain_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o : ℕ) (ho : o < 6 + gs.length) (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (ss : List (Bool × ℕ)) (hlen : ss.length ≤ 2)
    (hinputs : ∀ p ∈ ss, p.2 < 6 + gs.length ∧ Clean 6 2 gs p.2)
    (hchain : ∀ x : List Bool, x.length = 6 →
      chainValue (wireSteps gs ss x) (x.getD 2 false) = F x) :
    7 ≤ (cleanGates 6 2 gs).card := by
  have hclean (p : Bool × ℕ) (hp : p ∈ ss) := (hinputs p hp).2
  obtain ⟨hpos, htwo⟩ := chain_F_coefficient_length gs ss (by omega) hclean hchain
  have hproper := chain_F_has_or gs ss hclean hchain
  have hone : (chainAndWires ss).length = 1 := by omega
  have hsingle : ∃ u : ℕ, chainAndWires ss = [u] := by
    cases heq : chainAndWires ss with
    | nil => simp [heq] at hone
    | cons u us =>
        cases us with
        | nil => exact ⟨u, rfl⟩
        | cons v vs => simp [heq] at hone
  obtain ⟨u, hu⟩ := hsingle
  have humem := chainAndWires_mem ss u (by simp [hu])
  have huv := hinputs (true, u) humem
  apply clean_pair_lower hjoint gs hg hb o u ho huv.1 hc huv.2 hH
  intro x hx
  have hcf := chain_F_cofactors gs ss hclean hchain x hx
  have he := chainValue_coefficient (wireSteps gs ss x) true
  rw [hcf.1, hcf.2, Bool.true_and, chainCoefficient_wires] at he
  simpa [hu] using he.symm

lemma two_dirty_chain (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (q : ℕ) (hq : q < 6 + gs.length)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : (dirtyGates 6 2 gs).card ≤ 2) :
    (dirtyGates 6 2 gs).card = 2 ∧
    ∃ ss : List (Bool × ℕ), ss.length = 2 ∧
      (∀ p ∈ ss, p.2 < 6 + gs.length ∧ Clean 6 2 gs p.2) ∧
      ∀ x : List Bool, x.length = 6 →
        chainValue (wireSteps gs ss x) (x.getD 2 false) = F x := by
  classical
  let B := dirtyGates 6 2 gs
  have hm := binaryList_mono gs hg
  have hqn := F_output_gate gs q hF
  have hqnot : ¬ Clean 6 2 gs q := (not_clean_iff 6 2 gs q (by omega)).mpr (F_c_in_cone gs q hF)
  have hqB : q ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqn, hq⟩, hqnot⟩
  obtain ⟨w, hwq, hwn, g, hget, hcuser, hcw⟩ :=
    cone_predecessor 6 gs q 2 (F_c_in_cone gs q hF) (by omega)
  have hwv := cone_bounded 6 gs q hq w hwq
  have hwnot : ¬ Clean 6 2 gs w := by
    apply (not_clean_iff 6 2 gs w (by omega)).mpr
    exact cone_closed 6 gs w w (cone_self 6 gs w) hwn g hget 2 hcuser hcw
  have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hwn, hwv⟩, hwnot⟩
  have hwne : w ≠ q := by
    intro heq
    subst w
    exact F_no_direct_c gs hm q hq hF g hget hcuser
  have hwlt : w < q := by
    have hle := cone_le_root 6 gs q w hwq
    omega
  have hpair : ({w, q} : Finset ℕ) ⊆ B := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hwB
    · exact hqB
  have hBeq : ({w, q} : Finset ℕ) = B := by
    apply Finset.eq_of_subset_of_card_le hpair
    simpa [hwne] using hsize
  have hcard : B.card = 2 := by rw [← hBeq]; simp [hwne]
  have hsplit (i : ℕ) (hi : i < 6 + gs.length) :
      Clean 6 2 gs i ∨ i = 2 ∨ i = w ∨ i = q := by
    by_cases hic : Clean 6 2 gs i
    · exact Or.inl hic
    · by_cases hin : i < 6
      · by_cases hi2 : i = 2
        · exact Or.inr (Or.inl hi2)
        · exact False.elim (hic (clean_input 6 2 gs i hin hi2))
      · have hiB : i ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hi⟩, hic⟩
        rw [← hBeq] at hiB
        exact Or.inr (Or.inr (by simpa using hiB))
  obtain ⟨z, hzq, hzn, gq, hqget, hwuser, hwz⟩ :=
    cone_predecessor 6 gs q w hwq hwne
  have hznot : ¬ Clean 6 2 gs z := by
    intro hzc
    exact hwnot (cone_member_clean 6 2 gs z w hzc
      (cone_closed 6 gs z z (cone_self 6 gs z) hzn gq hqget w hwuser hwz))
  have hzB : z ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hzn, cone_bounded 6 gs q hq z hzq⟩, hznot⟩
  have hzqeq : z = q := by
    rw [← hBeq] at hzB
    have hcases : z = w ∨ z = q := by simpa using hzB
    rcases hcases with hzw | hzq
    · omega
    · exact hzq
  subst z
  obtain ⟨a, u, hwbin, hcu⟩ := binary_member_operand gs hg hb w 2 hwn hwv g hget hcuser
  obtain ⟨b, v, hqbin, hwvne⟩ := binary_member_operand gs hg hb q w hqn hq gq hqget hwuser
  have huw : u < w := hwbin.2.2.1
  have hvq : v < q := hqbin.2.2.1
  have hu : Clean 6 2 gs u := by
    rcases hsplit u (by omega) with hu | hu | hu | hu
    · exact hu
    · omega
    · omega
    · omega
  have hvc : v ≠ 2 := by
    intro heq
    obtain ⟨g', hget', hop', hins'⟩ := hqbin.2.2.2
    have hmem : v ∈ g'.inputs := by rcases hins' with h | h <;> simp [h]
    exact F_no_direct_c gs hm q hq hF g' hget' (heq ▸ hmem)
  have hv : Clean 6 2 gs v := by
    rcases hsplit v (by omega) with hv | hv | hv | hv
    · exact hv
    · exact False.elim (hvc hv)
    · omega
    · omega
  refine ⟨hcard, [(a, u), (b, v)], rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by omega, hu⟩
    · exact ⟨by omega, hv⟩
  · intro x hx
    have hwe : (run gs x).getD w false =
        binaryValue a (x.getD 2 false) ((run gs x).getD u false) := by
      have h := binaryAt_run gs w (binaryOp a) 2 u hwbin hwv
        (by cases a <;> simp [binaryOp]) x hx
      rw [run_input gs x 2 (by omega)] at h
      cases a <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    have hqe : (run gs x).getD q false =
        binaryValue b ((run gs x).getD w false) ((run gs x).getD v false) := by
      have h := binaryAt_run gs q (binaryOp b) w v hqbin hq
        (by cases b <;> simp [binaryOp]) x hx
      cases b <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    simp only [wireSteps, List.map_cons, List.map_nil, chainValue]
    rw [← hwe, ← hqe, hF x hx]

lemma FH_dirty_three_lower (hjoint : JointHKJLower)
    (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) : 3 ≤ (dirtyGates 6 2 gs).card := by
  by_contra hnot
  obtain ⟨hd, ss, hlen, hins, hchain⟩ := two_dirty_chain gs hg hb q hq hF (by omega)
  have hseven := two_clean_chain_lower hjoint gs (binaryList_mono gs hg) hb o ho hc hH
    ss (by omega) hins hchain
  have hpart := clean_dirty_card 6 2 gs
  omega

lemma FH_outside_depends_c (hjoint : JointHKJLower)
    (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) :
    ∀ w, 6 ≤ w → w < 6 + gs.length → w ∉ Cone 6 gs o → 2 ∈ Cone 6 gs w := by
  classical
  obtain ⟨hlen, hcone, hout⟩ := five_plus_three hjoint gs hg hb o q ho hq hc hH hF hsize
  have hthree := FH_dirty_three_lower hjoint gs hg hb o q ho hq hc hH hF hsize
  let B := Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o
  have hsub : dirtyGates 6 2 gs ⊆ B := by
    intro w hw
    obtain ⟨hwv, hwdirty⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_sdiff.mpr
    refine ⟨hwv, ?_⟩
    intro hwa
    exact hwdirty (cone_member_clean 6 2 gs o w hc
      ((mem_coneGates 6 gs o w ho).mp hwa).1)
  have heq : dirtyGates 6 2 gs = B :=
    Finset.eq_of_subset_of_card_le hsub (by change B.card ≤ _; change B.card = 3 at hout; omega)
  intro w hwn hw hwo
  have hwB : w ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hwn, hw⟩, ?_⟩
    intro hwa
    exact hwo ((mem_coneGates 6 gs o w ho).mp hwa).1
  rw [← heq] at hwB
  exact (not_clean_iff 6 2 gs w (by omega)).mp (Finset.mem_filter.mp hwB).2

lemma binaryAt_value (gs : List Gate) (w u v : ℕ) (a : Bool)
    (h : BinaryAt gs w (binaryOp a) u v) (hw : w < 6 + gs.length)
    (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD w false =
      binaryValue a ((run gs x).getD u false) ((run gs x).getD v false) := by
  have he := binaryAt_run gs w (binaryOp a) u v h hw
    (by cases a <;> simp [binaryOp]) x hx
  cases a <;> simpa [binaryOp, binaryValue, GateOp.eval] using he

lemma binary_gate_exists (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (w : ℕ) (hwn : 6 ≤ w) (hw : w < 6 + gs.length) :
    ∃ a : Bool, ∃ r s : ℕ, BinaryAt gs w (binaryOp a) r s ∧ r ≠ s := by
  have hj : w - 6 < gs.length := by omega
  let g := gs[w - 6]
  have hget : gs[w - 6]? = some g := List.getElem?_eq_getElem hj
  obtain ⟨a, r, s, hop, hin, hrs⟩ := hg g (List.mem_of_getElem? hget)
  have hr := (backList_iff_lookup 6 gs).mp hb (w - 6) g hget r (by simp [hin])
  have hs := (backList_iff_lookup 6 gs).mp hb (w - 6) g hget s (by simp [hin])
  refine ⟨a, r, s, ⟨hwn, ?_, ?_, g, hget, hop, Or.inl hin⟩, hrs⟩ <;> omega

lemma dirty_binary_operand (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (w : ℕ) (hwn : 6 ≤ w) (hw : w < 6 + gs.length) (hdirty : 2 ∈ Cone 6 gs w) :
    ∃ a : Bool, ∃ r s : ℕ, BinaryAt gs w (binaryOp a) r s ∧ r ≠ s ∧
      2 ∈ Cone 6 gs r := by
  obtain ⟨a, r, s, hbin, hrs⟩ := binary_gate_exists gs hg hb w hwn hw
  have h := (binaryAt_cone_iff gs w (binaryOp a) r s hbin 2).mp hdirty
  rcases h with h | h | h
  · omega
  · exact ⟨a, r, s, hbin, hrs, h⟩
  · exact ⟨a, s, r, binaryAt_swap gs w (binaryOp a) r s hbin, Ne.symm hrs, h⟩

lemma FH_ordered_outside (hjoint : JointHKJLower)
    (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) :
    ∃ w v : ℕ, 6 ≤ w ∧ w < v ∧ v < q ∧
      (Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o) = {w, v, q} ∧
      w ∈ Cone 6 gs q ∧ v ∈ Cone 6 gs q := by
  classical
  obtain ⟨hlen, hcone, hout⟩ := five_plus_three hjoint gs hg hb o q ho hq hc hH hF hsize
  let B := Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o
  have hqB : q ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨F_output_gate gs q hF, hq⟩, ?_⟩
    intro hqa
    exact F_outside_clean_cone gs o q hc hF ((mem_coneGates 6 gs o q ho).mp hqa).1
  have hcard : (B.erase q).card = 2 := by
    have he := Finset.card_erase_add_one hqB
    change B.card = 3 at hout
    omega
  obtain ⟨r, s, hrs, hpair⟩ := Finset.card_eq_two.mp hcard
  have hr : r ∈ B.erase q := by rw [hpair]; simp
  have hs : s ∈ B.erase q := by rw [hpair]; simp
  have hroot (i : ℕ) (hi : i ∈ B.erase q) : 6 ≤ i ∧ i < q ∧ i ∈ Cone 6 gs q := by
    obtain ⟨hiq, hiB⟩ := Finset.mem_erase.mp hi
    obtain ⟨hiv, hia⟩ := Finset.mem_sdiff.mp hiB
    obtain ⟨hin, hiv⟩ := Finset.mem_Ico.mp hiv
    have hio : i ∉ Cone 6 gs o := by
      intro h
      exact hia ((mem_coneGates 6 gs o i ho).mpr ⟨h, hin⟩)
    have hiq' := FH_all_gates_used hjoint gs (binaryList_mono gs hg) hb
      o q ho hq hc hH hF hsize i hin hiv
    have hiqc := hiq'.resolve_left hio
    have hle := cone_le_root 6 gs q i hiqc
    exact ⟨hin, by omega, hiqc⟩
  have hrr := hroot r hr
  have hss := hroot s hs
  have hB : B = {r, s, q} := by
    rw [← Finset.insert_erase hqB, hpair]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases hlt : r < s
  · exact ⟨r, s, hrr.1, hlt, hss.2.1, hB, hrr.2.2, hss.2.2⟩
  · refine ⟨s, r, hss.1, by omega, hrr.2.1, ?_, hss.2.2, hrr.2.2⟩
    change B = {s, r, q}
    rw [hB]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma binaryValue_absorb (a b x u : Bool) :
    binaryValue b (binaryValue a x u) x =
      if a = b then binaryValue a x u else x := by
  cases a <;> cases b <;> apply bool_eq_of_true_iff <;>
    simp [binaryValue, Bool.and_eq_true, Bool.or_eq_true] <;> tauto

lemma binaryValue_idem (a x : Bool) : binaryValue a x x = x := by
  cases a <;> simp [binaryValue]

lemma binaryValue_comm (a x u : Bool) : binaryValue a x u = binaryValue a u x := by
  cases a <;> simp [binaryValue, Bool.and_comm, Bool.or_comm]

lemma F_fork_impossible (gs : List Gate) (u v : ℕ)
    (hu : Clean 6 2 gs u) (hv : Clean 6 2 gs v) (a b t : Bool)
    (he : ∀ x : List Bool, x.length = 6 →
      binaryValue t
        (binaryValue a (x.getD 2 false) ((run gs x).getD u false))
        (binaryValue b (x.getD 2 false) ((run gs x).getD v false)) = F x) : False := by
  let z : List Bool := [true, true, false, false, true, false]
  let y : List Bool := [false, false, true, false, false, false]
  have hz := he z rfl
  have hy := he y rfl
  have hza : F z = true := rfl
  have hya : F y = false := rfl
  have hzc : z.getD 2 false = false := rfl
  have hyc : y.getD 2 false = true := rfl
  rw [hzc, hza] at hz
  rw [hyc, hya] at hy
  cases t <;> cases a <;> cases b <;> simp [binaryValue] at hz hy

lemma FH_binary_impossible (hjoint : JointHKJLower)
    (gs : List Gate) (hg : BinaryList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) : False := by
  classical
  have hm := binaryList_mono gs hg
  have hcone := (five_plus_three hjoint gs hg hb o q ho hq hc hH hF hsize).2.1
  obtain ⟨w, v, hwn, hwv, hvq, hB, hwq, hvqc⟩ :=
    FH_ordered_outside hjoint gs hg hb o q ho hq hc hH hF hsize
  have hwb : w < 6 + gs.length := by omega
  have hvb : v < 6 + gs.length := by omega
  have hvn : 6 ≤ v := by omega
  have hqn := F_output_gate gs q hF
  have hout (i : ℕ) (hi : i = w ∨ i = v ∨ i = q) : i ∉ Cone 6 gs o := by
    have hiB : i ∈ Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o := by
      rw [hB]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    have hh := Finset.mem_sdiff.mp hiB
    have hin := (Finset.mem_Ico.mp hh.1).1
    exact fun hic => hh.2 ((mem_coneGates 6 gs o i ho).mpr ⟨hic, hin⟩)
  have hwo := hout w (Or.inl rfl)
  have hvo := hout v (Or.inr (Or.inl rfl))
  have hwd := FH_outside_depends_c hjoint gs hg hb o q ho hq hc hH hF hsize w hwn hwb hwo
  have hvd := FH_outside_depends_c hjoint gs hg hb o q ho hq hc hH hF hsize v hvn hvb hvo
  have hsplit (i : ℕ) (hi : i < 6 + gs.length) :
      i ∈ Cone 6 gs o ∨ i = 2 ∨ i = w ∨ i = v ∨ i = q := by
    by_cases hic : i ∈ Cone 6 gs o
    · exact Or.inl hic
    · by_cases hin : i < 6
      · by_cases hi2 : i = 2
        · exact Or.inr (Or.inl hi2)
        · exact False.elim (hic (H_contains_other_inputs gs o ho hH i hin hi2))
      · have hiB : i ∈ Finset.Ico 6 (6 + gs.length) \ coneGates 6 gs o := by
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hi⟩, ?_⟩
          intro hia
          exact hic ((mem_coneGates 6 gs o i ho).mp hia).1
        rw [hB] at hiB
        exact Or.inr (Or.inr (by simpa using hiB))
  have hnotclean (i : ℕ) (hi : 2 ∈ Cone 6 gs i) : i ∉ Cone 6 gs o := by
    intro hio
    exact (not_clean_iff 6 2 gs i (by omega)).mpr hi
      (cone_member_clean 6 2 gs o i hc hio)
  obtain ⟨a, r₁, u, hwbin, hrune, hrdirty⟩ := dirty_binary_operand gs hg hb w hwn hwb hwd
  have hrw : r₁ < w := hwbin.2.1
  have huw : u < w := hwbin.2.2.1
  have hr2 : r₁ = 2 := by
    rcases hsplit r₁ (by omega) with h | h | h | h | h
    · exact False.elim (hnotclean r₁ hrdirty h)
    · exact h
    · omega
    · omega
    · omega
  subst r₁
  have hu : u ∈ Cone 6 gs o := by
    rcases hsplit u (by omega) with h | h | h | h | h
    · exact h
    · omega
    · omega
    · omega
    · omega
  have h₁ (x : List Bool) (hx : x.length = 6) :
      (run gs x).getD w false = binaryValue a (x.getD 2 false) ((run gs x).getD u false) := by
    have he := binaryAt_value gs w 2 u a hwbin hwb x hx
    simpa [-List.getD_eq_getElem?_getD, run_input gs x 2 (by omega)] using he
  obtain ⟨z, hzq, hzn, gq, hqget, hvuser, hvz⟩ :=
    cone_predecessor 6 gs q v hvqc (by omega)
  have hzo : z ∉ Cone 6 gs o := by
    intro hzo
    exact hvo (cone_closed 6 gs o z hzo hzn gq hqget v hvuser hvz)
  have hzqeq : z = q := by
    have hzv := cone_bounded 6 gs q hq z hzq
    rcases hsplit z hzv with h | h | h | h | h
    · exact False.elim (hzo h)
    · omega
    · omega
    · omega
    · exact h
  subst z
  obtain ⟨d, t, hqbin, hvtne⟩ := binary_member_operand gs hg hb q v hqn hq gq hqget hvuser
  have htq : t < q := hqbin.2.2.1
  have htc : t ≠ 2 := by
    intro ht2
    obtain ⟨g', hget', hop', hins'⟩ := hqbin.2.2.2
    have hmem : t ∈ g'.inputs := by rcases hins' with h | h <;> simp [h]
    exact F_no_direct_c gs hm q hq hF g' hget' (ht2 ▸ hmem)
  have ht : t ∈ Cone 6 gs o ∨ t = w := by
    rcases hsplit t (by omega) with h | h | h | h | h
    · exact Or.inl h
    · exact False.elim (htc h)
    · exact Or.inr h
    · omega
    · omega
  have hlast (x : List Bool) (hx : x.length = 6) :
      F x = binaryValue d ((run gs x).getD v false) ((run gs x).getD t false) := by
    rw [← hF x hx]
    exact binaryAt_value gs q v t d hqbin hq x hx
  obtain ⟨b, r, s, hvbin, hrs, hrdirty⟩ := dirty_binary_operand gs hg hb v hvn hvb hvd
  have hrv : r < v := hvbin.2.1
  have hsv : s < v := hvbin.2.2.1
  have hr : r = 2 ∨ r = w := by
    rcases hsplit r (by omega) with h | h | h | h | h
    · exact False.elim (hnotclean r hrdirty h)
    · exact Or.inl h
    · exact Or.inr h
    · omega
    · omega
  have hs : s ∈ Cone 6 gs o ∨ s = 2 ∨ s = w := by
    rcases hsplit s (by omega) with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · omega
    · omega
  have h₂ := binaryAt_value gs v r s b hvbin hvb
  have hfinish (ss : List (Bool × ℕ)) (hlen : ss.length ≤ 3)
      (hins : ∀ p ∈ ss, p.2 ∈ Cone 6 gs o)
      (he : ∀ x : List Bool, x.length = 6 →
        F x = chainValue (wireSteps gs ss x) (x.getD 2 false)) : False :=
    three_gate_chain_impossible hjoint gs hm hb o ho hc hH (by omega) ss hlen hins
      (fun x hx => (he x hx).symm)
  have hshort (hvshort :
      (∀ x : List Bool, x.length = 6 → (run gs x).getD v false = (run gs x).getD w false) ∨
      (∀ x : List Bool, x.length = 6 → (run gs x).getD v false = x.getD 2 false)) : False := by
    rcases ht with ht | ht
    · rcases hvshort with he | he
      · apply hfinish [(a, u), (d, t)] (by simp)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact hu; exact ht)
        intro x hx
        rw [hlast x hx, he x hx, h₁ x hx] <;> rfl
      · apply hfinish [(d, t)] (by simp)
          (by simpa only [List.mem_singleton, forall_eq] using ht)
        intro x hx
        rw [hlast x hx, he x hx] <;> rfl
    · subst t
      rcases hvshort with he | he
      · apply hfinish [(a, u)] (by simp)
          (by simpa only [List.mem_singleton, forall_eq] using hu)
        intro x hx
        rw [hlast x hx, he x hx, binaryValue_idem, h₁ x hx] <;> rfl
      · by_cases had : a = d
        · apply hfinish [(a, u)] (by simp)
            (by simpa only [List.mem_singleton, forall_eq] using hu)
          intro x hx
          rw [hlast x hx, he x hx, h₁ x hx, binaryValue_comm d,
            binaryValue_absorb, if_pos had] <;> rfl
        · apply hfinish [] (by simp) (by simp)
          intro x hx
          rw [hlast x hx, he x hx, h₁ x hx, binaryValue_comm d,
            binaryValue_absorb, if_neg had] <;> rfl
  rcases hr with hr | hr
  · subst r
    rcases hs with hs | hs | hs
    · rcases ht with ht | ht
      · apply hfinish [(b, s), (d, t)] (by simp)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact hs; exact ht)
        intro x hx
        rw [hlast x hx, h₂ x hx, run_input gs x 2 (by omega)] <;> rfl
      · subst t
        apply F_fork_impossible gs s u (cone_member_clean 6 2 gs o s hc hs)
          (cone_member_clean 6 2 gs o u hc hu) b a d
        intro x hx
        rw [← h₁ x hx, ← run_input gs x 2 (by omega), ← h₂ x hx]
        exact (hlast x hx).symm
    · exact False.elim (hrs hs.symm)
    · subst s
      apply hshort
      by_cases hab : a = b
      · left
        intro x hx
        rw [h₂ x hx, run_input gs x 2 (by omega), h₁ x hx,
          binaryValue_comm b, binaryValue_absorb, if_pos hab]
      · right
        intro x hx
        rw [h₂ x hx, run_input gs x 2 (by omega), h₁ x hx,
          binaryValue_comm b, binaryValue_absorb, if_neg hab]
  · subst r
    rcases hs with hs | hs | hs
    · rcases ht with ht | ht
      · apply hfinish [(a, u), (b, s), (d, t)] (by simp)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl; exact hu; exact hs; exact ht)
        intro x hx
        rw [hlast x hx, h₂ x hx, h₁ x hx] <;> rfl
      · subst t
        by_cases hbd : b = d
        · apply hfinish [(a, u), (b, s)] (by simp)
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl; exact hu; exact hs)
          intro x hx
          rw [hlast x hx, h₂ x hx, binaryValue_absorb, if_pos hbd, h₁ x hx] <;> rfl
        · apply hfinish [(a, u)] (by simp)
            (by simpa only [List.mem_singleton, forall_eq] using hu)
          intro x hx
          rw [hlast x hx, h₂ x hx, binaryValue_absorb, if_neg hbd, h₁ x hx] <;> rfl
    · subst s
      apply hshort
      by_cases hab : a = b
      · left
        intro x hx
        rw [h₂ x hx, run_input gs x 2 (by omega), h₁ x hx,
          binaryValue_absorb, if_pos hab]
      · right
        intro x hx
        rw [h₂ x hx, run_input gs x 2 (by omega), h₁ x hx,
          binaryValue_absorb, if_neg hab]
    · exact False.elim (hrs hs.symm)

lemma FH_mono_impossible (hjoint : JointHKJLower)
    (gs : List Gate) (hg : MonoList gs) (hb : BackList 6 gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hF : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = F x)
    (hsize : gs.length ≤ 8) : False := by
  obtain ⟨ts, o', q', ht, htb, hcount, hclean, ho', hq', hHo, hFq⟩ :=
    simplify_two_outputs_clean 6 2 gs hg hb o q ho hq hc H F hH hF
      H_nonconstant F_nonconstant
  exact FH_binary_impossible hjoint ts ht htb o' q' ho' hq' hclean hHo hFq (by omega)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma high2_run_take (gs : List Gate) (x : List Bool) (j w : ℕ)
    (hw : w < x.length + (gs.take j).length) :
    (run (gs.take j) x).getD w false = (run gs x).getD w false := by
  have hsplit : gs.take j ++ gs.drop j = gs := List.take_append_drop j gs
  have he : run gs x = run (gs.drop j) (run (gs.take j) x) := by
    conv_lhs => rw [← hsplit, run_append]
  rw [he]
  exact (run_input (gs.drop j) (run (gs.take j) x) w
    (by simpa only [run_length] using hw)).symm

lemma high2_take_back (n : ℕ) (gs : List Gate) (hb : BackList n gs) (j : ℕ) :
    BackList n (gs.take j) := by
  apply ((backList_append n (gs.take j) (gs.drop j)).mp ?_).1
  simpa only [List.take_append_drop] using hb

lemma high2_take_mono (gs : List Gate) (hg : MonoList gs) (j : ℕ) :
    MonoList (gs.take j) := by
  apply ((monoList_append (gs.take j) (gs.drop j)).mp ?_).1
  simpa only [List.take_append_drop] using hg


lemma high2_one_outside_cover (n : ℕ) (gs : List Gate) (o q : ℕ)
    (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (hqc : q ∈ Cone n gs o)
    (hcount : (coneGates n gs o).card = (coneGates n gs q).card + 1) :
    coneGates n gs o = insert o (coneGates n gs q) := by
  classical
  have hq : q < n + gs.length := hqo.trans ho
  have hnot : o ∉ coneGates n gs q := by
    intro h
    have hle := cone_le_root n gs q o ((mem_coneGates n gs q o hq).mp h).1
    omega
  have hsub : insert o (coneGates n gs q) ⊆ coneGates n gs o := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwo | hw
    · subst w
      exact (mem_coneGates n gs o o ho).mpr ⟨cone_self n gs o, hon⟩
    · obtain ⟨hwc, hwn⟩ := (mem_coneGates n gs q w hq).mp hw
      exact (mem_coneGates n gs o w ho).mpr
        ⟨cone_trans n gs o q hqc hwc, hwn⟩
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_insert_of_notMem hnot]
  exact hcount.le

lemma high2_one_outside_parent (n : ℕ) (gs : List Gate) (o q : ℕ)
    (ho : o < n + gs.length) (hon : n ≤ o) (hqo : q < o)
    (hqc : q ∈ Cone n gs o)
    (hcount : (coneGates n gs o).card = (coneGates n gs q).card + 1) :
    ∃ g : Gate, gs[o - n]? = some g ∧ q ∈ g.inputs := by
  have hq : q < n + gs.length := hqo.trans ho
  have hcover := high2_one_outside_cover n gs o q ho hon hqo hqc hcount
  obtain ⟨w, hwc, hwn, g, hg, hqg, hqw⟩ :=
    cone_predecessor n gs o q hqc (by omega)
  have hw : w ∈ coneGates n gs o := (mem_coneGates n gs o w ho).mpr ⟨hwc, hwn⟩
  rw [hcover, Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · exact ⟨g, hg, hqg⟩
  · have hle := cone_le_root n gs q w ((mem_coneGates n gs q w hq).mp hw).1
    omega


lemma high2_HK_one_outside_impossible (gs : List Gate) (hg : MonoList gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hqo : q < o)
    (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hcount : (coneGates 6 gs o).card = (coneGates 6 gs q).card + 1) : False := by
  have hl := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  obtain ⟨g, hlookup, hqg⟩ :=
    high2_one_outside_parent 6 gs o q ho hon hqo hqc hcount
  rcases direct_input_comparable 6 gs hg o q ho hon hqo g hlookup hqg with h | h
  · have ht : (run gs [true, true, false, false, true, false]).getD o false = true :=
      hH _ rfl
    have hf : (run gs [true, true, false, false, true, false]).getD q false = false :=
      hK _ rfl
    have hbad := h _ rfl ht
    rw [hf] at hbad
    contradiction
  · have ht : (run gs [true, false, false, true, false, false]).getD q false = true :=
      hK _ rfl
    have hf : (run gs [true, false, false, true, false, false]).getD o false = false :=
      hH _ rfl
    have hbad := h _ rfl ht
    rw [hf] at hbad
    contradiction


lemma high2_J_removable_positive (gs : List Gate) (q : ℕ)
    (hq : q < 6 + gs.length)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x) :
    1 ≤ removableCount 0 gs := by
  have hqn := KJ_output_gate gs q J (Or.inr rfl) hJ
  have h0 : 0 ∈ Cone 6 gs q := essential_of_set 6 gs q 0 J hJ
    [false, false, false, true, false, false] rfl rfl rfl
  obtain ⟨w, hwc, hwn, g, hlookup, h0g, h0w⟩ :=
    cone_predecessor 6 gs q 0 h0 (by omega)
  exact removableCount_user 0 gs g (List.mem_of_getElem? hlookup) h0g


lemma high2_HJ_factor_restrict (gs : List Gate) (hg : MonoList gs)
    (o q w : ℕ)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (hfactor : ∀ x : List Bool, x.length = 6 →
      (run gs x).getD o false =
        ((run gs x).getD q false && (run gs x).getD w false)) :
    ∀ x : List Bool, x.length = 6 →
      (run gs (x.set 0 true)).getD w false = RValue x := by
  let V : List Bool → Bool := fun x => (run gs (x.set 0 true)).getD w false
  apply Q_factor_rigidity V
  · intro x hx k hk hv
    apply run_mono gs hg (x.set 0 true) ((x.set k true).set 0 true)
      (by simp) ?_ w hv
    intro i hi hit
    rw [getD_set_entry (x.set k true) 0 true (by simpa [hx] using (show 0 < 6 by omega))]
    by_cases hi0 : i = 0
    · simp [hi0]
    · rw [if_neg hi0, getD_set_entry x k true (by omega)]
      by_cases hik : i = k
      · simp [hik]
      · rw [if_neg hik]
        simpa [-List.getD_eq_getElem?_getD, getD_set_entry x 0 true (by omega), hi0] using hit
  · intro x hx
    have he := hfactor (x.set 0 true) (by simp [hx])
    rw [hH _ (by simp [hx]), hJ _ (by simp [hx]),
      H_restrict_a x hx, J_restrict_a x hx] at he
    exact he.symm


lemma high2_HJ_direct_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length) (hqo : q < o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (g : Gate) (hlookup : gs[o - 6]? = some g) (hqg : q ∈ g.inputs)
    (hsize : gs.length ≤ 6) : False := by
  have hl := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have hop := direct_input_forces_and 6 gs hg o q ho hon hqo g hlookup hqg
    [true, false, false, true, false, false] rfl (hJ _ rfl) (hH _ rfl)
  obtain ⟨w, hwo, hfactor⟩ := direct_and_factor 6 gs hg o q ho hon hqo g hlookup hqg hop
    [true, true, false, false, true, false] rfl (hH _ rfl)
  have hW := high2_HJ_factor_restrict gs hg o q w hH hJ hfactor
  let ps := gs.take (o - 6)
  have hplen : ps.length = o - 6 := by
    simp only [ps, List.length_take, Nat.min_eq_left (show o - 6 ≤ gs.length by omega)]
  have hpmono : MonoList ps := high2_take_mono gs hg (o - 6)
  have hpback : BackList 6 ps := high2_take_back 6 gs hb (o - 6)
  have hqp : q < 6 + ps.length := by omega
  have hwp : w < 6 + ps.length := by omega
  have hpJ (x : List Bool) (hx : x.length = 6) :
      (run ps x).getD q false = J x := by
    exact (high2_run_take gs x (o - 6) q (by simpa only [hx] using hqp)).trans (hJ x hx)
  have hpR (x : List Bool) (hx : x.length = 6) :
      (run ps (x.set 0 true)).getD w false = RValue x := by
    exact (high2_run_take gs (x.set 0 true) (o - 6) w
      (by simpa only [List.length_set, hx] using hwp)).trans (hW x hx)
  have hpQ (x : List Bool) (hx : x.length = 6) :
      (run ps (x.set 0 true)).getD q false = QValue x :=
    (hpJ _ (by simp [hx])).trans (J_restrict_a x hx)
  have hsaved := high2_J_removable_positive ps q hqp hpJ
  obtain ⟨ts, r, s, ht, htback, htlen, hr, hs, hR, hQ⟩ :=
    restrict_two_outputs 6 ps hpmono hpback 0 true (by omega) w q hwp hqp
      RValue QValue hpR hpQ R_nonconstant Q_nonconstant
  have hbound := RQ_joint_lower ts (binaryList_mono ts ht) r s hr hs hR hQ
  omega

lemma high2_HJ_one_outside_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length) (hqo : q < o)
    (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (hcount : (coneGates 6 gs o).card = (coneGates 6 gs q).card + 1)
    (hsize : gs.length ≤ 6) : False := by
  have hl := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  obtain ⟨g, hlookup, hqg⟩ :=
    high2_one_outside_parent 6 gs o q ho hon hqo hqc hcount
  exact high2_HJ_direct_impossible gs hg hb o q ho hqo hH hJ g hlookup hqg hsize


lemma high2_K_inputs_subset (gs : List Gate) (o : ℕ) (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x) :
    ({0, 1, 3, 5} : Finset ℕ) ⊆ coneInputs 6 gs o := by
  have h0 := essential_of_set 6 gs o 0 K hf
    [false, false, false, true, false, false] rfl rfl rfl
  have h1 := essential_of_set 6 gs o 1 K hf
    [true, false, false, false, false, true] rfl rfl rfl
  have h3 := essential_of_set 6 gs o 3 K hf
    [true, false, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs o 5 K hf
    [true, true, false, false, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs o 0 ho).mpr ⟨h0, by omega⟩
  · exact (mem_coneInputs 6 gs o 1 ho).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs o 3 ho).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs o 5 ho).mpr ⟨h5, by omega⟩

lemma high2_K_cone_lower (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x) :
    3 ≤ (coneGates 6 gs o).card := by
  have hcard : 4 ≤ (coneInputs 6 gs o).card := by
    simpa using Finset.card_le_card (high2_K_inputs_subset gs o ho hf)
  have hbound := cone_card_bound 6 gs hg o ho
  omega

lemma high2_K_setInput (s : Finset ℕ) : K (setInput 6 s) = true ↔
    ({0, 3} : Finset ℕ) ⊆ s ∨ ({0, 1, 5} : Finset ℕ) ⊆ s := by
  unfold K setInput
  rw [getD_ofFn_at _ 0 (by omega), getD_ofFn_at _ 3 (by omega),
    getD_ofFn_at _ 1 (by omega), getD_ofFn_at _ 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  tauto

lemma high2_K_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = K x) :
    formulaTerms φ = ({{0, 3}, {0, 1, 5}} : Finset (Finset ℕ)) := by
  apply formulaTerms_of_semantics φ hp ht K hf
  · intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl
    · rcases ht with rfl | rfl
      · rfl
      · have h := hst (show 3 ∈ ({0, 3} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl
      · have h := hst (show 1 ∈ ({0, 1, 5} : Finset ℕ) by simp)
        simp at h
      · rfl
  · intro s
    rw [high2_K_setInput]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨{0, 3}, Or.inl rfl, h⟩
      · exact ⟨{0, 1, 5}, Or.inr rfl, h⟩
    · rintro ⟨t, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h

lemma high2_K_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {0, 1, 3, 5}) (hl : φ.leaves = 4)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = K x) :
    ∃ χ ψ : DMFormula 6, AndJoin φ (.lit 0 true) χ ∧
      OrJoin χ (.lit 3 true) ψ ∧ AndJoin ψ (.lit 1 true) (.lit 5 true) := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  have hterms := high2_K_formulaTerms φ hp ht hf
  have hne : ({0, 3} : Finset ℕ) ≠ {0, 1, 5} := by
    intro heq
    have h : 3 ∈ ({0, 1, 5} : Finset ℕ) := by rw [← heq]; simp
    simp at h
  have hor : orNodes φ = 1 := formula_one_or_of_two_terms φ ht (by rw [hterms] <;> simp [hne])
  obtain ⟨C, p, q, hoc, hp0, hq0, hC, hin, hterms'⟩ := one_or_core φ ht hor
  have hpos : Positive (.or p q) := occurs_positive _ φ hp hoc
  have htc := occurs_tight (.or p q) φ ht hoc
  obtain ⟨htp, htq, hdis⟩ := formula_tight_pair p q htc
  obtain ⟨hc, hpq⟩ := pair_core_recovery C (formulaInputs p) (formulaInputs q)
    {0, 3} {0, 1, 5} hC hdis hne (hterms'.symm.trans hterms)
  have hc' : C = {0} := by
    rw [hc]
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hleft : ({0, 3} : Finset ℕ) \ C = {3} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hright : ({0, 1, 5} : Finset ℕ) \ C = {1, 5} := by
    rw [hc']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hleft, hright] at hpq
  have hci : formulaInputs (.or p q) = {1, 3, 5} := by
    change formulaInputs p ∪ formulaInputs q = _
    rcases hpq with ⟨hip, hiq⟩ | ⟨hip, hiq⟩ <;>
      rw [hip, hiq] <;> ext i <;> simp only [Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hcl : (.or p q : DMFormula 6).leaves = 3 := by
    rw [← htc, hci] <;> simp
  have hcor : orNodes (.or p q) = 1 := by simp [orNodes, hp0, hq0]
  obtain ⟨i, hj⟩ := one_and_extension (.or p q) φ hp hoc (by omega) (by omega)
  have heq := andJoin_inputs φ (.lit i true) (.or p q) hj
  have heq' : ({0, 1, 3, 5} : Finset ℕ) = {i.val} ∪ {1, 3, 5} := by
    change formulaInputs φ = {i.val} ∪ formulaInputs (.or p q) at heq
    simpa only [hi, hci] using heq
  have hmem : 0 ∈ ({i.val} ∪ {1, 3, 5} : Finset ℕ) := by rw [← heq']; simp
  have hiv : i.val = 0 := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hii : i = (0 : Fin 6) := Fin.ext hiv
  have hj' : AndJoin φ (.lit 0 true) (.or p q) := by simpa only [hii] using hj
  rcases hpq with ⟨hip, hiq⟩ | ⟨hip, hiq⟩
  · have hp' := singleton_positive_shape p (3 : Fin 6) hpos.1 htp hip
    have hq' := pair_zero_or_shape q (1 : Fin 6) 5 (by simp) hpos.2 hq0 htq hiq
    exact ⟨.or p q, q, hj', Or.inl (by rw [hp']), hq'⟩
  · have hq' := singleton_positive_shape q (3 : Fin 6) hpos.2 htq hiq
    have hp' := pair_zero_or_shape p (1 : Fin 6) 5 (by simp) hpos.1 hp0 htp hip
    exact ⟨.or p q, p, hj', Or.inr (by rw [hq']), hp'⟩

lemma high2_K_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = K x)
    (hthree : (coneGates 6 gs o).card = 3) :
    ∃ u v : ℕ, BinaryAt gs u .and 1 5 ∧ BinaryAt gs v .or 3 u ∧
      BinaryAt gs o .and 0 v := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {0, 1, 3, 5} (high2_K_inputs_subset gs o ho hf) (by simp [hthree])
  have hl' : φ.leaves = 4 := by simpa using hl
  have he' (x : List Bool) (hx : x.length = 6) :
      φ.eval (fun i => x.getD i.val false) = K x := (he x hx).trans (hf x hx)
  obtain ⟨χ, ψ, houter, hmid, hinner⟩ := high2_K_formula_shape φ hp hi hl' he'
  obtain ⟨a, v, ho', ha, hχ⟩ := follows_andJoin gs o φ (.lit 0 true) χ hw houter
  obtain ⟨d, u, hv, hd, hψ⟩ := follows_orJoin gs v χ (.lit 3 true) ψ hχ hmid
  obtain ⟨b, f, hu, hb, hf'⟩ := follows_andJoin gs u ψ (.lit 1 true) (.lit 5 true) hψ hinner
  have ha' : a = 0 := ha.1
  have hd' : d = 3 := hd.1
  have hb' : b = 1 := hb.1
  have hf'' : f = 5 := hf'.1
  exact ⟨u, v, by simpa only [hb', hf''] using hu,
    by simpa only [hd'] using hv, by simpa only [ha'] using ho'⟩

lemma high2_K_wiring_cone (gs : List Gate) (o u v : ℕ)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) (z : ℕ) :
    z ∈ Cone 6 gs o ↔
      z = o ∨ z = v ∨ z = u ∨ z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 5 := by
  rw [binaryAt_cone_iff gs o .and 0 v hw z,
    binaryAt_cone_iff gs v .or 3 u hv z,
    binaryAt_cone_iff gs u .and 1 5 hu z,
    cone_input_eq 6 gs 0 (by omega), cone_input_eq 6 gs 1 (by omega),
    cone_input_eq 6 gs 3 (by omega), cone_input_eq 6 gs 5 (by omega)]
  simp only [Set.mem_singleton_iff]
  tauto

lemma high2_K_wiring_gate_set (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) : coneGates 6 gs o = {u, v, o} := by
  have hun := hu.1
  have hvn := hv.1
  have hon := hw.1
  ext z
  rw [mem_coneGates 6 gs o z ho, high2_K_wiring_cone gs o u v hu hv hw z]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

def high2_BFValue (x : List Bool) : Bool := x.getD 1 false && x.getD 5 false

lemma high2_K_wiring_values (gs : List Gate) (o u v : ℕ) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs o .and 0 v) (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD u false = high2_BFValue x ∧
    (run gs x).getD v false = PValue x ∧
    (run gs x).getD o false = K x := by
  have hub : u < 6 + gs.length := hv.2.2.1.trans (hw.2.2.1.trans ho)
  have hvb : v < 6 + gs.length := hw.2.2.1.trans ho
  have heU := binaryAt_run gs u .and 1 5 hu hub (Or.inl rfl) x hx
  have hU : (run gs x).getD u false = high2_BFValue x := by
    simpa [-List.getD_eq_getElem?_getD, high2_BFValue, GateOp.eval, run_input gs x 1 (by omega),
      run_input gs x 5 (by omega)] using heU
  have heV := binaryAt_run gs v .or 3 u hv hvb (Or.inr rfl) x hx
  have hV : (run gs x).getD v false = PValue x := by
    simpa [-List.getD_eq_getElem?_getD, PValue, high2_BFValue, GateOp.eval, run_input gs x 3 (by omega), hU] using heV
  refine ⟨hU, hV, ?_⟩
  have heK := binaryAt_run gs o .and 0 v hw ho (Or.inl rfl) x hx
  simpa [-List.getD_eq_getElem?_getD, K, PValue, GateOp.eval, run_input gs x 0 (by omega), hV] using heK


lemma high2_K_minimum_boundary_lower (gs : List Gate) (q o u v : ℕ)
    (hq : q < 6 + gs.length) (ho : o < 6 + gs.length)
    (hu : BinaryAt gs u .and 1 5) (hv : BinaryAt gs v .or 3 u)
    (hw : BinaryAt gs q .and 0 v)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    5 ≤ (stopBoundary 6 gs (coneGates 6 gs q) o).card := by
  classical
  let A := coneGates 6 gs q
  let B := stopBoundary 6 gs A o
  have hA : A = {u, v, q} := high2_K_wiring_gate_set gs q u v hq hu hv hw
  have he := high2_K_wiring_values gs q u v hq hu hv hw
  have hit (k : ℕ) (x : List Bool) (hx : x.length = 6)
      (h0 : H x = false) (h1 : H (x.set k true) = true)
      (hU : high2_BFValue x = high2_BFValue (x.set k true))
      (hV : PValue x = PValue (x.set k true))
      (hK : K x = K (x.set k true)) : k ∈ B := by
    obtain ⟨w, hwB, hw⟩ := stop_hit_of_set 6 gs A o k ho H hH x hx h0 h1 ∅ (by
      intro z hz _
      have hy : (x.set k true).length = 6 := by simp [hx]
      rw [hA] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (he x hx).1.trans (hU.trans (he _ hy).1.symm)
      · exact (he x hx).2.1.trans (hV.trans (he _ hy).2.1.symm)
      · exact (he x hx).2.2.trans (hK.trans (he _ hy).2.2.symm))
    have hwk : w = k := by simpa using hw
    simpa only [hwk] using hwB
  have h0 : 0 ∈ B := hit 0 [false, true, false, false, true, false]
    rfl rfl rfl rfl rfl rfl
  have h1 : 1 ∈ B := hit 1 [true, false, false, false, true, false]
    rfl rfl rfl rfl rfl rfl
  have h4 : 4 ∈ B := hit 4 [true, true, false, false, false, false]
    rfl rfl rfl rfl rfl rfl
  have h3 : 3 ∈ B := hit 3 [true, true, false, false, false, true]
    rfl rfl rfl rfl rfl rfl
  obtain ⟨w, hwB, hw⟩ := stop_hit_of_set 6 gs A o 5 ho H hH
    [true, true, false, true, false, false] rfl rfl rfl {u} (by
      intro z hz hzu
      rw [hA] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact False.elim (hzu (by simp))
      · exact (he [true, true, false, true, false, false] rfl).2.1.trans (he ([true, true, false, true, false, false].set 5 true) rfl).2.1.symm
      · exact (he [true, true, false, true, false, false] rfl).2.2.trans (he ([true, true, false, true, false, false].set 5 true) rfl).2.2.symm)
  have hwcase : w = 5 ∨ w = u := by simpa using hw
  have hwn0 : w ≠ 0 := by rcases hwcase with rfl | rfl <;> have hn := hu.1 <;> omega
  have hwn1 : w ≠ 1 := by rcases hwcase with rfl | rfl <;> have hn := hu.1 <;> omega
  have hwn3 : w ≠ 3 := by rcases hwcase with rfl | rfl <;> have hn := hu.1 <;> omega
  have hwn4 : w ≠ 4 := by rcases hwcase with rfl | rfl <;> have hn := hu.1 <;> omega
  have hsub : ({w, 0, 1, 3, 4} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hwB
    · exact h0
    · exact h1
    · exact h3
    · exact h4
  have hcard : ({w, 0, 1, 3, 4} : Finset ℕ).card = 5 := by
    simp [hwn0, hwn1, hwn3, hwn4]
  exact hcard ▸ Finset.card_le_card hsub

lemma high2_K_three_extension_lower (gs : List Gate) (hg : MonoList gs)
    (q o : ℕ) (hq : q < 6 + gs.length) (ho : o < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hthree : (coneGates 6 gs q).card = 3) : 7 ≤ gs.length := by
  obtain ⟨u, v, hu, hv, hw⟩ := high2_K_minimum_wiring gs hg q hq hK hthree
  have hboundary := high2_K_minimum_boundary_lower gs q o u v hq ho hu hv hw hH
  have hupper := stop_boundary_total_bound 6 gs hg (coneGates 6 gs q)
    (coneGates_subset_range 6 gs q hq) o ho
  omega


lemma high2_formula_input_has_term {n : ℕ} (φ : DMFormula n)
    (ht : (formulaInputs φ).card = φ.leaves) (i : ℕ)
    (hi : i ∈ formulaInputs φ) : ∃ s ∈ formulaTerms φ, i ∈ s := by
  revert ht hi
  induction φ with
  | lit j b =>
      intro ht hi
      refine ⟨{j.val}, ?_, ?_⟩
      · simp [formulaTerms]
      · simpa only [formulaInputs] using hi
  | and φ ψ ihφ ihψ =>
      intro ht hi
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      have hpφ : (formulaTerms φ).Nonempty := by
        apply Finset.card_pos.mp
        have h := orNodes_bound φ htφ
        omega
      have hpψ : (formulaTerms ψ).Nonempty := by
        apply Finset.card_pos.mp
        have h := orNodes_bound ψ htψ
        omega
      change i ∈ formulaInputs φ ∪ formulaInputs ψ at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨s, hs, his⟩ := ihφ htφ hi
        obtain ⟨t, ht⟩ := hpψ
        exact ⟨s ∪ t, (mem_formulaTerms_and φ ψ (s ∪ t)).mpr ⟨s, hs, t, ht, rfl⟩,
          Finset.mem_union.mpr (Or.inl his)⟩
      · obtain ⟨s, hs⟩ := hpφ
        obtain ⟨t, ht, hit⟩ := ihψ htψ hi
        exact ⟨s ∪ t, (mem_formulaTerms_and φ ψ (s ∪ t)).mpr ⟨s, hs, t, ht, rfl⟩,
          Finset.mem_union.mpr (Or.inr hit)⟩
  | or φ ψ ihφ ihψ =>
      intro ht hi
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      change i ∈ formulaInputs φ ∪ formulaInputs ψ at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨s, hs, his⟩ := ihφ htφ hi
        exact ⟨s, Finset.mem_union.mpr (Or.inl hs), his⟩
      · obtain ⟨s, hs, his⟩ := ihψ htψ hi
        exact ⟨s, Finset.mem_union.mpr (Or.inr hs), his⟩

lemma high2_K_tight_inputs (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = K x) :
    formulaInputs φ ⊆ ({0, 1, 3, 5} : Finset ℕ) := by
  have hterms := high2_K_formulaTerms φ hp ht hf
  intro i hi
  obtain ⟨s, hs, his⟩ := high2_formula_input_has_term φ ht i hi
  rw [hterms] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at his ⊢ <;> tauto

lemma high2_K_four_avoids_e (gs : List Gate) (hg : MonoList gs) (q : ℕ)
    (hq : q < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hfour : (coneGates 6 gs q).card = 4) : 4 ∉ Cone 6 gs q := by
  intro he
  have hI : ({0, 1, 3, 4, 5} : Finset ℕ) ⊆ coneInputs 6 gs q := by
    have hk := high2_K_inputs_subset gs q hq hK
    have he' := (mem_coneInputs 6 gs q 4 hq).mpr ⟨he, by omega⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hk (by simp)
    · exact hk (by simp)
    · exact hk (by simp)
    · exact he'
    · exact hk (by simp)
  obtain ⟨φ, hp, hi, hl, hw, heval⟩ := minimum_formula_of_inputs 6 gs hg q hq
    {0, 1, 3, 4, 5} hI (by simp [hfour])
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl]
  have hsub := high2_K_tight_inputs φ hp ht (fun x hx => (heval x hx).trans (hK x hx))
  have hbad := hsub (show 4 ∈ formulaInputs φ by rw [hi]; simp)
  simp at hbad

lemma high2_K_four_clean_e (gs : List Gate) (hg : MonoList gs) (q : ℕ)
    (hq : q < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hfour : (coneGates 6 gs q).card = 4) : Clean 6 4 gs q := by
  rw [clean_iff_cone]
  intro w hw hlt hwe
  subst w
  exact high2_K_four_avoids_e gs hg q hq hK hfour hw


lemma high2_K_AB_three_impossible (gs : List Gate) (hg : MonoList gs)
    (q p : ℕ) (hq : q < 6 + gs.length) (hp : p < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hAB : ∀ x : List Bool, x.length = 6 → (run gs x).getD p false = ABValue x)
    (hsize : gs.length ≤ 3) : False := by
  have hl := high2_K_cone_lower gs hg q hq hK
  have hu := coneGates_card_le 6 gs q hq
  have hthree : (coneGates 6 gs q).card = 3 := by omega
  have hfull := coneGates_eq_range 6 gs q hq (by omega)
  obtain ⟨u, v, hu, hv, hw⟩ := high2_K_minimum_wiring gs hg q hq hK hthree
  have hp0 := essential_of_set 6 gs p 0 ABValue hAB
    [false, true, false, false, false, false] rfl rfl rfl
  have hp1 := essential_of_set 6 gs p 1 ABValue hAB
    [true, false, false, false, false, false] rfl rfl rfl
  have hpn : 6 ≤ p := by
    by_contra hn
    have hlt : p < 6 := by omega
    rw [cone_input_eq 6 gs p hlt] at hp0 hp1
    simp only [Set.mem_singleton_iff] at hp0 hp1
    omega
  have hpc : p ∈ coneGates 6 gs q := by
    rw [hfull]
    exact Finset.mem_Ico.mpr ⟨hpn, hp⟩
  rw [high2_K_wiring_gate_set gs q u v hq hu hv hw] at hpc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpc
  have he := high2_K_wiring_values gs q u v hq hu hv hw
    [true, true, false, false, false, false] rfl
  have htrue := hAB [true, true, false, false, false, false] rfl
  rcases hpc with rfl | rfl | rfl
  · have hfalse := he.1
    rw [htrue] at hfalse
    contradiction
  · have hfalse := he.2.1
    rw [htrue] at hfalse
    contradiction
  · have hfalse := he.2.2
    rw [htrue] at hfalse
    contradiction


lemma high2_J_inputs_subset (gs : List Gate) (q : ℕ) (hq : q < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x) :
    ({0, 1, 3, 4, 5} : Finset ℕ) ⊆ coneInputs 6 gs q := by
  have h0 := essential_of_set 6 gs q 0 J hf
    [false, false, false, true, false, false] rfl rfl rfl
  have h1 := essential_of_set 6 gs q 1 J hf
    [true, false, false, false, true, false] rfl rfl rfl
  have h3 := essential_of_set 6 gs q 3 J hf
    [true, false, false, false, false, false] rfl rfl rfl
  have h4 := essential_of_set 6 gs q 4 J hf
    [true, true, false, false, false, false] rfl rfl rfl
  have h5 := essential_of_set 6 gs q 5 J hf
    [true, true, false, false, false, false] rfl rfl rfl
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact (mem_coneInputs 6 gs q 0 hq).mpr ⟨h0, by omega⟩
  · exact (mem_coneInputs 6 gs q 1 hq).mpr ⟨h1, by omega⟩
  · exact (mem_coneInputs 6 gs q 3 hq).mpr ⟨h3, by omega⟩
  · exact (mem_coneInputs 6 gs q 4 hq).mpr ⟨h4, by omega⟩
  · exact (mem_coneInputs 6 gs q 5 hq).mpr ⟨h5, by omega⟩

lemma high2_J_cone_lower (gs : List Gate) (hg : MonoList gs) (q : ℕ)
    (hq : q < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x) :
    4 ≤ (coneGates 6 gs q).card := by
  have hcard : 5 ≤ (coneInputs 6 gs q).card := by
    simpa using Finset.card_le_card (high2_J_inputs_subset gs q hq hf)
  have hbound := cone_card_bound 6 gs hg q hq
  omega

lemma high2_J_setInput (s : Finset ℕ) : J (setInput 6 s) = true ↔
    ({0, 3} : Finset ℕ) ⊆ s ∨ ({0, 1, 4} : Finset ℕ) ⊆ s ∨
      ({0, 1, 5} : Finset ℕ) ⊆ s := by
  unfold J setInput
  rw [getD_ofFn_at _ 0 (by omega), getD_ofFn_at _ 3 (by omega),
    getD_ofFn_at _ 1 (by omega), getD_ofFn_at _ 4 (by omega), getD_ofFn_at _ 5 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  tauto

lemma high2_J_formulaTerms (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = J x) :
    formulaTerms φ = ({{0, 3}, {0, 1, 4}, {0, 1, 5}} : Finset (Finset ℕ)) := by
  apply formulaTerms_of_semantics φ hp ht J hf
  · intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl
    · rcases ht with rfl | rfl | rfl
      · rfl
      · have h := hst (show 3 ∈ ({0, 3} : Finset ℕ) by simp)
        simp at h
      · have h := hst (show 3 ∈ ({0, 3} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl | rfl
      · have h := hst (show 1 ∈ ({0, 1, 4} : Finset ℕ) by simp)
        simp at h
      · rfl
      · have h := hst (show 4 ∈ ({0, 1, 4} : Finset ℕ) by simp)
        simp at h
    · rcases ht with rfl | rfl | rfl
      · have h := hst (show 1 ∈ ({0, 1, 5} : Finset ℕ) by simp)
        simp at h
      · have h := hst (show 5 ∈ ({0, 1, 5} : Finset ℕ) by simp)
        simp at h
      · rfl
  · intro s
    rw [high2_J_setInput]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact ⟨{0, 3}, Or.inl rfl, h⟩
      · exact ⟨{0, 1, 4}, Or.inr (Or.inl rfl), h⟩
      · exact ⟨{0, 1, 5}, Or.inr (Or.inr rfl), h⟩
    · rintro ⟨t, rfl | rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

lemma high2_singleton_factor_a (φ ψ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves) (hcard : (formulaTerms φ).card = 1)
    (had : ({0, 3} : Finset ℕ) ∈ formulaTerms (.and φ ψ))
    (habe : ({0, 1, 4} : Finset ℕ) ∈ formulaTerms (.and φ ψ)) :
    φ = .lit 0 true := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  have hsmem : s ∈ formulaTerms φ := by rw [hs]; simp
  have hsub (t : Finset ℕ) (hmem : t ∈ formulaTerms (.and φ ψ)) : s ⊆ t := by
    obtain ⟨u, hu, v, hv, huv⟩ := (mem_formulaTerms_and φ ψ t).mp hmem
    have hus : u = s := by simpa only [hs, Finset.mem_singleton] using hu
    rw [← huv, hus]
    exact Finset.subset_union_left
  have hs0 : s = {0} := by
    have hsad := hsub {0, 3} had
    have hsabe := hsub {0, 1, 4} habe
    have hsub0 : s ⊆ ({0} : Finset ℕ) := by
      intro i hi
      have hiad := hsad hi
      have hiabe := hsabe hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiad hiabe ⊢
      omega
    obtain ⟨i, hi⟩ := formulaTerm_nonempty φ s hsmem
    have hi0 : i = 0 := Finset.mem_singleton.mp (hsub0 hi)
    apply Finset.Subset.antisymm hsub0
    intro j hj
    have hj0 := Finset.mem_singleton.mp hj
    simpa only [hi0, hj0] using hi
  have hinput : formulaInputs φ = {0} := by
    apply Finset.Subset.antisymm
    · intro i hi
      obtain ⟨t, ht', hit⟩ := high2_formula_input_has_term φ ht i hi
      have hts : t = s := by simpa only [hs, Finset.mem_singleton] using ht'
      simpa only [hts, hs0] using hit
    · simpa only [hs0] using formulaTerm_subset φ s hsmem
  exact singleton_positive_shape φ (0 : Fin 6) hp ht hinput

lemma high2_term_and_swap {n : ℕ} (φ ψ : DMFormula n) (s : Finset ℕ)
    (h : s ∈ formulaTerms (.and φ ψ)) : s ∈ formulaTerms (.and ψ φ) := by
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_formulaTerms_and φ ψ s).mp h
  exact (mem_formulaTerms_and ψ φ s).mpr ⟨v, hv, u, hu, (Finset.union_comm v u).trans huv⟩

lemma high2_J_peel_a (φ : DMFormula 6) (hp : Positive φ)
    (ht : (formulaInputs φ).card = φ.leaves)
    (hterms : formulaTerms φ = ({{0, 3}, {0, 1, 4}, {0, 1, 5}} : Finset (Finset ℕ))) :
    ∃ ψ : DMFormula 6, AndJoin φ (.lit 0 true) ψ := by
  have hcard : (formulaTerms φ).card = 3 := by rw [hterms]; decide
  have had : ({0, 3} : Finset ℕ) ∈ formulaTerms φ := by rw [hterms]; simp
  have habe : ({0, 1, 4} : Finset ℕ) ∈ formulaTerms φ := by rw [hterms]; simp
  have hmandatory (s : Finset ℕ) (hs : s ∈ formulaTerms φ) : 0 ∈ s := by
    rw [hterms] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  cases φ with
  | lit i b => simp [formulaTerms] at hcard
  | and φ ψ =>
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      have hφ := orNodes_bound φ htφ
      have hψ := orNodes_bound ψ htψ
      rw [formulaTerms_card_and φ ψ hdis] at hcard
      by_cases hone : (formulaTerms φ).card = 1
      · have he := high2_singleton_factor_a φ ψ hp.1 htφ hone had habe
        exact ⟨ψ, Or.inl (by rw [he])⟩
      · have htwo : (formulaTerms ψ).card = 1 := by
          by_contra hne
          have hlφ : 2 ≤ (formulaTerms φ).card := by omega
          have hlψ : 2 ≤ (formulaTerms ψ).card := by omega
          nlinarith
        have he := high2_singleton_factor_a ψ φ hp.2 htψ htwo
          (high2_term_and_swap φ ψ _ had) (high2_term_and_swap φ ψ _ habe)
        exact ⟨φ, Or.inr (by rw [he])⟩
  | or φ ψ =>
      obtain ⟨htφ, htψ, hdis⟩ := formula_tight_pair φ ψ ht
      have hpφ : (formulaTerms φ).Nonempty := by
        apply Finset.card_pos.mp
        have h := orNodes_bound φ htφ
        omega
      have hpψ : (formulaTerms ψ).Nonempty := by
        apply Finset.card_pos.mp
        have h := orNodes_bound ψ htψ
        omega
      obtain ⟨s, hs⟩ := hpφ
      obtain ⟨t, ht'⟩ := hpψ
      have hs0 := hmandatory s (Finset.mem_union.mpr (Or.inl hs))
      have ht0 := hmandatory t (Finset.mem_union.mpr (Or.inr ht'))
      exact False.elim (Finset.disjoint_left.mp hdis
        (formulaTerm_subset φ s hs hs0) (formulaTerm_subset ψ t ht' ht0))

lemma high2_formula_eval_agree {n : ℕ} (φ : DMFormula n) (x y : Fin n → Bool)
    (h : ∀ i : Fin n, i.val ∈ formulaInputs φ → x i = y i) : φ.eval x = φ.eval y := by
  revert h
  induction φ with
  | lit i b =>
      intro h
      simp [DMFormula.eval, h i (by simp [formulaInputs])]
  | and φ ψ ihφ ihψ =>
      intro h
      have heφ := ihφ (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))
      have heψ := ihψ (fun i hi => h i (Finset.mem_union.mpr (Or.inr hi)))
      simp only [DMFormula.eval, heφ, heψ]
  | or φ ψ ihφ ihψ =>
      intro h
      have heφ := ihφ (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))
      have heψ := ihψ (fun i hi => h i (Finset.mem_union.mpr (Or.inr hi)))
      simp only [DMFormula.eval, heφ, heψ]

lemma high2_J_formula_shape (φ : DMFormula 6) (hp : Positive φ)
    (hi : formulaInputs φ = {0, 1, 3, 4, 5}) (hl : φ.leaves = 5)
    (hf : ∀ x : List Bool, x.length = 6 →
      φ.eval (fun i => x.getD i.val false) = J x) :
    ∃ χ τ υ : DMFormula 6, AndJoin φ (.lit 0 true) χ ∧
      OrJoin τ (.lit 4 true) (.lit 5 true) ∧
      AndJoin υ (.lit 1 true) τ ∧ OrJoin χ (.lit 3 true) υ := by
  have ht : (formulaInputs φ).card = φ.leaves := by rw [hi, hl] <;> simp
  obtain ⟨χ, hj⟩ := high2_J_peel_a φ hp ht (high2_J_formulaTerms φ hp ht hf)
  have hχpos : Positive χ := by
    rcases hj with rfl | rfl
    · exact hp.2
    · exact hp.1
  have hχtight : (formulaInputs χ).card = χ.leaves := by
    rcases hj with rfl | rfl
    · exact (formula_tight_pair _ _ ht).2.1
    · exact (formula_tight_pair _ _ ht).1
  have hχno0 : 0 ∉ formulaInputs χ := by
    rcases hj with rfl | rfl
    · have hd := (formula_tight_pair _ _ ht).2.2
      exact fun h => Finset.disjoint_left.mp hd (by simp [formulaInputs]) h
    · have hd := (formula_tight_pair _ _ ht).2.2
      exact fun h => Finset.disjoint_left.mp hd h (by simp [formulaInputs])
  have hχinputs : formulaInputs χ = {1, 3, 4, 5} := by
    have he := andJoin_inputs φ (.lit 0 true) χ hj
    have he' : ({0} : Finset ℕ) ∪ formulaInputs χ = {0, 1, 3, 4, 5} := by
      simpa only [hi, formulaInputs, Fin.val_zero] using he.symm
    ext i
    by_cases hi0 : i = 0
    · subst i
      simp [hχno0]
    · have hm := Finset.ext_iff.mp he' i
      simpa [hi0] using hm
  have hχleaves : χ.leaves = 4 := by rw [← hχtight, hχinputs] <;> simp
  have hχsem (x : List Bool) (hx : x.length = 6) :
      χ.eval (fun i => x.getD i.val false) = QValue x := by
    have hagree : χ.eval (fun i => (x.set 0 true).getD i.val false) =
        χ.eval (fun i => x.getD i.val false) := by
      apply high2_formula_eval_agree
      intro i hi'
      have hi0 : i.val ≠ 0 := by
        intro heq
        exact hχno0 (by simpa only [heq] using hi')
      simp [-List.getD_eq_getElem?_getD, getD_set_entry x 0 true (by omega), hi0]
    have he := hf (x.set 0 true) (by simp [hx])
    rw [J_restrict_a x hx] at he
    rcases hj with hj | hj <;> rw [hj] at he <;>
      simp only [DMFormula.eval] at he <;>
      rw [hagree] at he <;>
      simpa [-List.getD_eq_getElem?_getD, getD_set_entry x 0 true (by omega)] using he
  obtain ⟨τ, υ, hτ, hυ, hχ⟩ := Q_formula_shape χ hχpos hχinputs hχleaves hχsem
  exact ⟨χ, τ, υ, hj, hτ, hυ, hχ⟩

lemma high2_J_minimum_wiring (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hf : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = J x)
    (hfour : (coneGates 6 gs o).card = 4) :
    ∃ t u v : ℕ, BinaryAt gs t .or 4 5 ∧ BinaryAt gs u .and 1 t ∧
      BinaryAt gs v .or 3 u ∧ BinaryAt gs o .and 0 v := by
  obtain ⟨φ, hp, hi, hl, hw, he⟩ := minimum_formula_of_inputs 6 gs hg o ho
    {0, 1, 3, 4, 5} (high2_J_inputs_subset gs o ho hf) (by simp [hfour])
  obtain ⟨χ, τ, υ, houter, hτ, hυ, hχ⟩ := high2_J_formula_shape φ hp hi
    (by simpa using hl) (fun x hx => (he x hx).trans (hf x hx))
  obtain ⟨a, v, ho', ha, hχ'⟩ := follows_andJoin gs o φ (.lit 0 true) χ hw houter
  obtain ⟨d, u, hv, hd, hυ'⟩ := follows_orJoin gs v χ (.lit 3 true) υ hχ' hχ
  obtain ⟨b, t, hu, hb, hτ'⟩ := follows_andJoin gs u υ (.lit 1 true) τ hυ' hυ
  obtain ⟨e, f, ht, he', hf'⟩ := follows_orJoin gs t τ (.lit 4 true) (.lit 5 true) hτ' hτ
  have ha' : a = 0 := ha.1
  have hd' : d = 3 := hd.1
  have hb' : b = 1 := hb.1
  have he'' : e = 4 := he'.1
  have hf'' : f = 5 := hf'.1
  exact ⟨t, u, v, by simpa only [he'', hf''] using ht,
    by simpa only [hb'] using hu, by simpa only [hd'] using hv,
    by simpa only [ha'] using ho'⟩

lemma high2_J_wiring_gate_set (gs : List Gate) (q t u v : ℕ)
    (hq : q < 6 + gs.length)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hv : BinaryAt gs v .or 3 u) (hw : BinaryAt gs q .and 0 v) :
    coneGates 6 gs q = {t, u, v, q} := by
  have htn := ht.1
  have hun := hu.1
  have hvn := hv.1
  have hqn := hw.1
  ext z
  rw [mem_coneGates 6 gs q z hq, binaryAt_cone_iff gs q .and 0 v hw z,
    cone_input_eq 6 gs 0 (by omega), Q_wiring_cone gs v t u ht hu hv z]
  simp only [Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma high2_J_wiring_values (gs : List Gate) (q t u v : ℕ)
    (hq : q < 6 + gs.length)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hv : BinaryAt gs v .or 3 u) (hw : BinaryAt gs q .and 0 v)
    (x : List Bool) (hx : x.length = 6) :
    (run gs x).getD t false = (x.getD 4 false || x.getD 5 false) ∧
    (run gs x).getD u false = (x.getD 1 false && (x.getD 4 false || x.getD 5 false)) ∧
    (run gs x).getD v false = QValue x ∧
    (run gs x).getD q false = J x := by
  have hvb : v < 6 + gs.length := hw.2.2.1.trans hq
  obtain ⟨heT, heU, heV⟩ := Q_wiring_values gs v t u hvb ht hu hv x hx
  refine ⟨heT, heU, heV, ?_⟩
  have heJ := binaryAt_run gs q .and 0 v hw hq (Or.inl rfl) x hx
  simpa [-List.getD_eq_getElem?_getD, J, QValue, GateOp.eval, run_input gs x 0 (by omega), heV] using heJ


lemma high2_J_minimum_boundary_lower (gs : List Gate) (q o t u v : ℕ)
    (hq : q < 6 + gs.length) (ho : o < 6 + gs.length)
    (ht : BinaryAt gs t .or 4 5) (hu : BinaryAt gs u .and 1 t)
    (hv : BinaryAt gs v .or 3 u) (hw : BinaryAt gs q .and 0 v)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x) :
    4 ≤ (stopBoundary 6 gs (coneGates 6 gs q) o).card := by
  classical
  let A := coneGates 6 gs q
  let B := stopBoundary 6 gs A o
  have hA : A = {t, u, v, q} := high2_J_wiring_gate_set gs q t u v hq ht hu hv hw
  have he := high2_J_wiring_values gs q t u v hq ht hu hv hw
  have h3 : 3 ∈ B := by
    obtain ⟨z, hzB, hz⟩ := stop_hit_of_set 6 gs A o 3 ho H hH
      [true, true, false, false, false, true] rfl rfl rfl ∅ (by
        intro z hz _
        rw [hA] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (he [true, true, false, false, false, true] rfl).1.trans (he ([true, true, false, false, false, true].set 3 true) rfl).1.symm
        · exact (he [true, true, false, false, false, true] rfl).2.1.trans (he ([true, true, false, false, false, true].set 3 true) rfl).2.1.symm
        · exact (he [true, true, false, false, false, true] rfl).2.2.1.trans (he ([true, true, false, false, false, true].set 3 true) rfl).2.2.1.symm
        · exact (he [true, true, false, false, false, true] rfl).2.2.2.trans (he ([true, true, false, false, false, true].set 3 true) rfl).2.2.2.symm)
    have hz3 : z = 3 := by simpa using hz
    simpa only [hz3] using hzB
  obtain ⟨a, haB, ha⟩ := stop_hit_of_set 6 gs A o 0 ho H hH
    [false, true, false, false, true, false] rfl rfl rfl {q} (by
      intro z hz hzq
      rw [hA] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (he [false, true, false, false, true, false] rfl).1.trans (he ([false, true, false, false, true, false].set 0 true) rfl).1.symm
      · exact (he [false, true, false, false, true, false] rfl).2.1.trans (he ([false, true, false, false, true, false].set 0 true) rfl).2.1.symm
      · exact (he [false, true, false, false, true, false] rfl).2.2.1.trans (he ([false, true, false, false, true, false].set 0 true) rfl).2.2.1.symm
      · exact False.elim (hzq (by simp)))
  obtain ⟨b, hbB, hb⟩ := stop_hit_of_set 6 gs A o 1 ho H hH
    [true, false, false, true, false, true] rfl rfl rfl {u} (by
      intro z hz hzu
      rw [hA] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (he [true, false, false, true, false, true] rfl).1.trans (he ([true, false, false, true, false, true].set 1 true) rfl).1.symm
      · exact False.elim (hzu (by simp))
      · exact (he [true, false, false, true, false, true] rfl).2.2.1.trans (he ([true, false, false, true, false, true].set 1 true) rfl).2.2.1.symm
      · exact (he [true, false, false, true, false, true] rfl).2.2.2.trans (he ([true, false, false, true, false, true].set 1 true) rfl).2.2.2.symm)
  have heDemand : ∃ e ∈ B, e = 4 ∨ e = 5 := by
    have hout : (run gs [true, true, false, false, true, false]).getD o false ≠
        (run gs [true, true, false, false, false, true]).getD o false := by
      rw [hH _ rfl, hH _ rfl]
      simp [H]
    obtain ⟨e, heB, hne⟩ := stop_boundary_distinguishes 6 gs A o ho
      [true, true, false, false, true, false] [true, true, false, false, false, true]
      rfl rfl hout
    refine ⟨e, heB, ?_⟩
    by_contra hnot
    have he4 : e ≠ 4 := fun h => hnot (Or.inl h)
    have he5 : e ≠ 5 := fun h => hnot (Or.inr h)
    obtain ⟨hec, hbd⟩ := (mem_stopBoundary 6 gs A o e ho).mp heB
    apply hne
    rcases hbd with hinput | heA
    · rw [run_input gs _ e (by simpa using hinput), run_input gs _ e (by simpa using hinput)]
      change (([true, true, false, false, false, false] : List Bool).set 4 true).getD e false =
        (([true, true, false, false, false, false] : List Bool).set 5 true).getD e false
      rw [getD_set_entry _ 4 true (by simp), getD_set_entry _ 5 true (by simp),
        if_neg he4, if_neg he5]
    · rw [hA] at heA
      simp only [Finset.mem_insert, Finset.mem_singleton] at heA
      rcases heA with rfl | rfl | rfl | rfl
      · exact (he [true, true, false, false, true, false] rfl).1.trans (he [true, true, false, false, false, true] rfl).1.symm
      · exact (he [true, true, false, false, true, false] rfl).2.1.trans (he [true, true, false, false, false, true] rfl).2.1.symm
      · exact (he [true, true, false, false, true, false] rfl).2.2.1.trans (he [true, true, false, false, false, true] rfl).2.2.1.symm
      · exact (he [true, true, false, false, true, false] rfl).2.2.2.trans (he [true, true, false, false, false, true] rfl).2.2.2.symm
  obtain ⟨e, heB, hecase⟩ := heDemand
  have hacase : a = 0 ∨ a = q := by simpa using ha
  have hbcase : b = 1 ∨ b = u := by simpa using hb
  have hqn : 6 ≤ q := hw.1
  have hun : 6 ≤ u := hu.1
  have huq : u < q := hv.2.2.1.trans hw.2.2.1
  have ha3 : a ≠ 3 := by omega
  have hb3 : b ≠ 3 := by omega
  have he3 : e ≠ 3 := by omega
  have hab : a ≠ b := by omega
  have hae : a ≠ e := by omega
  have hbe : b ≠ e := by omega
  have hsub : ({a, b, e, 3} : Finset ℕ) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact haB
    · exact hbB
    · exact heB
    · exact h3
  have hcard : ({a, b, e, 3} : Finset ℕ).card = 4 := by
    simp [ha3, hb3, he3, hab, hae, hbe]
  exact hcard ▸ Finset.card_le_card hsub

lemma high2_J_four_extension_lower (gs : List Gate) (hg : MonoList gs)
    (q o : ℕ) (hq : q < 6 + gs.length) (ho : o < 6 + gs.length)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hfour : (coneGates 6 gs q).card = 4) : 7 ≤ gs.length := by
  obtain ⟨t, u, v, ht, hu, hv, hw⟩ := high2_J_minimum_wiring gs hg q hq hJ hfour
  have hboundary := high2_J_minimum_boundary_lower gs q o t u v hq ho ht hu hv hw hH
  have hupper := stop_boundary_total_bound 6 gs hg (coneGates 6 gs q)
    (coneGates_subset_range 6 gs q hq) o ho
  omega


lemma high2_HJ_nested_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length)
    (hqo : q < o) (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hJ : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = J x)
    (hsize : gs.length ≤ 6) : False := by
  have hq : q < 6 + gs.length := hqo.trans ho
  have hmin := high2_J_cone_lower gs hg q hq hJ
  have hHmin := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have hproper := proper_cone_gate_bound 6 gs o q ho hon hqo
  by_cases hfour : (coneGates 6 gs q).card = 4
  · have h := high2_J_four_extension_lower gs hg q o hq ho hJ hH hfour
    omega
  · obtain ⟨g, hlookup, hqg⟩ := one_outside_parent 6 gs o q ho hon hqo hqc (by omega)
    exact high2_HJ_direct_impossible gs hg hb o q ho hqo hH hJ g hlookup hqg hsize

lemma high2_HK_nested_remaining (gs : List Gate) (hg : MonoList gs)
    (o q : ℕ) (ho : o < 6 + gs.length) (hqo : q < o) (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hsize : gs.length ≤ 6) : (coneGates 6 gs q).card = 4 ∧ Clean 6 4 gs q := by
  have hq : q < 6 + gs.length := hqo.trans ho
  have hmin := high2_K_cone_lower gs hg q hq hK
  have hHmin := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have hproper := proper_cone_gate_bound 6 gs o q ho hon hqo
  have hthree : (coneGates 6 gs q).card ≠ 3 := by
    intro h3
    have h := high2_K_three_extension_lower gs hg q o hq ho hK hH h3
    omega
  have hfour : (coneGates 6 gs q).card = 4 := by
    by_contra h4
    have hcover : (coneGates 6 gs o).card = (coneGates 6 gs q).card + 1 := by
      have hupper := coneGates_card_le 6 gs o ho
      have hsub : insert o (coneGates 6 gs q) ⊆ coneGates 6 gs o := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwo | hw
        · subst w
          exact (mem_coneGates 6 gs o o ho).mpr ⟨cone_self 6 gs o, hon⟩
        · obtain ⟨hwc, hwn⟩ := (mem_coneGates 6 gs q w hq).mp hw
          exact (mem_coneGates 6 gs o w ho).mpr ⟨cone_trans 6 gs o q hqc hwc, hwn⟩
      have hnot : o ∉ coneGates 6 gs q := by
        intro hm
        have hle := cone_le_root 6 gs q o ((mem_coneGates 6 gs q o hq).mp hm).1
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega
    exact high2_HK_one_outside_impossible gs hg o q ho hqo hqc hH hK hcover
  exact ⟨hfour, high2_K_four_clean_e gs hg q hq hK hfour⟩


lemma high2_clean_joint_six_remaining (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length) (hq : q < 6 + gs.length)
    (hclean : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hsize : gs.length ≤ 6) :
    L = K ∧ gs.length = 6 ∧ (coneGates 6 gs o).card = 6 ∧
      q ∈ Cone 6 gs o ∧ q < o ∧ (coneGates 6 gs q).card = 4 ∧ Clean 6 4 gs q := by
  obtain ⟨hlen, hcard, hqc, hqo⟩ := HKJ_six_gate_nested gs hg hb o q ho hq hH L hL houtput hsize
  have hm := binaryList_mono gs hg
  rcases hL with rfl | rfl
  · obtain ⟨hfour, heclean⟩ := high2_HK_nested_remaining gs hm o q ho hqo hqc hH houtput hsize
    exact ⟨rfl, hlen, hcard, hqc, hqo, hfour, heclean⟩
  · exact False.elim (high2_HJ_nested_impossible gs hm hb o q ho hqo hqc hH houtput hsize)



lemma high2_force_zero_le (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (i : ℕ) (x : List Bool) (hx : x.length = n) :
    ∀ w, (run (forceAt gs i false) x).getD w false = true →
      (run gs x).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      by_cases hin : w < n
      · rw [run_input _ _ _ (by omega), run_input _ _ _ (by omega)]
        exact id
      · by_cases hvalid : w < n + gs.length
        · let j := w - n
          have hj : j < gs.length := by dsimp [j]; omega
          have hwj : n + j = w := by dsimp [j]; omega
          by_cases hji : j = i
          · have hw : w = n + i := by omega
            rw [hw, forceAt_value n gs i (by omega) false x hx]
            intro hbad
            contradiction
          · have hf := run_gate (forceAt gs i false) x j
              (by simpa [forceAt_length] using hj)
            have ho := run_gate gs x j hj
            rw [hx, hwj, forceAt_get gs i j false hj, if_neg hji] at hf
            rw [hx, hwj] at ho
            rw [hf, ho]
            apply gate_map_mono gs[j]
              (hg _ (List.mem_of_getElem? (List.getElem?_eq_getElem hj)))
            intro u hu
            by_cases huw : u < w
            · simp only [if_pos huw]
              exact ih u huw
            · simpa only [if_neg huw] using (id : false = true → false = true)
        · rw [run_invalid _ _ _ (by rw [hx, forceAt_length]; omega)]
          intro hbad
          contradiction

lemma high2_run_setInput_mono (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (s : Finset ℕ) (x : List Bool) (hx : x.length = n)
    (hs : ∀ j ∈ s, x.getD j false = true) (w : ℕ) :
    (run gs (setInput n s)).getD w false = true →
      (run gs x).getD w false = true := by
  apply run_mono gs hg (setInput n s) x (by simp [setInput, hx])
  intro j hj htrue
  have hjn : j < n := by simpa [setInput] using hj
  rw [getD_setInput n s j hjn] at htrue
  exact hs j (of_decide_eq_true htrue)


lemma high2_force_zero_preserves (n : ℕ) (gs : List Gate) (hg : MonoList gs)
    (i o : ℕ) (P : List Bool → Bool)
    (hP : ∀ x : List Bool, x.length = n → (run gs x).getD o false = P x)
    (hwitness : ∀ x : List Bool, x.length = n → P x = true →
      ∃ s : Finset ℕ, P (setInput n s) = true ∧
        (run gs (setInput n s)).getD (n + i) false = false ∧
        ∀ j ∈ s, x.getD j false = true) :
    ∀ x : List Bool, x.length = n →
      (run (forceAt gs i false) x).getD o false = P x := by
  intro x hx
  have hforward : (run (forceAt gs i false) x).getD o false = true → P x = true := by
    intro h
    rw [← hP x hx]
    exact high2_force_zero_le n gs hg i x hx o h
  have hback : P x = true → (run (forceAt gs i false) x).getD o false = true := by
    intro h
    obtain ⟨s, hsP, hsW, hsx⟩ := hwitness x hx h
    have hlen : (setInput n s).length = n := by simp [setInput]
    have hagree := forceAt_agree_actual n gs i false (setInput n s) hlen hsW o
    have hsmall : (run (forceAt gs i false) (setInput n s)).getD o false = true :=
      hagree.trans ((hP _ hlen).trans hsP)
    exact high2_run_setInput_mono n (forceAt gs i false)
      (forceAt_mono gs hg i false) s x hx hsx o hsmall
  cases hnew : (run (forceAt gs i false) x).getD o false with
  | false =>
      cases hp : P x with
      | false => rfl
      | true => have h := hback hp; rw [hnew] at h; contradiction
  | true => exact (hforward hnew).symm

lemma high2_force_zero_K_AB (gs : List Gate) (hg : MonoList gs)
    (i q p : ℕ)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hAB : ∀ x : List Bool, x.length = 6 → (run gs x).getD p false = ABValue x)
    (had : (run gs (setInput 6 {0, 3})).getD (6 + i) false = false)
    (habf : (run gs (setInput 6 {0, 1, 5})).getD (6 + i) false = false)
    (hab : (run gs (setInput 6 {0, 1})).getD (6 + i) false = false) :
    (∀ x : List Bool, x.length = 6 →
      (run (forceAt gs i false) x).getD q false = K x) ∧
    (∀ x : List Bool, x.length = 6 →
      (run (forceAt gs i false) x).getD p false = ABValue x) := by
  constructor
  · apply high2_force_zero_preserves 6 gs hg i q K hK
    intro x hx ht
    change (x.getD 0 false &&
      (x.getD 3 false || (x.getD 1 false && x.getD 5 false))) = true at ht
    obtain ⟨ha, hdf⟩ := Bool.and_eq_true_iff.mp ht
    rcases Bool.or_eq_true_iff.mp hdf with hd | hbf
    · refine ⟨{0, 3}, (high2_K_setInput _).mpr (Or.inl (by simp)), had, ?_⟩
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ha
      · exact hd
    · obtain ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hbf
      refine ⟨{0, 1, 5}, (high2_K_setInput _).mpr (Or.inr (by simp)), habf, ?_⟩
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hf
  · apply high2_force_zero_preserves 6 gs hg i p ABValue hAB
    intro x hx ht
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    refine ⟨{0, 1}, ?_, hab, ?_⟩
    · simp [-List.getD_eq_getElem?_getD, ABValue, getD_setInput]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ha
      · exact hb

lemma high2_prune_force_one (n : ℕ) (gs : List Gate)
    (hg : MonoList gs) (hb : BackList n gs)
    (S : Set ℕ) (hcl : Closed n gs S) (A : Finset ℕ)
    (hkeep : ∀ w ∈ S, n ≤ w → w ∈ A)
    (i : ℕ) (hi : i < gs.length) (hiA : n + i ∈ A) (b : Bool) :
    ∃ ts : List Gate, ∃ ρ : ℕ → Bool ⊕ ℕ,
      BinaryList ts ∧ BackList n ts ∧ ts.length + 1 ≤ A.card ∧
      (∀ w < n + gs.length, RefValid (n + ts.length) (ρ w)) ∧
      (∀ x : List Bool, x.length = n → ∀ w ∈ S, w < n + gs.length →
        refValue (run ts x) (ρ w) = (run (forceAt gs i b) x).getD w false) := by
  let fs := forceAt gs i b
  let ms := maskFrom n A fs
  let t := compact n n ms Sum.inr
  have hfm := forceAt_mono gs hg i b
  have hfb := forceAt_back n gs hb i b
  have hmm := maskFrom_mono n A fs hfm
  have hmb := maskFrom_back n A fs hfb
  have hinit : ∀ w < n, RefValid n (Sum.inr w) := fun _ hw => hw
  have ht := compact_shape n n ms Sum.inr hmm hmb hinit
  refine ⟨t.1, t.2, compact_binary _ _ _ _, ht.2.1, ?_, ?_, ?_⟩
  · have hsave := compact_mask_force_saving n n A gs Sum.inr hg hb hinit i hi hiA b
    have hbound := retainedCount_le n A gs
    dsimp [t, ms, fs]
    omega
  · intro w hw
    exact ht.2.2.2 w (by simpa [ms, fs, maskFrom_length, forceAt_length] using hw)
  · intro x hx w hw hwv
    have hc := compact_simulation n n ms Sum.inr hmm hmb hinit x x hx hx
      (fun _ _ => rfl) w (by simpa [ms, fs, maskFrom_length, forceAt_length] using hwv)
    exact hc.trans (maskFrom_agree n A fs S (forceAt_closed n gs i b S hcl)
      hkeep x hx w hw)


lemma high2_K_four_removable_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (q p w : ℕ) (hq : q < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hAB : ∀ x : List Bool, x.length = 6 → (run gs x).getD p false = ABValue x)
    (hpc : p ∈ Cone 6 gs q) (hwc : w ∈ Cone 6 gs q) (hwn : 6 ≤ w)
    (hfour : (coneGates 6 gs q).card = 4)
    (had : (run gs (setInput 6 {0, 3})).getD w false = false)
    (habf : (run gs (setInput 6 {0, 1, 5})).getD w false = false)
    (hab : (run gs (setInput 6 {0, 1})).getD w false = false) : False := by
  have hp : p < 6 + gs.length := cone_bounded 6 gs q hq p hpc
  have hw : w < 6 + gs.length := cone_bounded 6 gs q hq w hwc
  let i := w - 6
  have hi : i < gs.length := by dsimp [i]; omega
  have hwi : 6 + i = w := by dsimp [i]; omega
  have hsave := high2_force_zero_K_AB gs hg i q p hK hAB
    (by simpa only [hwi] using had) (by simpa only [hwi] using habf)
    (by simpa only [hwi] using hab)
  obtain ⟨ts, ρ, hbin, hback, hcount, hvalid, heval⟩ :=
    high2_prune_force_one 6 gs hg hb (Cone 6 gs q) (cone_closed 6 gs q)
      (coneGates 6 gs q)
      (fun v hv hvn => (mem_coneGates 6 gs q v hq).mpr ⟨hv, hvn⟩)
      i hi (by rw [hwi]; exact (mem_coneGates 6 gs q w hq).mpr ⟨hwc, hwn⟩) false
  have hKn : ∃ x y : List Bool, x.length = 6 ∧ y.length = 6 ∧ K x ≠ K y :=
    ⟨[false, false, false, false, false, false],
      [true, false, false, true, false, false], rfl, rfl, by simp [K]⟩
  have hABn : ∃ x y : List Bool, x.length = 6 ∧ y.length = 6 ∧ ABValue x ≠ ABValue y :=
    ⟨[false, false, false, false, false, false],
      [true, true, false, false, false, false], rfl, rfl, by simp [ABValue]⟩
  obtain ⟨q', hq', hrq, hK'⟩ := ref_output_of_nonconstant 6 ts (ρ q) K
    (hvalid q hq)
    (fun x hx => (heval x hx q (cone_self 6 gs q) hq).trans (hsave.1 x hx)) hKn
  obtain ⟨p', hp', hrp, hAB'⟩ := ref_output_of_nonconstant 6 ts (ρ p) ABValue
    (hvalid p hp)
    (fun x hx => (heval x hx p hpc hp).trans (hsave.2 x hx)) hABn
  exact high2_K_AB_three_impossible ts (binaryList_mono ts hbin)
    q' p' hq' hp' hK' hAB' (by omega)

def high2_ABDFValue (x : List Bool) : Bool :=
  ABValue x && (x.getD 3 false && x.getD 5 false)

lemma high2_clean_set_e (gs : List Gate) (w : ℕ) (hc : Clean 6 4 gs w)
    (x : List Bool) (hx : x.length = 6) (b : Bool) :
    (run gs (x.set 4 b)).getD w false = (run gs x).getD w false := by
  apply run_agree_clean 6 4 gs w hc (x.set 4 b) x (by simp [hx]) hx
  intro j hj hj4
  simp [-List.getD_eq_getElem?_getD, getD_set_entry x 4 b (by omega), hj4]


lemma high2_two_gate_factors (gs : List Gate) (hg : MonoList gs)
    (u v : ℕ) (hu : Clean 6 4 gs u) (hv : Clean 6 4 gs v)
    (hnormal :
      (∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false && (run gs x).getD u false) ||
          (run gs x).getD v false) = H x) ∨
      (∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false || (run gs x).getD u false) &&
          (run gs x).getD v false) = H x)) :
    ∃ p w : ℕ, (p = u ∧ w = v ∨ p = v ∧ w = u) ∧
      (∀ x : List Bool, x.length = 6 → (run gs x).getD p false = ABValue x) ∧
      (∀ x : List Bool, x.length = 6 →
        (ABValue x && (run gs x).getD w false) = high2_ABDFValue x) := by
  rcases hnormal with hnormal | hnormal
  · have hV : ∀ x : List Bool, x.length = 6 →
        (run gs x).getD v false = high2_ABDFValue x := by
      intro x hx
      have h := hnormal (x.set 4 false) (by simp [hx])
      rw [high2_clean_set_e gs u hu x hx false,
        high2_clean_set_e gs v hv x hx false] at h
      simpa [-List.getD_eq_getElem?_getD, H, ABValue, high2_ABDFValue, getD_set_entry x 4 false (by omega)] using h
    have hUV : ∀ x : List Bool, x.length = 6 →
        ((run gs x).getD u false || (run gs x).getD v false) = ABValue x := by
      intro x hx
      have h := hnormal (x.set 4 true) (by simp [hx])
      rw [high2_clean_set_e gs u hu x hx true,
        high2_clean_set_e gs v hv x hx true] at h
      simpa [-List.getD_eq_getElem?_getD, H, ABValue, getD_set_entry x 4 true (by omega)] using h
    have hUbase : (run gs (setInput 6 {0, 1})).getD u false = true := by
      have h := hUV (setInput 6 {0, 1}) (by simp [setInput])
      rw [hV _ (by simp [setInput])] at h
      simpa [-List.getD_eq_getElem?_getD, ABValue, high2_ABDFValue, getD_setInput] using h
    have hU : ∀ x : List Bool, x.length = 6 →
        (run gs x).getD u false = ABValue x := by
      intro x hx
      have hforward : (run gs x).getD u false = true → ABValue x = true := by
        intro ht
        rw [← hUV x hx, ht] <;> rfl
      have hback : ABValue x = true → (run gs x).getD u false = true := by
        intro ht
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
        apply high2_run_setInput_mono 6 gs hg {0, 1} x hx ?_ u hUbase
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact ha
        · exact hb
      cases hval : (run gs x).getD u false with
      | false =>
          cases hab : ABValue x with
          | false => rfl
          | true => have h := hback hab; rw [hval] at h; contradiction
      | true => exact (hforward hval).symm
    refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, hU, ?_⟩
    intro x hx
    rw [hV x hx]
    simp [high2_ABDFValue, ← Bool.and_assoc]
  · have hV : ∀ x : List Bool, x.length = 6 →
        (run gs x).getD v false = ABValue x := by
      intro x hx
      have h := hnormal (x.set 4 true) (by simp [hx])
      rw [high2_clean_set_e gs u hu x hx true,
        high2_clean_set_e gs v hv x hx true] at h
      simpa [-List.getD_eq_getElem?_getD, H, ABValue, getD_set_entry x 4 true (by omega)] using h
    refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, hV, ?_⟩
    intro x hx
    have h := hnormal (x.set 4 false) (by simp [hx])
    rw [high2_clean_set_e gs u hu x hx false,
      high2_clean_set_e gs v hv x hx false, hV x hx] at h
    simpa [-List.getD_eq_getElem?_getD, H, ABValue, high2_ABDFValue,
      getD_set_entry x 4 false (by omega), Bool.and_comm] using h

lemma high2_product_removal_pattern (gs : List Gate) (hg : MonoList gs) (w : ℕ)
    (hprod : ∀ x : List Bool, x.length = 6 →
      (ABValue x && (run gs x).getD w false) = high2_ABDFValue x) :
    6 ≤ w ∧
      (run gs (setInput 6 {0, 3})).getD w false = false ∧
      (run gs (setInput 6 {0, 1, 5})).getD w false = false ∧
      (run gs (setInput 6 {0, 1})).getD w false = false := by
  have habf : (run gs (setInput 6 {0, 1, 5})).getD w false = false := by
    have h := hprod (setInput 6 {0, 1, 5}) (by simp [setInput])
    simpa [-List.getD_eq_getElem?_getD, ABValue, high2_ABDFValue, getD_setInput] using h
  have habd : (run gs (setInput 6 {0, 1, 3})).getD w false = false := by
    have h := hprod (setInput 6 {0, 1, 3}) (by simp [setInput])
    simpa [-List.getD_eq_getElem?_getD, ABValue, high2_ABDFValue, getD_setInput] using h
  have hab : (run gs (setInput 6 {0, 1})).getD w false = false := by
    have h := hprod (setInput 6 {0, 1}) (by simp [setInput])
    simpa [-List.getD_eq_getElem?_getD, ABValue, high2_ABDFValue, getD_setInput] using h
  have hfull : (run gs (setInput 6 {0, 1, 3, 5})).getD w false = true := by
    have h := hprod (setInput 6 {0, 1, 3, 5}) (by simp [setInput])
    simpa [-List.getD_eq_getElem?_getD, ABValue, high2_ABDFValue, getD_setInput] using h
  have hwn : 6 ≤ w := by
    by_contra hn
    have hw : w < 6 := by omega
    have hinput (s : Finset ℕ) :
        (run gs (setInput 6 s)).getD w false = decide (w ∈ s) := by
      rw [run_input _ _ _ (by simpa [setInput] using hw), getD_setInput 6 s w hw]
    rw [hinput] at hfull habf habd
    have hmem : w ∈ ({0, 1, 3, 5} : Finset ℕ) := of_decide_eq_true hfull
    have hnotf : w ∉ ({0, 1, 5} : Finset ℕ) := by simpa using habf
    have hnotd : w ∉ ({0, 1, 3} : Finset ℕ) := by simpa using habd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hnotf hnotd
    tauto
  refine ⟨hwn, ?_, habf, hab⟩
  cases had : (run gs (setInput 6 {0, 3})).getD w false with
  | false => rfl
  | true =>
      have h := high2_run_setInput_mono 6 gs hg {0, 3}
        (setInput 6 {0, 1, 3}) (by simp [setInput]) (by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [-List.getD_eq_getElem?_getD, getD_setInput]) w had
      rw [habd] at h
      contradiction


lemma high2_K_four_two_gate_normal_impossible (gs : List Gate) (hg : MonoList gs)
    (hb : BackList 6 gs) (q u v : ℕ) (hq : q < 6 + gs.length)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hfour : (coneGates 6 gs q).card = 4)
    (huB : u < 6 ∨ u ∈ Cone 6 gs q) (hvB : v < 6 ∨ v ∈ Cone 6 gs q)
    (hu : Clean 6 4 gs u) (hv : Clean 6 4 gs v)
    (hnormal :
      (∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false && (run gs x).getD u false) ||
          (run gs x).getD v false) = H x) ∨
      (∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false || (run gs x).getD u false) &&
          (run gs x).getD v false) = H x)) : False := by
  obtain ⟨p, w, hpw, hAB, hprod⟩ := high2_two_gate_factors gs hg u v hu hv hnormal
  have hpB : p < 6 ∨ p ∈ Cone 6 gs q := by
    rcases hpw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huB
    · exact hvB
  have hwB : w < 6 ∨ w ∈ Cone 6 gs q := by
    rcases hpw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvB
    · exact huB
  have hpn : 6 ≤ p := by
    have hp0 := essential_of_set 6 gs p 0 ABValue hAB
      [false, true, false, false, false, false] rfl rfl rfl
    have hp1 := essential_of_set 6 gs p 1 ABValue hAB
      [true, false, false, false, false, false] rfl rfl rfl
    by_contra hn
    have hlt : p < 6 := by omega
    rw [cone_input_eq 6 gs p hlt] at hp0 hp1
    simp only [Set.mem_singleton_iff] at hp0 hp1
    omega
  obtain ⟨hwn, had, habf, hab⟩ := high2_product_removal_pattern gs hg w hprod
  have hpc : p ∈ Cone 6 gs q := hpB.resolve_left (by omega)
  have hwc : w ∈ Cone 6 gs q := hwB.resolve_left (by omega)
  exact high2_K_four_removable_impossible gs hg hb q p w hq hK hAB
    hpc hwc hwn hfour had habf hab


lemma high2_H_no_direct_e (gs : List Gate) (hg : MonoList gs) (o : ℕ)
    (ho : o < 6 + gs.length)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (g : Gate) (hget : gs[o - 6]? = some g) : 4 ∉ g.inputs := by
  intro huser
  have hl := H_cone_lower gs hg o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  rcases direct_input_comparable 6 gs hg o 4 ho hon (by omega) g hget huser with h | h
  · have ht := h [true, true, false, true, false, true] rfl
      (by rw [hH _ rfl] <;> rfl)
    rw [run_input _ _ _ (by simp)] at ht
    contradiction
  · have ht := h [false, false, false, false, true, false] rfl
      (by rw [run_input _ _ _ (by simp)] <;> rfl)
    rw [hH _ rfl] at ht
    contradiction

lemma high2_H_two_outside_normal (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length)
    (hq : q < 6 + gs.length) (hc : Clean 6 4 gs q)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hsize : gs.length ≤ (coneGates 6 gs q).card + 2) :
    ∃ u v : ℕ, (u < 6 ∨ u ∈ Cone 6 gs q) ∧ (v < 6 ∨ v ∈ Cone 6 gs q) ∧
      Clean 6 4 gs u ∧ Clean 6 4 gs v ∧
      ((∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false && (run gs x).getD u false) ||
          (run gs x).getD v false) = H x) ∨
       (∀ x : List Bool, x.length = 6 →
        ((x.getD 4 false || (run gs x).getD u false) &&
          (run gs x).getD v false) = H x)) := by
  classical
  let A := coneGates 6 gs q
  let B := Finset.Ico 6 (6 + gs.length) \ A
  have hm := binaryList_mono gs hg
  have hpart : B.card + A.card = gs.length := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (coneGates_subset_range 6 gs q hq)
  have heo : 4 ∈ Cone 6 gs o :=
    ((mem_coneInputs 6 gs o 4 ho).mp
      (H_inputs_subset gs o ho hH (by simp))).1
  have hl := H_cone_lower gs hm o ho hH
  have hon := output_gate_of_cone_positive 6 gs o ho (by omega)
  have hoq : o ∉ Cone 6 gs q := by
    intro hoc
    have heq := cone_trans 6 gs q o hoc heo
    exact (clean_iff_cone 6 4 gs q).mp hc 4 heq (by omega) rfl
  have hoB : o ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hon, ho⟩, ?_⟩
    intro hoa
    exact hoq ((mem_coneGates 6 gs q o hq).mp hoa).1
  obtain ⟨t, hto, htn, g, hget, heuser, het⟩ :=
    cone_predecessor 6 gs o 4 heo (by omega)
  have ht := cone_bounded 6 gs o ho t hto
  have htq : t ∉ Cone 6 gs q := by
    intro htc
    have heq := cone_closed 6 gs q t htc htn g hget 4 heuser het
    exact (clean_iff_cone 6 4 gs q).mp hc 4 heq (by omega) rfl
  have htB : t ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨htn, ht⟩, ?_⟩
    intro hta
    exact htq ((mem_coneGates 6 gs q t hq).mp hta).1
  have htne : t ≠ o := by
    intro heq
    subst t
    exact high2_H_no_direct_e gs hm o ho hH g hget heuser
  have htlt : t < o := by
    have hle := cone_le_root 6 gs o t hto
    omega
  have hpair : ({t, o} : Finset ℕ) ⊆ B := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact htB
    · exact hoB
  have hBeq : ({t, o} : Finset ℕ) = B := by
    apply Finset.eq_of_subset_of_card_le hpair
    have hpc : ({t, o} : Finset ℕ).card = 2 := by simp [htne]
    rw [hpc]
    change gs.length ≤ A.card + 2 at hsize
    omega
  have hsplit (j : ℕ) (hj : j < 6 + gs.length) :
      j < 6 ∨ j ∈ Cone 6 gs q ∨ j = t ∨ j = o := by
    by_cases hjn : j < 6
    · exact Or.inl hjn
    · by_cases hjq : j ∈ Cone 6 gs q
      · exact Or.inr (Or.inl hjq)
      · have hjB : j ∈ B := by
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hj⟩, ?_⟩
          intro hja
          exact hjq ((mem_coneGates 6 gs q j hq).mp hja).1
        rw [← hBeq] at hjB
        exact Or.inr (Or.inr (by simpa using hjB))
  obtain ⟨z, hzo, hzn, go, hoget, htuser, htz⟩ :=
    cone_predecessor 6 gs o t hto htne
  have hzq : z ∉ Cone 6 gs q := by
    intro hzc
    exact htq (cone_closed 6 gs q z hzc hzn go hoget t htuser htz)
  have hzB : z ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hzn, cone_bounded 6 gs o ho z hzo⟩, ?_⟩
    intro hza
    exact hzq ((mem_coneGates 6 gs q z hq).mp hza).1
  have hzeq : z = o := by
    rw [← hBeq] at hzB
    have hcases : z = t ∨ z = o := by simpa using hzB
    rcases hcases with hzt | hzo
    · omega
    · exact hzo
  subst z
  obtain ⟨a, u, htbin, heu⟩ := binary_member_operand gs hg hb t 4 htn ht g hget heuser
  obtain ⟨b, v, hobin, htv⟩ := binary_member_operand gs hg hb o t hon ho go hoget htuser
  have hut : u < t := htbin.2.2.1
  have hvo : v < o := hobin.2.2.1
  have huB : u < 6 ∨ u ∈ Cone 6 gs q := by
    rcases hsplit u (by omega) with hu | hu | hu | hu
    · exact Or.inl hu
    · exact Or.inr hu
    · omega
    · omega
  have hve : v ≠ 4 := by
    intro heq
    obtain ⟨g', hget', hop', hins'⟩ := hobin.2.2.2
    have hmem : v ∈ g'.inputs := by rcases hins' with h | h <;> simp [h]
    have heuser' : 4 ∈ g'.inputs := by simpa only [heq] using hmem
    exact high2_H_no_direct_e gs hm o ho hH g' hget' heuser'
  have hvB : v < 6 ∨ v ∈ Cone 6 gs q := by
    rcases hsplit v (by omega) with hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr hv
    · omega
    · omega
  have hcleanBoundary (j : ℕ) (hj : j < 6 ∨ j ∈ Cone 6 gs q)
      (hje : j ≠ 4) : Clean 6 4 gs j := by
    rcases hj with hj | hj
    · rw [clean_iff_cone, cone_input_eq 6 gs j hj]
      intro w hw hwn
      have heq : w = j := hw
      simpa only [heq] using hje
    · exact cone_member_clean 6 4 gs q j hc hj
  have hu : Clean 6 4 gs u := hcleanBoundary u huB (Ne.symm heu)
  have hv : Clean 6 4 gs v := hcleanBoundary v hvB hve
  have hchain : ∀ x : List Bool, x.length = 6 →
      binaryValue b (binaryValue a (x.getD 4 false) ((run gs x).getD u false))
        ((run gs x).getD v false) = H x := by
    intro x hx
    have hte : (run gs x).getD t false =
        binaryValue a (x.getD 4 false) ((run gs x).getD u false) := by
      have h := binaryAt_run gs t (binaryOp a) 4 u htbin ht
        (by cases a <;> simp [binaryOp]) x hx
      rw [run_input gs x 4 (by omega)] at h
      cases a <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    have hoe : (run gs x).getD o false =
        binaryValue b ((run gs x).getD t false) ((run gs x).getD v false) := by
      have h := binaryAt_run gs o (binaryOp b) t v hobin ho
        (by cases b <;> simp [binaryOp]) x hx
      cases b <;> simpa [binaryOp, binaryValue, GateOp.eval] using h
    rw [hte] at hoe
    exact hoe.symm.trans (hH x hx)
  refine ⟨u, v, huB, hvB, hu, hv, ?_⟩
  cases a with
  | false =>
      cases b with
      | false =>
          have h := hchain [false, false, false, false, true, false] rfl
          simp [binaryValue, H] at h
      | true =>
          exact Or.inr (fun x hx => by simpa [binaryValue] using hchain x hx)
  | true =>
      cases b with
      | false =>
          exact Or.inl (fun x hx => by simpa [binaryValue] using hchain x hx)
      | true =>
          have h := hchain [true, true, false, true, false, true] rfl
          simp [binaryValue, H] at h

lemma high2_HK_nested_impossible (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length)
    (hqo : q < o) (hqc : q ∈ Cone 6 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (hK : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = K x)
    (hsize : gs.length ≤ 6) : False := by
  have hm := binaryList_mono gs hg
  have hq : q < 6 + gs.length := hqo.trans ho
  obtain ⟨hfour, heclean⟩ := high2_HK_nested_remaining gs hm o q ho hqo hqc hH hK hsize
  obtain ⟨u, v, huB, hvB, hu, hv, hnormal⟩ :=
    high2_H_two_outside_normal gs hg hb o q ho hq heclean hH (by omega)
  exact high2_K_four_two_gate_normal_impossible gs hm hb q u v hq hK hfour
    huB hvB hu hv hnormal


lemma high2_clean_nested_impossible (gs : List Gate) (hg : BinaryList gs)
    (hb : BackList 6 gs) (o q : ℕ) (ho : o < 6 + gs.length)
    (hq : q < 6 + gs.length) (hc : Clean 6 2 gs o)
    (hH : ∀ x : List Bool, x.length = 6 → (run gs x).getD o false = H x)
    (L : List Bool → Bool) (hL : L = K ∨ L = J)
    (houtput : ∀ x : List Bool, x.length = 6 → (run gs x).getD q false = L x)
    (hqc : q ∈ Cone 6 gs o) (hqo : q < o) (hsize : gs.length ≤ 6) : False := by
  rcases hL with rfl | rfl
  · exact high2_HK_nested_impossible gs hg hb o q ho hqo hqc hH houtput hsize
  · exact high2_HJ_nested_impossible gs (binaryList_mono gs hg) hb o q ho
      hqo hqc hH houtput hsize

lemma joint_HKJ_lower : JointHKJLower :=
  HKJ_lower_of_clean_nested high2_clean_nested_impossible

lemma semantic_circuit_lower (C : Circuit) (hC : Monotone2 C) (o : ℕ)
    (ho : o < 6 + C.size) (hc : Clean 6 2 C.gates o)
    (hF : ∀ x : List Bool, x.length = 6 → C.eval x = F x)
    (hH : ∀ x : List Bool, x.length = 6 → (C.wires x).getD o false = H x) :
    9 ≤ C.size := by
  have hm := (monoList_iff C).mpr hC
  have hq : C.output < 6 + C.size := by
    by_contra hnot
    have ht := hF [true, false, true, true, false, false] rfl
    change (run C.gates [true, false, true, true, false, false]).getD C.output false = true at ht
    rw [run_invalid _ _ _ (by change 6 + C.gates.length ≤ C.output; exact Nat.le_of_not_gt hnot)] at ht
    contradiction
  let gs := normalizeFrom 6 C.gates
  have hlen : gs.length = C.gates.length := normalizeFrom_length 6 C.gates
  have hg : MonoList gs := normalizeFrom_mono 6 C.gates hm
  have hb : BackList 6 gs := (backList_iff_lookup 6 gs).mpr (normalizeFrom_back 6 C.gates hm)
  have hclean : Clean 6 2 gs o := by
    obtain ⟨S, hos, hav, hcl⟩ := hc
    exact ⟨S, hos, hav, normalizeFrom_closed 6 C.gates hm S hcl⟩
  have he (x : List Bool) (hx : x.length = 6) : run gs x = C.wires x := by
    change run (normalizeFrom 6 C.gates) x = run C.gates x
    rw [← hx]
    exact normalizeFrom_run C.gates hm x
  by_contra hnot
  apply FH_mono_impossible joint_HKJ_lower gs hg hb o C.output
    (by simpa [Circuit.size, hlen] using ho) (by simpa [Circuit.size, hlen] using hq)
    hclean
    (fun x hx => by rw [he x hx]; exact hH x hx)
    (fun x hx => by rw [he x hx]; exact hF x hx)
    (by change gs.length ≤ 8; rw [hlen]; change C.size ≤ 8; omega)

lemma list_ofFn_getD (n : ℕ) (x : List Bool) (hx : x.length = n) :
    List.ofFn (fun i : Fin n => x.getD i.val false) = x := by
  apply List.ext_getElem (by simp [hx])
  intro i hi hj
  simp only [List.getElem_ofFn]
  exact List.getD_eq_getElem x false hj

lemma semantic_circuit_lower_fin (C : Circuit) (hC : Monotone2 C) (o : ℕ)
    (ho : o < 6 + C.size) (hc : Clean 6 2 C.gates o)
    (hF : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = F (List.ofFn x))
    (hH : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = H (List.ofFn x)) :
    9 ≤ C.size := by
  apply semantic_circuit_lower C hC o ho hc
  · intro x hx
    simpa only [list_ofFn_getD 6 x hx] using hF (fun i => x.getD i.val false)
  · intro x hx
    simpa only [list_ofFn_getD 6 x hx] using hH (fun i => x.getD i.val false)

lemma high2_index_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc) +
      (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc] <;> rfl

lemma high2_index_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
      intro x
      rw [high2_index_succ, pow_succ]
      have := ih (fun i : Fin n => x i.castSucc)
      split <;> omega

lemma high2_index_bit : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
      intro x i
      have hlt := high2_index_lt (fun i : Fin n => x i.castSucc)
      rw [high2_index_succ]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.val_last]
        cases hb : x (Fin.last n) with
        | false => simp [hb, Nat.testBit_lt_two_pow hlt]
        | true =>
            simp only [hb, ↓reduceIte]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_eq,
              Nat.testBit_lt_two_pow hlt] <;> rfl
      · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
        rw [hj]
        cases hb : x (Fin.last n) with
        | false => simpa [hb] using ih (fun i : Fin n => x i.castSucc) j
        | true =>
            simp only [hb, ↓reduceIte]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
            exact ih _ j

lemma high2_index_injective {n : ℕ} :
    Function.Injective (tableIndex : (Fin n → Bool) → ℕ) := by
  intro x y h
  funext j
  rw [← high2_index_bit x j, ← high2_index_bit y j, h]


lemma high2_bitset : ∀ (n : ℕ) (s : Finset ℕ),
    (∀ i ∈ s, i < n) →
    (∑ i ∈ s, 2 ^ i) < 2 ^ n ∧
      ∀ j < n, Nat.testBit (∑ i ∈ s, 2 ^ i) j = decide (j ∈ s) := by
  intro n
  induction n with
  | zero =>
      intro s hs
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro i hi
        exact Nat.not_lt_zero i (hs i hi))
      subst s
      simp
  | succ n ih =>
      intro s hs
      let t := s.erase n
      have ht : ∀ i ∈ t, i < n := by
        intro i hi
        have hm := (Finset.mem_erase.mp hi)
        have hb := hs i hm.2
        omega
      obtain ⟨hlt, hbits⟩ := ih t ht
      have hn : n ∉ t := by simp [t]
      by_cases hns : n ∈ s
      · have he : s = insert n t := (Finset.insert_erase hns).symm
        rw [he, Finset.sum_insert hn]
        constructor
        · rw [pow_succ]
          omega
        · intro j hj
          by_cases hjn : j = n
          · subst j
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
            simp
          · have hjn' : j < n := by omega
            rw [Nat.testBit_two_pow_add_gt hjn', hbits j hjn']
            simp [hjn]
      · have he : s = t := by simp [t, hns]
        rw [he]
        constructor
        · rw [pow_succ]
          omega
        · intro j hj
          by_cases hjn : j = n
          · subst j
            rw [Nat.testBit_lt_two_pow hlt]
            simp [hn]
          · exact hbits j (by omega)

noncomputable def high2_table {n : ℕ} (p : (Fin n → Bool) → Prop) : ℕ := by
  classical
  exact ∑ x, if p x then 2 ^ tableIndex x else 0

lemma high2_table_bit {n : ℕ} (p : (Fin n → Bool) → Prop) [DecidablePred p]
    (x : Fin n → Bool) :
    Nat.testBit (high2_table p) (tableIndex x) = decide (p x) := by
  classical
  let s : Finset (Fin n → Bool) := Finset.univ.filter p
  let t : Finset ℕ := s.image tableIndex
  have hsum : (∑ i ∈ t, 2 ^ i) = high2_table p := by
    dsimp [t]
    rw [Finset.sum_image]
    · simp only [s, Finset.sum_filter, high2_table]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : p y <;> simp [hy]
    · intro a ha b hb hab
      exact high2_index_injective hab
  have ht : ∀ i ∈ t, i < 2 ^ n := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    exact high2_index_lt y
  have hbit := (high2_bitset (2 ^ n) t ht).2 (tableIndex x) (high2_index_lt x)
  rw [hsum] at hbit
  have hmem : tableIndex x ∈ t ↔ p x := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyx : y = x := high2_index_injective he
      subst y
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      exact Finset.mem_image.mpr ⟨x, by simp [s, hx], rfl⟩
  simpa only [hmem] using hbit

lemma high2_table_congr {n : ℕ} (p q : (Fin n → Bool) → Prop)
    (h : ∀ x, p x ↔ q x) : high2_table p = high2_table q := by
  classical
  unfold high2_table
  apply Finset.sum_congr rfl
  intro x hx
  simp only [h x]

lemma high2_table_or {n : ℕ} (p q : (Fin n → Bool) → Prop)
    (hd : ∀ x, ¬ (p x ∧ q x)) :
    high2_table (fun x => p x ∨ q x) = high2_table p + high2_table q := by
  classical
  unfold high2_table
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : p x <;> by_cases hq : q x
  · exact (hd x ⟨hp, hq⟩).elim
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]


def high2_allows (q : Option Bool) (b : Bool) : Prop := q = none ∨ q = some b

def high2_cube {n : ℕ} (c : Fin n → Option Bool) (x : Fin n → Bool) : Prop :=
  ∀ j, high2_allows (c j) (x j)

def high2_factor (j : ℕ) (q : Option Bool) : ℕ :=
  match q with
  | none => 1 + 2 ^ (2 ^ j)
  | some false => 1
  | some true => 2 ^ (2 ^ j)

lemma high2_sum_bool (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  simp [hu]


lemma high2_cube_product {n : ℕ} (c : Fin n → Option Bool) :
    high2_table (high2_cube c) = ∏ j, high2_factor j.val (c j) := by
  classical
  let w : Fin n → Bool → ℕ := fun j b =>
    if high2_allows (c j) b then 2 ^ (if b = true then 2 ^ j.val else 0) else 0
  have hlocal : ∀ j, (∑ b, w j b) = high2_factor j.val (c j) := by
    intro j
    rw [high2_sum_bool]
    cases hc : c j with
    | none => simp [w, high2_allows, high2_factor, hc]
    | some b => cases b <;> simp [w, high2_allows, high2_factor, hc]
  have hpoint : ∀ x, (∏ j, w j (x j)) =
      if high2_cube c x then 2 ^ tableIndex x else 0 := by
    intro x
    by_cases hx : high2_cube c x
    · rw [if_pos hx]
      calc
        (∏ j, w j (x j)) = ∏ j : Fin n,
            2 ^ (if x j = true then 2 ^ j.val else 0) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [w, if_pos (hx j)]
        _ = 2 ^ tableIndex x := by
          simpa only [tableIndex] using
            (Finset.prod_pow_eq_pow_sum Finset.univ
              (fun j : Fin n => if x j = true then 2 ^ j.val else 0) (2 : ℕ))
    · rw [if_neg hx]
      obtain ⟨j, hj⟩ : ∃ j, ¬ high2_allows (c j) (x j) := by
        simpa only [high2_cube, not_forall] using hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w, hj])
  calc
    high2_table (high2_cube c) = ∑ x : Fin n → Bool, ∏ j, w j (x j) := by
      unfold high2_table
      apply Finset.sum_congr rfl
      intro x hx
      exact (hpoint x).symm
    _ = ∏ j, ∑ b, w j b := (Fintype.prod_sum w).symm
    _ = _ := by simp_rw [hlocal]
def high2_c11 : Fin 6 → Option Bool :=
  ![some true, none, some true, some true, none, none]
def high2_c00 : Fin 6 → Option Bool :=
  ![some true, some true, some false, some false, some true, none]
def high2_c10e : Fin 6 → Option Bool :=
  ![some true, some true, some true, some false, some true, none]
def high2_c10f : Fin 6 → Option Bool :=
  ![some true, some true, some true, some false, some false, some true]
def high2_c01e : Fin 6 → Option Bool :=
  ![some true, some true, some false, some true, some true, none]
def high2_c01f : Fin 6 → Option Bool :=
  ![some true, some true, some false, some true, some false, some true]

lemma high2_c11_iff (x : Fin 6 → Bool) :
    high2_cube high2_c11 x ↔ x 0 = true ∧ x 2 = true ∧ x 3 = true := by
  simp [high2_cube, high2_allows, high2_c11, Fin.forall_fin_succ] <;> aesop
lemma high2_c00_iff (x : Fin 6 → Bool) :
    high2_cube high2_c00 x ↔ x 0 = true ∧ x 1 = true ∧
      x 2 = false ∧ x 3 = false ∧ x 4 = true := by
  simp [high2_cube, high2_allows, high2_c00, Fin.forall_fin_succ] <;> aesop
lemma high2_c10e_iff (x : Fin 6 → Bool) :
    high2_cube high2_c10e x ↔ x 0 = true ∧ x 1 = true ∧
      x 2 = true ∧ x 3 = false ∧ x 4 = true := by
  simp [high2_cube, high2_allows, high2_c10e, Fin.forall_fin_succ] <;> aesop
lemma high2_c10f_iff (x : Fin 6 → Bool) :
    high2_cube high2_c10f x ↔ x 0 = true ∧ x 1 = true ∧
      x 2 = true ∧ x 3 = false ∧ x 4 = false ∧ x 5 = true := by
  simp [high2_cube, high2_allows, high2_c10f, Fin.forall_fin_succ] <;> aesop
lemma high2_c01e_iff (x : Fin 6 → Bool) :
    high2_cube high2_c01e x ↔ x 0 = true ∧ x 1 = true ∧
      x 2 = false ∧ x 3 = true ∧ x 4 = true := by
  simp [high2_cube, high2_allows, high2_c01e, Fin.forall_fin_succ] <;> aesop
lemma high2_c01f_iff (x : Fin 6 → Bool) :
    high2_cube high2_c01f x ↔ x 0 = true ∧ x 1 = true ∧
      x 2 = false ∧ x 3 = true ∧ x 4 = false ∧ x 5 = true := by
  simp [high2_cube, high2_allows, high2_c01f, Fin.forall_fin_succ] <;> aesop

lemma high2_getD_ofFn {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j < n) :
    (List.ofFn x).getD j false = x ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj)]
  simp only [List.getElem_ofFn]

lemma high2_F_ofFn (x : Fin 6 → Bool) :
    F (List.ofFn x) = (x 0 && ((x 2 && x 3) ||
      (x 1 && x 4) || (x 1 && x 5 && (x 2 || x 3)))) := by
  unfold F
  rw [high2_getD_ofFn _ 0 (by omega), high2_getD_ofFn _ 1 (by omega),
    high2_getD_ofFn _ 2 (by omega), high2_getD_ofFn _ 3 (by omega),
    high2_getD_ofFn _ 4 (by omega), high2_getD_ofFn _ 5 (by omega)] <;> rfl

lemma high2_H_ofFn (x : Fin 6 → Bool) :
    H (List.ofFn x) = (x 0 && x 1 && (x 4 || (x 3 && x 5))) := by
  unfold H
  rw [high2_getD_ofFn _ 0 (by omega), high2_getD_ofFn _ 1 (by omega),
    high2_getD_ofFn _ 3 (by omega), high2_getD_ofFn _ 4 (by omega),
    high2_getD_ofFn _ 5 (by omega)] <;> rfl

lemma high2_F_partition (x : Fin 6 → Bool) :
    F (List.ofFn x) = true ↔
      high2_cube high2_c11 x ∨ high2_cube high2_c00 x ∨
      high2_cube high2_c10e x ∨ high2_cube high2_c10f x ∨
      high2_cube high2_c01e x ∨ high2_cube high2_c01f x := by
  rw [high2_F_ofFn, high2_c11_iff, high2_c00_iff, high2_c10e_iff,
    high2_c10f_iff, high2_c01e_iff, high2_c01f_iff]
  cases hc : x 2 with
  | false =>
      cases hd : x 3 with
      | false => simp [hc, hd, Bool.and_eq_true, and_assoc]
      | true =>
          cases he : x 4 <;>
            simp [hc, hd, he, Bool.and_eq_true, and_assoc] <;> tauto
  | true =>
      cases hd : x 3 with
      | false =>
          cases he : x 4 <;>
            simp [hc, hd, he, Bool.and_eq_true, and_assoc] <;> tauto
      | true => simp [hc, hd, Bool.and_eq_true, and_assoc]

lemma high2_F_table_cubes :
    high2_table (fun x : Fin 6 → Bool => F (List.ofFn x) = true) =
      high2_table (high2_cube high2_c11) +
      (high2_table (high2_cube high2_c00) +
      (high2_table (high2_cube high2_c10e) +
      (high2_table (high2_cube high2_c10f) +
      (high2_table (high2_cube high2_c01e) + high2_table (high2_cube high2_c01f))))) := by
  rw [high2_table_congr _ _ high2_F_partition]
  rw [high2_table_or (high2_cube high2_c11) _ (by
    intro x
    simp only [high2_c11_iff, high2_c00_iff, high2_c10e_iff,
      high2_c10f_iff, high2_c01e_iff, high2_c01f_iff]
    rintro ⟨h, h'⟩
    simp [h.2.1, h.2.2] at h')]
  rw [high2_table_or (high2_cube high2_c00) _ (by
    intro x
    simp only [high2_c00_iff, high2_c10e_iff, high2_c10f_iff,
      high2_c01e_iff, high2_c01f_iff]
    rintro ⟨h, h'⟩
    simp [h.2.2.1, h.2.2.2.1] at h')]
  rw [high2_table_or (high2_cube high2_c10e) _ (by
    intro x
    simp only [high2_c10e_iff, high2_c10f_iff, high2_c01e_iff, high2_c01f_iff]
    rintro ⟨h, h'⟩
    simp [h.2.2.1, h.2.2.2.2] at h')]
  rw [high2_table_or (high2_cube high2_c10f) _ (by
    intro x
    simp only [high2_c10f_iff, high2_c01e_iff, high2_c01f_iff]
    rintro ⟨h, h'⟩
    simp [h.2.2.1] at h')]
  rw [high2_table_or (high2_cube high2_c01e) (high2_cube high2_c01f) (by
    intro x
    simp only [high2_c01e_iff, high2_c01f_iff]
    rintro ⟨h, h'⟩
    simp [h.2.2.2.2] at h')]

lemma high2_c11_weight : high2_table (high2_cube high2_c11) =
    2 ^ 13 * (1 + 2 ^ 2) * (1 + 2 ^ 16) * (1 + 2 ^ 32) := by
  rw [high2_cube_product] <;>
    norm_num [high2_c11, high2_factor, Fin.prod_univ_succ]
lemma high2_c00_weight : high2_table (high2_cube high2_c00) =
    2 ^ 19 * (1 + 2 ^ 32) := by
  rw [high2_cube_product] <;>
    norm_num [high2_c00, high2_factor, Fin.prod_univ_succ]
lemma high2_c10e_weight : high2_table (high2_cube high2_c10e) =
    2 ^ 23 * (1 + 2 ^ 32) := by
  rw [high2_cube_product] <;>
    norm_num [high2_c10e, high2_factor, Fin.prod_univ_succ]
lemma high2_c10f_weight : high2_table (high2_cube high2_c10f) = 2 ^ 39 := by
  rw [high2_cube_product] <;>
    norm_num [high2_c10f, high2_factor, Fin.prod_univ_succ]
lemma high2_c01e_weight : high2_table (high2_cube high2_c01e) =
    2 ^ 27 * (1 + 2 ^ 32) := by
  rw [high2_cube_product] <;>
    norm_num [high2_c01e, high2_factor, Fin.prod_univ_succ]
lemma high2_c01f_weight : high2_table (high2_cube high2_c01f) = 2 ^ 43 := by
  rw [high2_cube_product] <;>
    norm_num [high2_c01f, high2_factor, Fin.prod_univ_succ]


lemma high2_exact_integer :
    (2 ^ 13 * (1 + 2 ^ 2) * (1 + 2 ^ 16) * (1 + 2 ^ 32) +
      (2 ^ 19 * (1 + 2 ^ 32) + (2 ^ 23 * (1 + 2 ^ 32) +
      (2 ^ 39 + (2 ^ 27 * (1 + 2 ^ 32) + 2 ^ 43)))) : ℕ) =
      12144141665741348864 := by
  have hbase : (2 ^ 13 * (1 + 2 ^ 2) * (1 + 2 ^ 16) : ℕ) = 2684395520 := by
    norm_num
  have hL : (2684395520 + 2 ^ 19 + 2 ^ 23 + 2 ^ 27 : ℕ) = 2827526144 := by
    norm_num
  have hu : (2827526144 + 2 ^ 7 + 2 ^ 11 : ℕ) = 2827528320 := by norm_num
  have hshift : (2827528320 * 2 ^ 32 : ℕ) = 12144141662913822720 := by norm_num
  have hfinal : (12144141662913822720 + 2827526144 : ℕ) =
      12144141665741348864 := by norm_num
  have h39 : (2 ^ 39 : ℕ) = 2 ^ 7 * 2 ^ 32 := by
    simpa only [Nat.reduceAdd] using (pow_add (2 : ℕ) 7 32)
  have h43 : (2 ^ 43 : ℕ) = 2 ^ 11 * 2 ^ 32 := by
    simpa only [Nat.reduceAdd] using (pow_add (2 : ℕ) 11 32)
  calc
    _ = 2684395520 * (1 + 2 ^ 32) +
        (2 ^ 19 * (1 + 2 ^ 32) + (2 ^ 23 * (1 + 2 ^ 32) +
        (2 ^ 39 + (2 ^ 27 * (1 + 2 ^ 32) + 2 ^ 43)))) := by rw [hbase]
    _ = (2684395520 + 2 ^ 19 + 2 ^ 23 + 2 ^ 27) * (1 + 2 ^ 32) +
        2 ^ 7 * 2 ^ 32 + 2 ^ 11 * 2 ^ 32 := by
      rw [h39, h43] <;> ring
    _ = (2827526144 + 2 ^ 7 + 2 ^ 11) * 2 ^ 32 + 2827526144 := by
      rw [hL] <;> ring
    _ = 12144141665741348864 := by rw [hu, hshift, hfinal]

lemma high2_F_integer :
    high2_table (fun x : Fin 6 → Bool => F (List.ofFn x) = true) =
      12144141665741348864 := by
  rw [high2_F_table_cubes, high2_c11_weight, high2_c00_weight,
    high2_c10e_weight, high2_c10f_weight, high2_c01e_weight, high2_c01f_weight] <;>
    exact high2_exact_integer

lemma high2_F_table (x : Fin 6 → Bool) :
    F (List.ofFn x) = Nat.testBit 12144141665741348864
      (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0) := by
  have h := high2_table_bit (fun y : Fin 6 → Bool => F (List.ofFn y) = true) x
  rw [high2_F_integer] at h
  simpa only [tableIndex, Bool.decide_eq_true] using h.symm

def zeroC (x : Fin 6 → Bool) : Fin 6 → Bool :=
  fun j => if j.val = 2 then false else x j

lemma tableIndex_zeroC (x : Fin 6 → Bool) :
    tableIndex (zeroC x) =
      Finset.univ.sum (fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0) := by
  unfold tableIndex
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hj2 : j.val = 2
  · simp [zeroC, hj2]
  · simp [zeroC, hj2]

lemma F_zeroC (x : Fin 6 → Bool) : F (List.ofFn (zeroC x)) = H (List.ofFn x) := by
  apply bool_eq_of_true_iff
  simp [F, H, getD_ofFn_at, zeroC, Bool.and_eq_true, Bool.or_eq_true] <;> tauto

lemma frozen_circuit_impossible
    (hTable : ∀ x : Fin 6 → Bool,
      Nat.testBit 12144141665741348864 (tableIndex x) = F (List.ofFn x))
    (C : Circuit) (o : ℕ) (hC : Monotone2 C) (hsize : C.size ≤ 8)
    (hF : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      Nat.testBit 12144141665741348864
        (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0))
    (ho : o < 6 + C.size)
    (hc : ∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧
      (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S))
    (hH : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false =
      Nat.testBit 12144141665741348864
        (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0)) :
    False := by
  have hclean : Clean 6 2 C.gates o := (clean_iff 6 2 C.gates o).mpr hc
  have hF' (x : Fin 6 → Bool) : C.eval (List.ofFn x) = F (List.ofFn x) :=
    (hF x).trans (hTable x)
  have hH' (x : Fin 6 → Bool) : (C.wires (List.ofFn x)).getD o false = H (List.ofFn x) := by
    rw [hH x, ← tableIndex_zeroC x, hTable (zeroC x), F_zeroC x]
  have hlarge := semantic_circuit_lower_fin C hC o ho hclean hF' hH'
  omega

end PEqualNP.Outside.L_meta_98167

theorem PEqualNP.Outside.L_meta_98167 : (¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0)))) := by
  rintro ⟨C, o, hC, hsize, hF, ho, hc, hH⟩
  exact PEqualNP.Outside.L_meta_98167.frozen_circuit_impossible
    (fun x => (PEqualNP.Outside.L_meta_98167.high2_F_table x).symm)
    C o hC hsize hF ho hc hH
