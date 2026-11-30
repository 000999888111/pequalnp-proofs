import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_93874__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 7 → Bool) : Bool :=
  (9924902336350640154587487615634636799 : ℕ).testBit (tableIndex x)

def wit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩], 14⟩

theorem wit_fint : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn 8 :=
  ⟨wit, wit_fint, by decide, by decide +kernel⟩

private def hn (x : Fin 7 → Bool) : Bool := !(fn x)

set_option maxHeartbeats 0 in
private theorem fn_zero_true : fn (fun _ => false) = true := by decide

set_option maxHeartbeats 0 in
private theorem fn_one_false : fn (fun _ => true) = false := by decide

set_option maxHeartbeats 0 in
private theorem fn_anti_strict :
    ∀ i : Fin 7, ∃ x : Fin 7 → Bool,
      fn (Function.update x i false) = true ∧ fn (Function.update x i true) = false := by
  decide

private theorem fn_essential (i : Fin 7) :
    ∃ x y : Fin 7 → Bool, (∀ j : Fin 7, j ≠ i → x j = y j) ∧ fn x ≠ fn y := by
  obtain ⟨x, h0, h1⟩ := fn_anti_strict i
  refine ⟨Function.update x i false, Function.update x i true, ?_, ?_⟩
  · intro j hj; simp [Function.update_of_ne hj]
  · rw [h0, h1]; decide

set_option maxHeartbeats 0 in
private theorem hn_no_split :
    ∀ A : Finset (Fin 7), A.Nonempty → A ≠ Finset.univ →
      (∃ x : Fin 7 → Bool,
        hn x ≠ (hn (fun i => if i ∈ A then x i else false) ||
                hn (fun i => if i ∈ A then false else x i))) ∧
      (∃ x : Fin 7 → Bool,
        hn x ≠ (hn (fun i => if i ∈ A then x i else true) &&
                hn (fun i => if i ∈ A then true else x i))) := by
  decide +kernel

private inductive Form where
  | var (i : Fin 7)
  | not (a : Form)
  | and (a b : Form)
  | or (a b : Form)

private def Form.eval (x : Fin 7 → Bool) : Form → Bool
  | .var i => x i
  | .not a => !(a.eval x)
  | .and a b => a.eval x && b.eval x
  | .or a b => a.eval x || b.eval x

private def Form.vars : Form → Finset (Fin 7)
  | .var i => {i}
  | .not a => a.vars
  | .and a b => a.vars ∪ b.vars
  | .or a b => a.vars ∪ b.vars

private def Form.binCount : Form → ℕ
  | .var _ => 0
  | .not a => a.binCount
  | .and a b => a.binCount + b.binCount + 1
  | .or a b => a.binCount + b.binCount + 1

private def Form.notCount : Form → ℕ
  | .var _ => 0
  | .not a => a.notCount + 1
  | .and a b => a.notCount + b.notCount
  | .or a b => a.notCount + b.notCount

private theorem Form.vars_card_le (F : Form) : F.vars.card ≤ F.binCount + 1 := by
  induction F with
  | var i => simp [Form.vars, Form.binCount]
  | not a ih => simpa [Form.vars, Form.binCount] using ih
  | and a b iha ihb =>
    calc (a.vars ∪ b.vars).card ≤ a.vars.card + b.vars.card := Finset.card_union_le _ _
      _ ≤ (a.binCount + 1) + (b.binCount + 1) := Nat.add_le_add iha ihb
      _ = (a.binCount + b.binCount + 1) + 1 := by omega
  | or a b iha ihb =>
    calc (a.vars ∪ b.vars).card ≤ a.vars.card + b.vars.card := Finset.card_union_le _ _
      _ ≤ (a.binCount + 1) + (b.binCount + 1) := Nat.add_le_add iha ihb
      _ = (a.binCount + b.binCount + 1) + 1 := by omega

private theorem Form.vars_nonempty (F : Form) : F.vars.Nonempty := by
  induction F with
  | var i => exact ⟨i, by simp [Form.vars]⟩
  | not a ih => exact ih
  | and a b iha _ => exact iha.mono Finset.subset_union_left
  | or a b iha _ => exact iha.mono Finset.subset_union_left

private theorem Form.eval_depends (F : Form) {x y : Fin 7 → Bool}
    (h : ∀ i ∈ F.vars, x i = y i) : F.eval x = F.eval y := by
  induction F with
  | var i => exact h i (by simp [Form.vars])
  | not a ih => simp [Form.eval, ih h]
  | and a b iha ihb =>
    simp [Form.eval, iha (fun i hi => h i (Finset.mem_union_left _ hi)),
      ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | or a b iha ihb =>
    simp [Form.eval, iha (fun i hi => h i (Finset.mem_union_left _ hi)),
      ihb (fun i hi => h i (Finset.mem_union_right _ hi))]

private theorem Form.eval_mono (F : Form) (hnot : F.notCount = 0) {x y : Fin 7 → Bool}
    (hxy : ∀ i, x i ≤ y i) : F.eval x ≤ F.eval y := by
  induction F with
  | var i => exact hxy i
  | not a _ => simp [Form.notCount] at hnot
  | and a b iha ihb =>
    simp only [Form.notCount, Nat.add_eq_zero_iff] at hnot
    have ha := iha hnot.1
    have hb := ihb hnot.2
    cases h1 : a.eval x <;> cases h2 : b.eval x <;> cases h3 : a.eval y <;> cases h4 : b.eval y <;>
      simp_all [Form.eval]
  | or a b iha ihb =>
    simp only [Form.notCount, Nat.add_eq_zero_iff] at hnot
    have ha := iha hnot.1
    have hb := ihb hnot.2
    cases h1 : a.eval x <;> cases h2 : b.eval x <;> cases h3 : a.eval y <;> cases h4 : b.eval y <;>
      simp_all [Form.eval]

private theorem Form.disjoint_of_tight {a b : Form}
    (ht : (a.vars ∪ b.vars).card = a.binCount + b.binCount + 2) :
    Disjoint a.vars b.vars := by
  have ha := a.vars_card_le
  have hb := b.vars_card_le
  have hu := Finset.card_union_add_card_inter a.vars b.vars
  have hinter : (a.vars ∩ b.vars).card = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 hinter)

private theorem Form.no_bin_one_not {a b : Form}
    (hdisj : Disjoint a.vars b.vars) (hnot : a.notCount + b.notCount = 1)
    (heval : (∀ x, (a.eval x && b.eval x) = fn x) ∨ (∀ x, (a.eval x || b.eval x) = fn x)) :
    False := by
  have mono_var : ∀ (p q : Form), p.notCount = 0 → Disjoint p.vars q.vars →
      ((∀ x, (p.eval x && q.eval x) = fn x) ∨ (∀ x, (p.eval x || q.eval x) = fn x)) → False := by
    intro p q hp0 hdpq hev
    obtain ⟨i, hi⟩ := p.vars_nonempty
    have hiq : i ∉ q.vars := Finset.disjoint_left.1 hdpq hi
    obtain ⟨x, hf, ht⟩ := fn_anti_strict i
    let x0 := Function.update x i false
    let x1 := Function.update x i true
    have hle : ∀ j, x0 j ≤ x1 j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [x0, x1]
      · simp [x0, x1, Function.update_of_ne hj]
    have hpm : p.eval x0 ≤ p.eval x1 := p.eval_mono hp0 hle
    have hqe : q.eval x0 = q.eval x1 := q.eval_depends (by
      intro j hj
      have hji : j ≠ i := fun h => hiq (h ▸ hj)
      simp [x0, x1, Function.update_of_ne hji])
    rcases hev with hand | hor
    · have h0 := hand x0; have h1 := hand x1
      rw [hf] at h0; rw [ht] at h1; rw [hqe] at h0
      cases hpx0 : p.eval x0 <;> cases hpx1 : p.eval x1 <;> cases hqx1 : q.eval x1 <;>
        (simp_all; try exact absurd hpm (by decide))
    · have h0 := hor x0; have h1 := hor x1
      rw [hf] at h0; rw [ht] at h1; rw [hqe] at h0
      cases hpx0 : p.eval x0 <;> cases hpx1 : p.eval x1 <;> cases hqx1 : q.eval x1 <;>
        (simp_all; try exact absurd hpm (by decide))
  rcases Nat.eq_zero_or_pos a.notCount with ha0 | hapos
  · exact mono_var a b ha0 hdisj heval
  · have hb0 : b.notCount = 0 := by omega
    refine mono_var b a hb0 hdisj.symm ?_
    rcases heval with hand | hor
    · left; intro x; rw [Bool.and_comm]; exact hand x
    · right; intro x; rw [Bool.or_comm]; exact hor x

private theorem Form.not_computes_fn (F : Form) (hnot : F.notCount = 1)
    (htight : F.vars.card = F.binCount + 1) (heval : ∀ x, F.eval x = fn x) : False := by
  have hall : F.vars = Finset.univ := by
    apply Finset.eq_univ_iff_forall.2
    intro i
    by_contra hi
    obtain ⟨x, y, hxy, hne⟩ := fn_essential i
    have heq := F.eval_depends (fun j hj => hxy j (fun h => hi (h ▸ hj)))
    rw [heval x, heval y] at heq
    exact hne heq
  cases F with
  | var i => simp [Form.notCount] at hnot
  | and a b =>
    simp only [Form.vars, Form.binCount, Form.notCount] at hnot htight
    exact Form.no_bin_one_not (Form.disjoint_of_tight (by omega)) hnot (Or.inl heval)
  | or a b =>
    simp only [Form.vars, Form.binCount, Form.notCount] at hnot htight
    exact Form.no_bin_one_not (Form.disjoint_of_tight (by omega)) hnot (Or.inr heval)
  | not G =>
    simp only [Form.vars, Form.binCount, Form.notCount] at hnot htight hall
    have hGn : G.notCount = 0 := by omega
    have hGe : ∀ x, G.eval x = hn x := by
      intro x
      have h := heval x
      simp only [Form.eval] at h
      simp [hn, ← h]
    cases G with
    | var i =>
      have hc : ({i} : Finset (Fin 7)).card = 7 := by
        simpa [Form.vars] using congrArg Finset.card hall
      simp at hc
    | not _ => simp [Form.notCount] at hGn
    | and a b =>
      simp only [Form.vars, Form.binCount, Form.notCount, Nat.add_eq_zero_iff] at hGn htight hall
      have hdisj := Form.disjoint_of_tight (by omega)
      have hAne : a.vars.Nonempty := a.vars_nonempty
      have hBne : b.vars.Nonempty := b.vars_nonempty
      have hAneq : a.vars ≠ Finset.univ := by
        intro h
        obtain ⟨j, hj⟩ := hBne
        exact Finset.disjoint_left.1 hdisj (h ▸ Finset.mem_univ j) hj
      have h1 : a.eval (fun _ => true) = true ∧ b.eval (fun _ => true) = true := by
        have h := hGe (fun _ => true)
        have hhn : hn (fun _ => true) = true := by simp [hn, fn_one_false]
        rw [hhn] at h; simpa [Form.eval, Bool.and_eq_true] using h
      obtain ⟨x, hx⟩ := (hn_no_split a.vars hAne hAneq).2
      apply hx
      rw [← hGe x, ← hGe (fun i => if i ∈ a.vars then x i else true),
          ← hGe (fun i => if i ∈ a.vars then true else x i)]
      simp only [Form.eval]
      have ha1 : a.eval (fun i => if i ∈ a.vars then x i else true) = a.eval x :=
        a.eval_depends (fun i hi => by simp [hi])
      have hb1 : b.eval (fun i => if i ∈ a.vars then x i else true) = true :=
        (b.eval_depends (fun i hi => by simp [Finset.disjoint_right.1 hdisj hi])).trans h1.2
      have ha2 : a.eval (fun i => if i ∈ a.vars then true else x i) = true :=
        (a.eval_depends (fun i hi => by simp [hi])).trans h1.1
      have hb2 : b.eval (fun i => if i ∈ a.vars then true else x i) = b.eval x :=
        b.eval_depends (fun i hi => by simp [Finset.disjoint_right.1 hdisj hi])
      rw [ha1, hb1, ha2, hb2]; simp
    | or a b =>
      simp only [Form.vars, Form.binCount, Form.notCount, Nat.add_eq_zero_iff] at hGn htight hall
      have hdisj := Form.disjoint_of_tight (by omega)
      have hAne : a.vars.Nonempty := a.vars_nonempty
      have hBne : b.vars.Nonempty := b.vars_nonempty
      have hAneq : a.vars ≠ Finset.univ := by
        intro h
        obtain ⟨j, hj⟩ := hBne
        exact Finset.disjoint_left.1 hdisj (h ▸ Finset.mem_univ j) hj
      have h0 : a.eval (fun _ => false) = false ∧ b.eval (fun _ => false) = false := by
        have h := hGe (fun _ => false)
        have hhn : hn (fun _ => false) = false := by simp [hn, fn_zero_true]
        rw [hhn] at h; simpa [Form.eval, Bool.or_eq_false_iff] using h
      obtain ⟨x, hx⟩ := (hn_no_split a.vars hAne hAneq).1
      apply hx
      rw [← hGe x, ← hGe (fun i => if i ∈ a.vars then x i else false),
          ← hGe (fun i => if i ∈ a.vars then false else x i)]
      simp only [Form.eval]
      have ha1 : a.eval (fun i => if i ∈ a.vars then x i else false) = a.eval x :=
        a.eval_depends (fun i hi => by simp [hi])
      have hb1 : b.eval (fun i => if i ∈ a.vars then x i else false) = false :=
        (b.eval_depends (fun i hi => by simp [Finset.disjoint_right.1 hdisj hi])).trans h0.2
      have ha2 : a.eval (fun i => if i ∈ a.vars then false else x i) = false :=
        (a.eval_depends (fun i hi => by simp [hi])).trans h0.1
      have hb2 : b.eval (fun i => if i ∈ a.vars then false else x i) = b.eval x :=
        b.eval_depends (fun i hi => by simp [Finset.disjoint_right.1 hdisj hi])
      rw [ha1, hb1, ha2, hb2]; simp

private def wiresOf (gs : List Gate) (x : Fin 7 → Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)

private theorem getD_ofFn (x : Fin 7 → Bool) {u : ℕ} (hu : u < 7) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_ofFn]

private theorem wiresOf_length (gs : List Gate) (x : Fin 7 → Bool) :
    (wiresOf gs x).length = 7 + gs.length := by
  unfold wiresOf
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, List.length_append, List.length_singleton, ih]
    omega

private theorem wiresOf_snoc (gs : List Gate) (g : Gate) (x : Fin 7 → Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
  simp [wiresOf, List.foldl_append]

private theorem getD_wiresOf_snoc_lt (gs : List Gate) (g : Gate) (x : Fin 7 → Bool) {u : ℕ}
    (hu : u < 7 + gs.length) :
    (wiresOf (gs ++ [g]) x).getD u false = (wiresOf gs x).getD u false := by
  rw [wiresOf_snoc]
  exact List.getD_append _ _ _ _ (by rw [wiresOf_length]; exact hu)

private theorem getD_wiresOf_snoc_eq (gs : List Gate) (g : Gate) (x : Fin 7 → Bool) :
    (wiresOf (gs ++ [g]) x).getD (7 + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false) := by
  rw [wiresOf_snoc]
  have hlen : (wiresOf gs x).length = 7 + gs.length := wiresOf_length gs x
  rw [← hlen]
  simp

private def effInputs (g : Gate) (m : ℕ) : List ℕ :=
  match g.op with
  | .not => (g.inputs.take 1).filter (· < 7 + m)
  | _ => g.inputs.filter (· < 7 + m)

private theorem effInputs_lt {g : Gate} {m u : ℕ} (hu : u ∈ effInputs g m) : u < 7 + m := by
  unfold effInputs at hu
  cases h : g.op <;> simp_all

private def ValidGate (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

private theorem effInputs_card_not {g : Gate} {m : ℕ} (hop : g.op = .not) :
    (effInputs g m).toFinset.card ≤ 1 := by
  unfold effInputs; rw [hop]
  calc ((g.inputs.take 1).filter (· < 7 + m)).toFinset.card
      ≤ ((g.inputs.take 1).filter (· < 7 + m)).length := List.toFinset_card_le _
    _ ≤ (g.inputs.take 1).length := List.length_filter_le _ _
    _ ≤ 1 := List.length_take_le 1 _

private theorem effInputs_card_bin {g : Gate} {m : ℕ} (hg : ValidGate g) :
    (effInputs g m).toFinset.card ≤ 2 := by
  unfold effInputs
  rcases hg.1 with hop | hop | hop <;> rw [hop]
  · exact (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans hg.2)
  · exact (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans hg.2)
  · exact ((List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans (List.length_take_le 1 _))).trans (by omega)

private theorem gate_eval_eq_of_eff (g : Gate) (w1 w2 : List Bool) (m : ℕ)
    (h1 : w1.length = 7 + m) (h2 : w2.length = 7 + m)
    (heq : ∀ u ∈ effInputs g m, w1.getD u false = w2.getD u false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) =
      g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  cases hop : g.op with
  | not =>
    cases h : g.inputs with
    | nil => simp [GateOp.eval]
    | cons a tl =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      by_cases ha : a < 7 + m
      · congr 1; apply heq; simp [effInputs, hop, h, ha]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  | _ =>
    congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < 7 + m
    · apply heq; simp [effInputs, hop, hi, hlt]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private theorem gate_eval_mono_of_eff (g : Gate) (hg : ValidGate g) (hnot : g.op ≠ .not)
    (w1 w2 : List Bool) (m : ℕ) (h1 : w1.length = 7 + m) (h2 : w2.length = 7 + m)
    (hle : ∀ u ∈ effInputs g m, w1.getD u false ≤ w2.getD u false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) ≤
      g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  have hpoint : ∀ i ∈ g.inputs, w1.getD i false ≤ w2.getD i false := by
    intro i hi
    by_cases hlt : i < 7 + m
    · apply hle
      rcases hg.1 with hop | hop | hop
      · simp [effInputs, hop, hi, hlt]
      · simp [effInputs, hop, hi, hlt]
      · exact absurd hop hnot
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  rcases hg.1 with hop | hop | hop
  · rw [hop]
    simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, List.mem_map, id_eq]
    intro hall b hb
    rcases hb with ⟨i, hi, rfl⟩
    have hwi : w1.getD i false = true := hall _ ⟨i, hi, rfl⟩
    have hle_i := hpoint i hi
    rw [hwi] at hle_i
    cases hw2 : w2.getD i false with
    | true => rfl
    | false => rw [hw2] at hle_i; exact absurd hle_i (by decide)
  · rw [hop]
    simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, List.mem_map, id_eq]
    intro hany
    rcases hany with ⟨_, ⟨i, hi, rfl⟩, hwi⟩
    refine ⟨w2.getD i false, ⟨i, hi, rfl⟩, ?_⟩
    have hle_i := hpoint i hi
    rw [hwi] at hle_i
    cases hw2 : w2.getD i false with
    | true => rfl
    | false => rw [hw2] at hle_i; exact absurd hle_i (by decide)
  · exact absurd hop hnot

private def isNotOp : GateOp → Bool
  | .not => true
  | _ => false

private def peelR : List Gate → Finset ℕ → Finset ℕ
  | [], S => S.filter (· < 7)
  | g :: rest, S =>
    let w := 7 + rest.length
    if w ∈ S then peelR rest ((S.erase w) ∪ (effInputs g rest.length).toFinset)
    else peelR rest S

private def binR : List Gate → Finset ℕ → ℕ
  | [], _ => 0
  | g :: rest, S =>
    let w := 7 + rest.length
    if w ∈ S then
      (if isNotOp g.op then 0 else 1) + binR rest ((S.erase w) ∪ (effInputs g rest.length).toFinset)
    else binR rest S

private def notR : List Gate → Finset ℕ → ℕ
  | [], _ => 0
  | g :: rest, S =>
    let w := 7 + rest.length
    if w ∈ S then
      (if isNotOp g.op then 1 else 0) + notR rest ((S.erase w) ∪ (effInputs g rest.length).toFinset)
    else notR rest S

private theorem binR_add_notR_le (r : List Gate) (S : Finset ℕ) :
    binR r S + notR r S ≤ r.length := by
  induction r generalizing S with
  | nil => simp [binR, notR]
  | cons g rest ih =>
    simp only [binR, notR, List.length_cons]
    split_ifs with hw hop
    · have := ih ((S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset); omega
    · have := ih ((S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset); omega
    · have := ih S; omega

private theorem peelR_card_le (r : List Gate) (hr : ∀ g ∈ r, ValidGate g) (S : Finset ℕ) :
    (peelR r S).card ≤ S.card + binR r S := by
  induction r generalizing S with
  | nil =>
    simp only [peelR, binR, Nat.add_zero]
    exact Finset.card_filter_le _ _
  | cons g rest ih =>
    have hg : ValidGate g := hr g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, ValidGate g' := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    simp only [peelR, binR]
    split_ifs with hw hop
    · set S' := (S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset
      have h1 := ih hrest S'
      have h2 : S'.card ≤ (S.erase (7 + rest.length)).card + (effInputs g rest.length).toFinset.card :=
        Finset.card_union_le _ _
      have h3 : (S.erase (7 + rest.length)).card = S.card - 1 := Finset.card_erase_of_mem hw
      have hnot_eq : g.op = .not := by cases h' : g.op <;> simp_all [isNotOp]
      have h4 : (effInputs g rest.length).toFinset.card ≤ 1 := effInputs_card_not hnot_eq
      have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨_, hw⟩
      omega
    · set S' := (S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset
      have h1 := ih hrest S'
      have h2 : S'.card ≤ (S.erase (7 + rest.length)).card + (effInputs g rest.length).toFinset.card :=
        Finset.card_union_le _ _
      have h3 : (S.erase (7 + rest.length)).card = S.card - 1 := Finset.card_erase_of_mem hw
      have h4 : (effInputs g rest.length).toFinset.card ≤ 2 := effInputs_card_bin hg
      have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨_, hw⟩
      omega
    · exact ih hrest S

private theorem peelR_dep (r : List Gate) (S : Finset ℕ) (hS : ∀ u ∈ S, u < 7 + r.length)
    {x y : Fin 7 → Bool} (hxy : ∀ i : Fin 7, i.val ∈ peelR r S → x i = y i) :
    ∀ u ∈ S, (wiresOf r.reverse x).getD u false = (wiresOf r.reverse y).getD u false := by
  induction r generalizing S with
  | nil =>
    intro u hu
    have hlt : u < 7 := hS u hu
    have hmem : u ∈ peelR [] S := by simp [peelR, hu, hlt]
    simp only [List.reverse_nil, wiresOf, List.foldl_nil]
    rw [getD_ofFn x hlt, getD_ofFn y hlt]
    exact hxy ⟨u, hlt⟩ hmem
  | cons g rest ih =>
    have hrev : (g :: rest).reverse = rest.reverse ++ [g] := List.reverse_cons
    have hlen : rest.reverse.length = rest.length := List.length_reverse
    rw [hrev]
    by_cases hw : 7 + rest.length ∈ S
    · let S' := (S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset
      have hS' : ∀ u ∈ S', u < 7 + rest.length := by
        intro u hu
        rcases Finset.mem_union.1 hu with h1 | h2
        · have hne : u ≠ 7 + rest.length := (Finset.mem_erase.1 h1).1
          have hlt := hS u (Finset.mem_erase.1 h1).2
          simp only [List.length_cons] at hlt; omega
        · exact effInputs_lt (List.mem_toFinset.1 h2)
      have hxy' : ∀ i : Fin 7, i.val ∈ peelR rest S' → x i = y i := by
        intro i hi; apply hxy; simp [peelR, hw, S', hi]
      have hprev := ih S' hS' hxy'
      intro u hu
      by_cases huw : u = 7 + rest.length
      · subst huw
        rw [← hlen, getD_wiresOf_snoc_eq, getD_wiresOf_snoc_eq]
        apply gate_eval_eq_of_eff g _ _ rest.length (by rw [wiresOf_length, hlen]) (by rw [wiresOf_length, hlen])
        intro v hv
        exact hprev v (Finset.mem_union_right _ (List.mem_toFinset.2 hv))
      · have hlt : u < 7 + rest.reverse.length := by
          have := hS u hu; simp only [List.length_cons] at this; omega
        rw [getD_wiresOf_snoc_lt _ _ _ hlt, getD_wiresOf_snoc_lt _ _ _ hlt]
        exact hprev u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
    · have hS' : ∀ u ∈ S, u < 7 + rest.length := by
        intro u hu
        have hlt := hS u hu; simp only [List.length_cons] at hlt
        have hne : u ≠ 7 + rest.length := fun h => hw (h ▸ hu)
        omega
      have hxy' : ∀ i : Fin 7, i.val ∈ peelR rest S → x i = y i := by
        intro i hi; apply hxy; simp [peelR, hw, hi]
      have hprev := ih S hS' hxy'
      intro u hu
      have hlt : u < 7 + rest.reverse.length := by rw [hlen]; exact hS' u hu
      rw [getD_wiresOf_snoc_lt _ _ _ hlt, getD_wiresOf_snoc_lt _ _ _ hlt]
      exact hprev u hu

private theorem notR_zero_mono (r : List Gate) (hr : ∀ g ∈ r, ValidGate g) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < 7 + r.length) (hnot : notR r S = 0)
    {x y : Fin 7 → Bool} (hxy : ∀ i : Fin 7, x i ≤ y i) :
    ∀ u ∈ S, (wiresOf r.reverse x).getD u false ≤ (wiresOf r.reverse y).getD u false := by
  induction r generalizing S with
  | nil =>
    intro u hu
    have hlt : u < 7 := hS u hu
    simp only [List.reverse_nil, wiresOf, List.foldl_nil]
    rw [getD_ofFn x hlt, getD_ofFn y hlt]
    exact hxy ⟨u, hlt⟩
  | cons g rest ih =>
    have hg : ValidGate g := hr g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, ValidGate g' := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hrev : (g :: rest).reverse = rest.reverse ++ [g] := List.reverse_cons
    have hlen : rest.reverse.length = rest.length := List.length_reverse
    rw [hrev]
    by_cases hw : 7 + rest.length ∈ S
    · simp only [notR, hw, ↓reduceIte] at hnot
      have hnot_b : isNotOp g.op = false := by
        cases h' : isNotOp g.op with
        | false => rfl
        | true => rw [h'] at hnot; simp at hnot
      have hgnot : g.op ≠ .not := by
        intro hop; rw [hop] at hnot_b; simp [isNotOp] at hnot_b
      have hnot' : notR rest ((S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset) = 0 := by
        simp [hnot_b] at hnot; exact hnot
      let S' := (S.erase (7 + rest.length)) ∪ (effInputs g rest.length).toFinset
      have hS' : ∀ u ∈ S', u < 7 + rest.length := by
        intro u hu
        rcases Finset.mem_union.1 hu with h1 | h2
        · have hne : u ≠ 7 + rest.length := (Finset.mem_erase.1 h1).1
          have hlt := hS u (Finset.mem_erase.1 h1).2
          simp only [List.length_cons] at hlt; omega
        · exact effInputs_lt (List.mem_toFinset.1 h2)
      have hprev := ih hrest S' hS' hnot'
      intro u hu
      by_cases huw : u = 7 + rest.length
      · subst huw
        rw [← hlen, getD_wiresOf_snoc_eq, getD_wiresOf_snoc_eq]
        apply gate_eval_mono_of_eff g hg hgnot _ _ rest.length
          (by rw [wiresOf_length, hlen]) (by rw [wiresOf_length, hlen])
        intro v hv
        exact hprev v (Finset.mem_union_right _ (List.mem_toFinset.2 hv))
      · have hlt : u < 7 + rest.reverse.length := by
          have := hS u hu; simp only [List.length_cons] at this; omega
        rw [getD_wiresOf_snoc_lt _ _ _ hlt, getD_wiresOf_snoc_lt _ _ _ hlt]
        exact hprev u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
    · simp only [notR, hw, ↓reduceIte] at hnot
      have hS' : ∀ u ∈ S, u < 7 + rest.length := by
        intro u hu
        have hlt := hS u hu; simp only [List.length_cons] at hlt
        have hne : u ≠ 7 + rest.length := fun h => hw (h ▸ hu)
        omega
      have hprev := ih hrest S hS' hnot
      intro u hu
      have hlt : u < 7 + rest.reverse.length := by rw [hlen]; exact hS' u hu
      rw [getD_wiresOf_snoc_lt _ _ _ hlt, getD_wiresOf_snoc_lt _ _ _ hlt]
      exact hprev u hu

private theorem tight_extract (r : List Gate) (hr : ∀ g ∈ r, ValidGate g) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < 7 + r.length)
    (htight : (peelR r S).card = S.card + binR r S) :
    ∃ φ : ℕ → Form,
      (∀ u ∈ S, ∀ x : Fin 7 → Bool, (φ u).eval x = (wiresOf r.reverse x).getD u false) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (φ u).vars (φ v).vars) ∧
      (∑ u ∈ S, (φ u).notCount = notR r S) ∧
      (∀ u ∈ S, (φ u).vars.card = (φ u).binCount + 1) := by
  induction r generalizing S with
  | nil =>
    refine ⟨fun u => if hu : u < 7 then .var ⟨u, hu⟩ else .var 0, ?_, ?_, ?_, ?_⟩
    · intro u hu x
      have hlt : u < 7 := hS u hu
      simp only [hlt, ↓reduceDIte, Form.eval, List.reverse_nil, wiresOf, List.foldl_nil]
      exact (getD_ofFn x hlt).symm
    · intro u hu v hv huv
      have h1 : u < 7 := hS u hu
      have h2 : v < 7 := hS v hv
      simp only [h1, h2, ↓reduceDIte, Form.vars, Finset.disjoint_singleton]
      intro h; exact huv (congrArg Fin.val h)
    · simp only [notR]
      apply Finset.sum_eq_zero
      intro u hu
      have hlt : u < 7 := hS u hu
      simp [hlt, Form.notCount]
    · intro u hu
      have hlt : u < 7 := hS u hu
      simp [hlt, Form.vars, Form.binCount]
  | cons g rest ih =>
    have hg : ValidGate g := hr g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, ValidGate g' := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hrev : (g :: rest).reverse = rest.reverse ++ [g] := List.reverse_cons
    have hlen : rest.reverse.length = rest.length := List.length_reverse
    rw [hrev]
    by_cases hw : 7 + rest.length ∈ S
    · set w := 7 + rest.length with hw_def
      set S0 := S.erase w with hS0_def
      set E := (effInputs g rest.length).toFinset with hE_def
      set S' := S0 ∪ E with hS'_def
      have hS' : ∀ u ∈ S', u < 7 + rest.length := by
        intro u hu
        rcases Finset.mem_union.1 hu with h1 | h2
        · have hne : u ≠ w := (Finset.mem_erase.1 h1).1
          have hlt := hS u (Finset.mem_erase.1 h1).2
          simp only [List.length_cons] at hlt; omega
        · exact effInputs_lt (List.mem_toFinset.1 h2)
      have hS0card : S0.card = S.card - 1 := Finset.card_erase_of_mem hw
      have hSpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨w, hw⟩
      have hle_rest : (peelR rest S').card ≤ S'.card + binR rest S' := peelR_card_le rest hrest S'
      have hunion : S'.card + (S0 ∩ E).card = S0.card + E.card := Finset.card_union_add_card_inter S0 E
      by_cases hop : g.op = .not
      · have hnot_b : isNotOp g.op = true := by rw [hop]; rfl
        have hpeel_eq : peelR (g :: rest) S = peelR rest S' := by
          simp only [peelR, ← hw_def, hw, ↓reduceIte, ← hS0_def, ← hE_def, ← hS'_def]
        have hbin_eq : binR (g :: rest) S = binR rest S' := by
          simp only [binR, ← hw_def, hw, hnot_b, ↓reduceIte, Nat.zero_add, ← hS0_def, ← hE_def, ← hS'_def]
        have hnot_eq : notR (g :: rest) S = 1 + notR rest S' := by
          simp only [notR, ← hw_def, hw, hnot_b, ↓reduceIte, ← hS0_def, ← hE_def, ← hS'_def]
        rw [hpeel_eq, hbin_eq] at htight
        rw [hnot_eq]
        have hE : E.card ≤ 1 := effInputs_card_not hop
        have ht' : (peelR rest S').card = S'.card + binR rest S' := by omega
        have hE1 : E.card = 1 := by omega
        have hdisjE : Disjoint S0 E :=
          Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (by omega))
        obtain ⟨a, haE⟩ := Finset.card_eq_one.1 hE1
        have ha_mem : a ∈ effInputs g rest.length := List.mem_toFinset.1 (by change a ∈ E; rw [haE]; simp)
        have ha_lt : a < w := effInputs_lt ha_mem
        have ha_notS0 : a ∉ S0 := Finset.disjoint_right.1 hdisjE (by rw [haE]; simp)
        have hgi : ∃ tl, g.inputs = a :: tl := by
          unfold effInputs at ha_mem; rw [hop] at ha_mem
          cases h : g.inputs with
          | nil => simp [h] at ha_mem
          | cons hd tl =>
            rw [h] at ha_mem; simp at ha_mem
            exact ⟨tl, by rw [← ha_mem.1]⟩
        obtain ⟨tl, hgi⟩ := hgi
        obtain ⟨φ', hev', hdisj', hnot', hcard'⟩ := ih hrest S' hS' ht'
        have hS'_eq : S' = insert a S0 := by
          ext u; simp [S', haE]
        have hS_eq : S = insert w S0 := (Finset.insert_erase hw).symm
        let φ : ℕ → Form := fun u => if u = w then .not (φ' a) else φ' u
        refine ⟨φ, ?_, ?_, ?_, ?_⟩
        · intro u hu x
          by_cases huw : u = w
          · subst huw
            simp only [φ, ↓reduceIte, Form.eval]
            rw [show w = 7 + rest.reverse.length by omega, getD_wiresOf_snoc_eq]
            simp only [hop, hgi, GateOp.eval, List.map_cons, List.headD_cons]
            congr 1
            exact hev' a (by rw [hS'_eq]; simp) x
          · simp only [φ, huw, ↓reduceIte]
            have huS0 : u ∈ S0 := Finset.mem_erase.2 ⟨huw, hu⟩
            have hlt : u < 7 + rest.reverse.length := by rw [hlen]; exact hS' u (Finset.mem_union_left _ huS0)
            rw [getD_wiresOf_snoc_lt _ _ _ hlt]
            exact hev' u (Finset.mem_union_left _ huS0) x
        · intro u hu v hv huv
          by_cases huw : u = w
          · subst huw
            have hvS0 : v ∈ S0 := Finset.mem_erase.2 ⟨huv.symm, hv⟩
            have hva : a ≠ v := fun h => ha_notS0 (h ▸ hvS0)
            simp only [φ, ↓reduceIte, huv.symm, Form.vars]
            exact hdisj' a (by rw [hS'_eq]; simp) v (Finset.mem_union_left _ hvS0) hva
          · by_cases hvw : v = w
            · subst hvw
              have huS0 : u ∈ S0 := Finset.mem_erase.2 ⟨huw, hu⟩
              have hua : u ≠ a := fun h => ha_notS0 (h ▸ huS0)
              simp only [φ, huw, ↓reduceIte, Form.vars]
              exact hdisj' u (Finset.mem_union_left _ huS0) a (by rw [hS'_eq]; simp) hua
            · simp only [φ, huw, hvw, ↓reduceIte]
              exact hdisj' u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
                v (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hvw, hv⟩)) huv
        · conv_lhs => rw [hS_eq]
          rw [Finset.sum_insert (Finset.notMem_erase w S)]
          have hsum0 : ∑ u ∈ S0, (φ u).notCount = ∑ u ∈ S0, (φ' u).notCount := by
            apply Finset.sum_congr rfl
            intro u hu
            simp [φ, (Finset.mem_erase.1 hu).1]
          rw [hsum0]
          simp only [φ, ↓reduceIte, Form.notCount]
          have hnot'' : (φ' a).notCount + ∑ u ∈ S0, (φ' u).notCount = notR rest S' := by
            rw [← hnot', hS'_eq, Finset.sum_insert ha_notS0]
          omega
        · intro u hu
          by_cases huw : u = w
          · subst huw; simp only [φ, ↓reduceIte, Form.vars, Form.binCount]
            exact hcard' a (by rw [hS'_eq]; simp)
          · simp only [φ, huw, ↓reduceIte]
            exact hcard' u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
      · have hnot_b : isNotOp g.op = false := by
          rcases hg.1 with h' | h' | h'
          · rw [h']; rfl
          · rw [h']; rfl
          · exact absurd h' hop
        have hpeel_eq : peelR (g :: rest) S = peelR rest S' := by
          simp only [peelR, ← hw_def, hw, ↓reduceIte, ← hS0_def, ← hE_def, ← hS'_def]
        have hbin_eq : binR (g :: rest) S = 1 + binR rest S' := by
          simp only [binR, ← hw_def, hw, hnot_b, Bool.false_eq_true, ↓reduceIte, ← hS0_def, ← hE_def, ← hS'_def]
        have hnot_eq : notR (g :: rest) S = notR rest S' := by
          simp only [notR, ← hw_def, hw, hnot_b, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ← hS0_def, ← hE_def, ← hS'_def]
        rw [hpeel_eq, hbin_eq] at htight
        rw [hnot_eq]
        have hE : E.card ≤ 2 := effInputs_card_bin hg
        have ht' : (peelR rest S').card = S'.card + binR rest S' := by omega
        have hE2 : E.card = 2 := by omega
        have hdisjE : Disjoint S0 E :=
          Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (by omega))
        have hgin_len : g.inputs.length = 2 := by
          have h1 : E.card ≤ (effInputs g rest.length).length := List.toFinset_card_le _
          have h2 : (effInputs g rest.length).length ≤ g.inputs.length := by
            unfold effInputs
            rcases hg.1 with h' | h' | h'
            · rw [h']; exact List.length_filter_le _ _
            · rw [h']; exact List.length_filter_le _ _
            · exact absurd h' hop
          have h3 := hg.2; omega
        rcases List.length_eq_two.1 hgin_len with ⟨a, b, hgi⟩
        have hab_all : a < w ∧ b < w ∧ a ≠ b := by
          have hE_eq : E = (g.inputs.filter (· < w)).toFinset := by
            dsimp only [E]; unfold effInputs
            rcases hg.1 with h' | h' | h'
            · rw [h']
            · rw [h']
            · exact absurd h' hop
          rw [hgi] at hE_eq
          by_cases ha : a < w <;> by_cases hb : b < w
          · simp only [List.filter_cons, ha, hb, decide_true, ↓reduceIte, List.filter_nil,
              List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hE_eq
            have hne : a ≠ b := by
              intro h; subst h; rw [hE_eq] at hE2; simp at hE2
            exact ⟨ha, hb, hne⟩
          · simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.filter_nil, List.toFinset_cons, List.toFinset_nil] at hE_eq
            rw [hE_eq] at hE2; simp at hE2
          · simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.filter_nil, List.toFinset_cons, List.toFinset_nil] at hE_eq
            rw [hE_eq] at hE2; simp at hE2
          · simp only [List.filter_cons, ha, hb, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.filter_nil, List.toFinset_nil] at hE_eq
            rw [hE_eq] at hE2; simp at hE2
        obtain ⟨ha_lt, hb_lt, hab⟩ := hab_all
        have hE_eq : E = {a, b} := by
          dsimp only [E]; unfold effInputs
          rcases hg.1 with h' | h' | h'
          · rw [h', hgi]
            have ha' : a < 7 + rest.length := ha_lt
            have hb' : b < 7 + rest.length := hb_lt
            simp [ha', hb']
          · rw [h', hgi]
            have ha' : a < 7 + rest.length := ha_lt
            have hb' : b < 7 + rest.length := hb_lt
            simp [ha', hb']
          · exact absurd h' hop
        have ha_notS0 : a ∉ S0 := Finset.disjoint_right.1 hdisjE (by rw [hE_eq]; simp)
        have hb_notS0 : b ∉ S0 := Finset.disjoint_right.1 hdisjE (by rw [hE_eq]; simp)
        obtain ⟨φ', hev', hdisj', hnot', hcard'⟩ := ih hrest S' hS' ht'
        have hS'_eq : S' = insert a (insert b S0) := by
          ext u; simp [S', hE_eq]
        have hS_eq : S = insert w S0 := (Finset.insert_erase hw).symm
        have haS' : a ∈ S' := by rw [hS'_eq]; simp
        have hbS' : b ∈ S' := by rw [hS'_eq]; simp
        have hdisj_ab : Disjoint (φ' a).vars (φ' b).vars := hdisj' a haS' b hbS' hab
        let mkBin : Form → Form → Form := match g.op with | .and => Form.and | _ => Form.or
        let φ : ℕ → Form := fun u => if u = w then mkBin (φ' a) (φ' b) else φ' u
        have hvars_mk : (mkBin (φ' a) (φ' b)).vars = (φ' a).vars ∪ (φ' b).vars := by
          dsimp only [mkBin]; cases g.op <;> rfl
        have hbin_mk : (mkBin (φ' a) (φ' b)).binCount = (φ' a).binCount + (φ' b).binCount + 1 := by
          dsimp only [mkBin]; cases g.op <;> rfl
        have hnot_mk : (mkBin (φ' a) (φ' b)).notCount = (φ' a).notCount + (φ' b).notCount := by
          dsimp only [mkBin]; cases g.op <;> rfl
        refine ⟨φ, ?_, ?_, ?_, ?_⟩
        · intro u hu x
          by_cases huw : u = w
          · subst huw
            simp only [φ, ↓reduceIte]
            rw [show w = 7 + rest.reverse.length by omega, getD_wiresOf_snoc_eq, hgi]
            rcases hg.1 with hand | hor | hnt
            · simp only [mkBin, hand, Form.eval, GateOp.eval, List.map_cons,
                List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
              rw [hev' a haS' x, hev' b hbS' x]
            · simp only [mkBin, hor, Form.eval, GateOp.eval, List.map_cons,
                List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [hev' a haS' x, hev' b hbS' x]
            · exact absurd hnt hop
          · simp only [φ, huw, ↓reduceIte]
            have huS0 : u ∈ S0 := Finset.mem_erase.2 ⟨huw, hu⟩
            have hlt : u < 7 + rest.reverse.length := by rw [hlen]; exact hS' u (Finset.mem_union_left _ huS0)
            rw [getD_wiresOf_snoc_lt _ _ _ hlt]
            exact hev' u (Finset.mem_union_left _ huS0) x
        · intro u hu v hv huv
          by_cases huw : u = w
          · subst huw
            have hvS0 : v ∈ S0 := Finset.mem_erase.2 ⟨huv.symm, hv⟩
            have hvS' : v ∈ S' := Finset.mem_union_left _ hvS0
            have hva : a ≠ v := fun h => ha_notS0 (h ▸ hvS0)
            have hvb : b ≠ v := fun h => hb_notS0 (h ▸ hvS0)
            simp only [φ, ↓reduceIte, huv.symm, hvars_mk]
            exact Finset.disjoint_union_left.2 ⟨hdisj' a haS' v hvS' hva, hdisj' b hbS' v hvS' hvb⟩
          · by_cases hvw : v = w
            · subst hvw
              have huS0 : u ∈ S0 := Finset.mem_erase.2 ⟨huw, hu⟩
              have huS' : u ∈ S' := Finset.mem_union_left _ huS0
              have hua : u ≠ a := fun h => ha_notS0 (h ▸ huS0)
              have hub : u ≠ b := fun h => hb_notS0 (h ▸ huS0)
              simp only [φ, huw, ↓reduceIte, hvars_mk]
              exact Finset.disjoint_union_right.2 ⟨hdisj' u huS' a haS' hua, hdisj' u huS' b hbS' hub⟩
            · simp only [φ, huw, hvw, ↓reduceIte]
              exact hdisj' u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
                v (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hvw, hv⟩)) huv
        · conv_lhs => rw [hS_eq]
          rw [Finset.sum_insert (Finset.notMem_erase w S)]
          have hsum0 : ∑ u ∈ S0, (φ u).notCount = ∑ u ∈ S0, (φ' u).notCount := by
            apply Finset.sum_congr rfl
            intro u hu
            simp [φ, (Finset.mem_erase.1 hu).1]
          rw [hsum0]
          simp only [φ, ↓reduceIte, hnot_mk]
          have ha_not_ins : a ∉ insert b S0 := by simp [hab, ha_notS0]
          have hnot'' : (φ' a).notCount + ((φ' b).notCount + ∑ u ∈ S0, (φ' u).notCount) = notR rest S' := by
            rw [← hnot', hS'_eq, Finset.sum_insert ha_not_ins, Finset.sum_insert hb_notS0]
          omega
        · intro u hu
          by_cases huw : u = w
          · subst huw
            simp only [φ, ↓reduceIte, hvars_mk, hbin_mk]
            rw [Finset.card_union_of_disjoint hdisj_ab, hcard' a haS', hcard' b hbS']
            omega
          · simp only [φ, huw, ↓reduceIte]
            exact hcard' u (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hu⟩))
    · simp only [peelR, binR, notR, hw, ↓reduceIte] at htight ⊢
      have hS' : ∀ u ∈ S, u < 7 + rest.length := by
        intro u hu
        have hlt := hS u hu; simp only [List.length_cons] at hlt
        have hne : u ≠ 7 + rest.length := fun h => hw (h ▸ hu)
        omega
      obtain ⟨φ, hev, hdisj, hnot, hcard⟩ := ih hrest S hS' htight
      refine ⟨φ, ?_, hdisj, hnot, hcard⟩
      intro u hu x
      have hlt : u < 7 + rest.reverse.length := by rw [hlen]; exact hS' u hu
      rw [getD_wiresOf_snoc_lt _ _ _ hlt]
      exact hev u hu x

theorem lower : ∀ t : ℕ, HasCircuitSize 7 fn t → 8 ≤ t := by
  intro t ⟨C, hF, hsz, heval⟩
  by_contra hlt
  have hle7 : C.gates.length ≤ 7 := by
    have : C.size ≤ 7 := by omega
    exact this
  let r := C.gates.reverse
  have hr_len : r.length = C.gates.length := List.length_reverse
  have hr_rev : r.reverse = C.gates := List.reverse_reverse C.gates
  have hvalid : ∀ g ∈ r, ValidGate g := by
    intro g hg
    have hg' : g ∈ C.gates := List.mem_reverse.1 hg
    have ⟨hop, hlen⟩ := hF g hg'
    refine ⟨?_, hlen⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  have hout_lt : C.output < 7 + r.length := by
    by_contra hge
    have h0 := heval (fun _ => false)
    rw [fn_zero_true] at h0
    have hge' : (C.wires (List.ofFn (fun _ : Fin 7 => false))).length ≤ C.output := by
      have : (C.wires (List.ofFn (fun _ : Fin 7 => false))).length = 7 + C.gates.length :=
        wiresOf_length C.gates _
      omega
    have hfalse : C.eval (List.ofFn (fun _ : Fin 7 => false)) = false :=
      List.getD_eq_default _ _ hge'
    rw [hfalse] at h0
    exact Bool.false_ne_true h0
  have hS : ∀ u ∈ ({C.output} : Finset ℕ), u < 7 + r.length := by
    intro u hu; rw [Finset.mem_singleton.1 hu]; exact hout_lt
  have hpeel_sub : Finset.range 7 ⊆ peelR r {C.output} := by
    intro i hi
    have hlt7 : i < 7 := Finset.mem_range.1 hi
    by_contra hni
    obtain ⟨x, y, hxy, hne⟩ := fn_essential ⟨i, hlt7⟩
    have hdep := peelR_dep r {C.output} hS (x := x) (y := y)
      (fun j hj => hxy j (fun h => hni (by rw [h] at hj; exact hj))) C.output (by simp)
    rw [hr_rev] at hdep
    have hx := heval x; have hy := heval y
    change (wiresOf C.gates x).getD C.output false = fn x at hx
    change (wiresOf C.gates y).getD C.output false = fn y at hy
    rw [hx, hy] at hdep
    exact hne hdep
  have hpeel_ge7 : 7 ≤ (peelR r {C.output}).card := by
    have := Finset.card_le_card hpeel_sub
    simpa using this
  have hpeel_le : (peelR r {C.output}).card ≤ 1 + binR r {C.output} := by
    simpa using peelR_card_le r hvalid {C.output}
  have hbn_le : binR r {C.output} + notR r {C.output} ≤ 7 :=
    (binR_add_notR_le r {C.output}).trans (by omega)
  have hb_ge6 : 6 ≤ binR r {C.output} := by omega
  rcases Nat.eq_zero_or_pos (notR r {C.output}) with hnot0 | hnot_pos
  · have hmono := notR_zero_mono r hvalid {C.output} hS hnot0
      (x := fun _ => false) (y := fun _ => true) (fun _ => by decide) C.output (by simp)
    rw [hr_rev] at hmono
    have h0 := heval (fun _ => false)
    have h1 := heval (fun _ => true)
    change (wiresOf C.gates (fun _ => false)).getD C.output false = fn (fun _ => false) at h0
    change (wiresOf C.gates (fun _ => true)).getD C.output false = fn (fun _ => true) at h1
    rw [h0, h1, fn_zero_true, fn_one_false] at hmono
    exact absurd hmono (by decide)
  · have hb6 : binR r {C.output} = 6 := by omega
    have hn1 : notR r {C.output} = 1 := by omega
    have hpeel7 : (peelR r {C.output}).card = ({C.output} : Finset ℕ).card + binR r {C.output} := by
      have : (peelR r {C.output}).card ≤ 7 := by omega
      simp [hb6]; omega
    obtain ⟨φ, hev, _, hnot_sum, hcard⟩ := tight_extract r hvalid {C.output} hS hpeel7
    let F := φ C.output
    have hF_eval : ∀ x, F.eval x = fn x := by
      intro x
      have h1 := hev C.output (by simp) x
      rw [hr_rev] at h1
      exact h1.trans (heval x)
    have hF_not : F.notCount = 1 := by
      simpa [F, hn1] using hnot_sum
    have hF_card : F.vars.card = F.binCount + 1 := hcard C.output (by simp)
    exact Form.not_computes_fn F hF_not hF_card hF_eval

end PEqualNP.Outside.V_meta_93874__k8

theorem PEqualNP.Outside.V_meta_93874__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924902336350640154587487615634636799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9924902336350640154587487615634636799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_93874__k8.upper, PEqualNP.Outside.V_meta_93874__k8.lower⟩
