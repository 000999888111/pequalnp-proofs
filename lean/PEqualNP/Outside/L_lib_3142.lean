import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3142_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section SupportBounds

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

private theorem wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    unfold wiresFrom at ih ⊢
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

private theorem wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD k false =
      w.getD k false
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hk

private def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

private theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

private theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

private def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

private def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

private def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

private theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

private theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

private theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

private theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate)
    (hg : g.inputs.length ≤ 2) (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

private theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) :
    ∀ (t : ℕ) (L : List (Finset (Fin n))),
      (∀ g ∈ gs, g.inputs.length ≤ 2) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g])
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self) h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

private theorem subset_support_lower (m : ℕ) (U : Finset (Fin m)) (f : (Fin m → Bool) → Bool)
    (hdep : ∀ i ∈ U, ∃ x : Fin m → Bool, f (Function.update x i (!x i)) ≠ f x)
    (C : Circuit) (hfan : FanInTwo C) (hev : ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x) :
    U.card ≤ C.size + 1 := by
  set S := (suppsFrom C.gates (inputSupps m)).getD C.output ∅ with hS
  have hsub : U ⊆ S := by
    intro i hi
    by_contra hiS
    obtain ⟨x, hx⟩ := hdep i hi
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have hne : k ≠ i := fun e => hiS (e ▸ hk)
        simp [Function.update_of_ne hne])
    change (C.wires (List.ofFn (Function.update x i (!x i)))).getD C.output false =
      (C.wires (List.ofFn x)).getD C.output false at hag
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps m) (fun g hg => (hfan g hg).2) cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  exact le_trans (Finset.card_le_card hsub) hc

end SupportBounds

section UpperCircuit

private theorem list_any_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem list_all_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem sum_sub_one_add (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map (fun x => x - 1)).sum + (l.length - 1) = l.sum - 1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hrec := ih (List.cons_ne_nil y ys) (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      have h1 : 1 ≤ x := hpos x List.mem_cons_self
      have h2 : 1 ≤ y + ys.sum := by
        have := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hrec ⊢
      omega

private def ClosedFrom (base : ℕ) (gs : List Gate) : Prop :=
  ∀ (i : Fin gs.length), ∀ w ∈ (gs.get i).inputs, w < base + i.val

private theorem closedFrom_append (base : ℕ) (gs₁ gs₂ : List Gate)
    (h₁ : ClosedFrom base gs₁) (h₂ : ClosedFrom (base + gs₁.length) gs₂) :
    ClosedFrom base (gs₁ ++ gs₂) := by
  intro i w hw
  rcases Nat.lt_or_ge i.val gs₁.length with hi | hi
  · have hget : (gs₁ ++ gs₂).get i = gs₁.get ⟨i.val, hi⟩ := by
      simp [List.get_eq_getElem, List.getElem_append_left hi]
    rw [hget] at hw
    exact h₁ ⟨i.val, hi⟩ w hw
  · have hi2 : i.val - gs₁.length < gs₂.length := by
      have := i.isLt
      simp only [List.length_append] at this
      omega
    have hget : (gs₁ ++ gs₂).get i = gs₂.get ⟨i.val - gs₁.length, hi2⟩ := by
      simp [List.get_eq_getElem, List.getElem_append_right hi]
    rw [hget] at hw
    have hw' := h₂ ⟨i.val - gs₁.length, hi2⟩ w hw
    dsimp only at hw'
    omega

private def foldChain (op : GateOp) : ℕ → List ℕ → ℕ → List Gate × ℕ
  | acc, [], _ => ([], acc)
  | acc, w :: ws, base =>
    let r := foldChain op base ws (base + 1)
    (⟨op, [acc, w]⟩ :: r.1, r.2)

private theorem foldChain_length (op : GateOp) (acc : ℕ) (ws : List ℕ) (base : ℕ) :
    (foldChain op acc ws base).1.length = ws.length := by
  induction ws generalizing acc base with
  | nil => rfl
  | cons w ws ih => simp [foldChain, ih]

private theorem foldChain_out_lt (op : GateOp) (acc : ℕ) (ws : List ℕ) (base : ℕ)
    (hacc : acc < base) :
    (foldChain op acc ws base).2 < base + ws.length ∨ (ws = [] ∧ (foldChain op acc ws base).2 = acc) := by
  induction ws generalizing acc base with
  | nil => right; exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    left
    rcases ih base (base + 1) (by omega) with h | ⟨_, heq⟩
    · simp only [foldChain, List.length_cons] at h ⊢; omega
    · simp only [foldChain, heq, List.length_cons]; omega

private theorem foldChain_out_lt_add (op : GateOp) (acc : ℕ) (ws : List ℕ) (base : ℕ)
    (hacc : acc < base) :
    (foldChain op acc ws base).2 < base + ws.length := by
  rcases foldChain_out_lt op acc ws base hacc with h | ⟨h1, h2⟩
  · exact h
  · rw [h2, h1]; simpa using hacc

private theorem foldChain_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (acc : ℕ) (ws : List ℕ) (base : ℕ) :
    Monotone2 ⟨(foldChain op acc ws base).1, 0⟩ := by
  induction ws generalizing acc base with
  | nil => intro g hg; simp [foldChain] at hg
  | cons w ws ih =>
    intro g hg
    simp only [foldChain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
    · exact ih base (base + 1) g hg

private theorem foldChain_closed (op : GateOp) (acc : ℕ) (ws : List ℕ) (base : ℕ)
    (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    ClosedFrom base (foldChain op acc ws base).1 := by
  induction ws generalizing acc base with
  | nil =>
    intro i
    have := i.isLt
    simp [foldChain] at this
  | cons x xs ih =>
    intro i w hw
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [foldChain, List.get_eq_getElem, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hwx
      · simpa using hacc
      · rw [hwx]
        exact Nat.lt_of_lt_of_le (hws x List.mem_cons_self) (by simp)
    | succ k =>
      simp only [foldChain, List.get_eq_getElem, List.getElem_cons_succ] at hw
      have hk : k < (foldChain op base xs (base + 1)).1.length := by
        simp only [foldChain, List.length_cons] at hidx
        omega
      have hrec := ih base (base + 1) (by omega)
        (fun y hy => Nat.lt_of_lt_of_le (hws y (List.mem_cons_of_mem _ hy)) (by omega))
        ⟨k, hk⟩ w hw
      dsimp only at hrec ⊢
      omega

private theorem foldChain_eval_or (acc : ℕ) (ws : List ℕ) (vals : List Bool)
    (hacc : acc < vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := foldChain GateOp.or acc ws vals.length
    (wiresFrom r.1 vals).getD r.2 false =
      (vals.getD acc false || ws.any (fun w => vals.getD w false)) := by
  induction ws generalizing acc vals with
  | nil => simp [foldChain, wiresFrom]
  | cons x xs ih =>
    simp only [foldChain]
    set nextVal : Bool := (vals.getD acc false) || (vals.getD x false)
    set vals' : List Bool := vals ++ [nextVal]
    have hstep : wiresFrom (⟨GateOp.or, [acc, x]⟩ :: (foldChain GateOp.or vals.length xs (vals.length + 1)).1) vals =
        wiresFrom (foldChain GateOp.or vals.length xs (vals.length + 1)).1 vals' := by
      simp [wiresFrom, GateOp.eval, nextVal, vals']
    have hlen : vals'.length = vals.length + 1 := by simp [vals']
    have hacc' : vals.length < vals'.length := by omega
    have hxs' : ∀ w ∈ xs, w < vals'.length := fun w hw => by
      have := hws w (List.mem_cons_of_mem _ hw)
      omega
    have hrec := ih vals.length vals' hacc' hxs'
    rw [hlen] at hrec
    change (wiresFrom (⟨GateOp.or, [acc, x]⟩ :: (foldChain GateOp.or vals.length xs (vals.length + 1)).1) vals).getD
      (foldChain GateOp.or vals.length xs (vals.length + 1)).2 false = _
    rw [hstep, hrec]
    have hgetAcc : vals'.getD vals.length false = nextVal := by simp [vals']
    have hgetXs : xs.any (fun w => vals'.getD w false) = xs.any (fun w => vals.getD w false) := by
      apply list_any_congr
      intro w hw
      have hwlt := hws w (List.mem_cons_of_mem _ hw)
      dsimp only [vals']
      exact List.getD_append _ _ _ _ hwlt
    rw [hgetAcc, hgetXs]
    simp [nextVal, Bool.or_assoc]

private theorem foldChain_eval_and (acc : ℕ) (ws : List ℕ) (vals : List Bool)
    (hacc : acc < vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := foldChain GateOp.and acc ws vals.length
    (wiresFrom r.1 vals).getD r.2 false =
      (vals.getD acc false && ws.all (fun w => vals.getD w false)) := by
  induction ws generalizing acc vals with
  | nil => simp [foldChain, wiresFrom]
  | cons x xs ih =>
    simp only [foldChain]
    set nextVal : Bool := (vals.getD acc false) && (vals.getD x false)
    set vals' : List Bool := vals ++ [nextVal]
    have hstep : wiresFrom (⟨GateOp.and, [acc, x]⟩ :: (foldChain GateOp.and vals.length xs (vals.length + 1)).1) vals =
        wiresFrom (foldChain GateOp.and vals.length xs (vals.length + 1)).1 vals' := by
      simp [wiresFrom, GateOp.eval, nextVal, vals']
    have hlen : vals'.length = vals.length + 1 := by simp [vals']
    have hacc' : vals.length < vals'.length := by omega
    have hxs' : ∀ w ∈ xs, w < vals'.length := fun w hw => by
      have := hws w (List.mem_cons_of_mem _ hw)
      omega
    have hrec := ih vals.length vals' hacc' hxs'
    rw [hlen] at hrec
    change (wiresFrom (⟨GateOp.and, [acc, x]⟩ :: (foldChain GateOp.and vals.length xs (vals.length + 1)).1) vals).getD
      (foldChain GateOp.and vals.length xs (vals.length + 1)).2 false = _
    rw [hstep, hrec]
    have hgetAcc : vals'.getD vals.length false = nextVal := by simp [vals']
    have hgetXs : xs.all (fun w => vals'.getD w false) = xs.all (fun w => vals.getD w false) := by
      apply list_all_congr
      intro w hw
      have hwlt := hws w (List.mem_cons_of_mem _ hw)
      dsimp only [vals']
      exact List.getD_append _ _ _ _ hwlt
    rw [hgetAcc, hgetXs]
    simp [nextVal, Bool.and_assoc]

private def combineList (op : GateOp) (ws : List ℕ) (base : ℕ) : List Gate × ℕ :=
  match ws with
  | [] => ([], 0)
  | w :: rest => foldChain op w rest base

private theorem combineList_length (op : GateOp) (ws : List ℕ) (base : ℕ) :
    (combineList op ws base).1.length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons w rest => simp [combineList, foldChain_length]

private theorem combineList_out_lt (op : GateOp) (ws : List ℕ) (base : ℕ)
    (hne : ws ≠ []) (hws : ∀ w ∈ ws, w < base) :
    (combineList op ws base).2 < base + (ws.length - 1) := by
  cases ws with
  | nil => contradiction
  | cons w rest =>
    simp only [combineList, List.length_cons, Nat.add_sub_cancel]
    exact foldChain_out_lt_add op w rest base (hws w List.mem_cons_self)

private theorem combineList_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ws : List ℕ) (base : ℕ) :
    Monotone2 ⟨(combineList op ws base).1, 0⟩ := by
  cases ws with
  | nil => intro g hg; simp [combineList] at hg
  | cons w rest => exact foldChain_mono op hop w rest base

private theorem combineList_closed (op : GateOp) (ws : List ℕ) (base : ℕ)
    (hws : ∀ w ∈ ws, w < base) :
    ClosedFrom base (combineList op ws base).1 := by
  cases ws with
  | nil => intro i; have := i.isLt; simp [combineList] at this
  | cons w rest =>
    exact foldChain_closed op w rest base (hws w List.mem_cons_self)
      (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private theorem combineList_eval_or (ws : List ℕ) (vals : List Bool)
    (hne : ws ≠ []) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := combineList GateOp.or ws vals.length
    (wiresFrom r.1 vals).getD r.2 false = ws.any (fun w => vals.getD w false) := by
  cases ws with
  | nil => contradiction
  | cons w rest =>
    simpa [combineList] using foldChain_eval_or w rest vals
      (hws w List.mem_cons_self) (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private theorem combineList_eval_and (ws : List ℕ) (vals : List Bool)
    (hne : ws ≠ []) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := combineList GateOp.and ws vals.length
    (wiresFrom r.1 vals).getD r.2 false = ws.all (fun w => vals.getD w false) := by
  cases ws with
  | nil => contradiction
  | cons w rest =>
    simpa [combineList] using foldChain_eval_and w rest vals
      (hws w List.mem_cons_self) (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private def buildOrs {V : Type} (edgesOf : V → List ℕ) : List V → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | g :: gs, base =>
    let r1 := combineList GateOp.or (edgesOf g) base
    let r2 := buildOrs edgesOf gs (base + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private theorem buildOrs_length {V : Type} (edgesOf : V → List ℕ) (gs : List V) (base : ℕ) :
    (buildOrs edgesOf gs base).1.length = (gs.map (fun g => (edgesOf g).length - 1)).sum := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih =>
    simp [buildOrs, List.length_append, combineList_length, ih]

private theorem buildOrs_out_length {V : Type} (edgesOf : V → List ℕ) (gs : List V) (base : ℕ) :
    (buildOrs edgesOf gs base).2.length = gs.length := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih => simp [buildOrs, ih]

private theorem buildOrs_mono {V : Type} (edgesOf : V → List ℕ) (gs : List V) (base : ℕ) :
    Monotone2 ⟨(buildOrs edgesOf gs base).1, 0⟩ := by
  induction gs generalizing base with
  | nil => intro x hx; simp [buildOrs] at hx
  | cons g gs ih =>
    intro x hx
    simp only [buildOrs, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact combineList_mono GateOp.or (Or.inr rfl) (edgesOf g) base x hx1
    · exact ih (base + (combineList GateOp.or (edgesOf g) base).1.length) x hx2

private theorem buildOrs_closed {V : Type} (edgesOf : V → List ℕ) (gs : List V) (base : ℕ)
    (hws : ∀ g ∈ gs, ∀ w ∈ edgesOf g, w < base) :
    ClosedFrom base (buildOrs edgesOf gs base).1 := by
  induction gs generalizing base with
  | nil => intro i; have := i.isLt; simp [buildOrs] at this
  | cons g gs ih =>
    apply closedFrom_append
    · exact combineList_closed GateOp.or (edgesOf g) base (hws g List.mem_cons_self)
    · exact ih (base + (combineList GateOp.or (edgesOf g) base).1.length)
        (fun g' hg' w hw => Nat.lt_of_lt_of_le (hws g' (List.mem_cons_of_mem _ hg') w hw) (by omega))

private theorem buildOrs_outs_lt {V : Type} (edgesOf : V → List ℕ) (gs : List V) (base : ℕ)
    (hne : ∀ g ∈ gs, edgesOf g ≠ []) (hws : ∀ g ∈ gs, ∀ w ∈ edgesOf g, w < base) :
    ∀ w ∈ (buildOrs edgesOf gs base).2, w < base + (buildOrs edgesOf gs base).1.length := by
  induction gs generalizing base with
  | nil => intro w hw; simp [buildOrs] at hw
  | cons g gs ih =>
    intro w hw
    simp only [buildOrs, List.mem_cons, List.length_append] at hw ⊢
    rcases hw with rfl | hw2
    · have h1 := combineList_out_lt GateOp.or (edgesOf g) base
        (hne g List.mem_cons_self) (hws g List.mem_cons_self)
      rw [combineList_length]
      omega
    · have h2 := ih (base + (combineList GateOp.or (edgesOf g) base).1.length)
        (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' y hy => Nat.lt_of_lt_of_le (hws g' (List.mem_cons_of_mem _ hg') y hy) (by omega))
        w hw2
      omega

private theorem buildOrs_eval_all {V : Type} (edgesOf : V → List ℕ) (gs : List V) (vals : List Bool)
    (hne : ∀ g ∈ gs, edgesOf g ≠ []) (hws : ∀ g ∈ gs, ∀ w ∈ edgesOf g, w < vals.length) :
    let r := buildOrs edgesOf gs vals.length
    (r.2.all (fun w => (wiresFrom r.1 vals).getD w false)) =
      gs.all (fun g => (edgesOf g).any (fun k => vals.getD k false)) := by
  induction gs generalizing vals with
  | nil => simp [buildOrs]
  | cons g gs ih =>
    simp only [buildOrs]
    set r1 := combineList GateOp.or (edgesOf g) vals.length
    set vals1 := wiresFrom r1.1 vals
    have hlen1 : vals1.length = vals.length + r1.1.length := wiresFrom_length r1.1 vals
    set r2 := buildOrs edgesOf gs (vals.length + r1.1.length)
    simp only [List.all_cons]
    have hhead : (wiresFrom (r1.1 ++ r2.1) vals).getD r1.2 false =
        (edgesOf g).any (fun k => vals.getD k false) := by
      rw [wiresFrom_append]
      have hlt1 : r1.2 < vals1.length := by
        rw [hlen1]
        exact Nat.lt_of_lt_of_le
          (combineList_out_lt GateOp.or (edgesOf g) vals.length
            (hne g List.mem_cons_self) (hws g List.mem_cons_self))
          (by rw [combineList_length])
      rw [wiresFrom_getD_lt r2.1 vals1 r1.2 hlt1]
      exact combineList_eval_or (edgesOf g) vals
        (hne g List.mem_cons_self) (hws g List.mem_cons_self)
    have htail : r2.2.all (fun w => (wiresFrom (r1.1 ++ r2.1) vals).getD w false) =
        gs.all (fun g' => (edgesOf g').any (fun k => vals.getD k false)) := by
      have hrec := ih vals1
        (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' y hy => by
          have := hws g' (List.mem_cons_of_mem _ hg') y hy
          omega)
      rw [hlen1] at hrec
      rw [wiresFrom_append]
      change r2.2.all (fun w => (wiresFrom r2.1 vals1).getD w false) = _
      rw [hrec]
      apply list_all_congr
      intro g' hg'
      apply list_any_congr
      intro k hk
      have hklt := hws g' (List.mem_cons_of_mem _ hg') k hk
      dsimp only [vals1]
      exact wiresFrom_getD_lt r1.1 vals k hklt
    rw [hhead, htail]

end UpperCircuit

section GraphColoring

private theorem perm_iff_eq {Q : Type} (π : Equiv.Perm Q) (a b : Q) :
    (∀ j : Q, j ≠ b → a ≠ π j) ↔ a = π b := by
  constructor
  · intro h
    by_contra hne
    have h1 : π.symm a ≠ b := fun heq => hne (by rw [← heq, π.apply_symm_apply])
    exact h (π.symm a) h1 (by simp)
  · rintro rfl j hj hEq
    exact hj (π.injective hEq.symm)

private theorem exists_perm_two {Q : Type} [DecidableEq Q] {a b x y : Q}
    (hab : a ≠ b) (hxy : x ≠ y) : ∃ π : Equiv.Perm Q, π a = x ∧ π b = y := by
  let σ : Equiv.Perm Q := Equiv.swap a x
  let τ : Equiv.Perm Q := Equiv.swap (σ b) y
  refine ⟨τ * σ, ?_, ?_⟩
  · have h1 : σ a = x := Equiv.swap_apply_left a x
    have h2 : σ b ≠ x := by
      intro hEq
      apply hab
      apply σ.injective
      rw [h1, hEq]
    have h3 : τ x = x := Equiv.swap_apply_of_ne_of_ne h2.symm hxy
    simp [τ, Equiv.Perm.mul_apply, h1, h3]
  · simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private theorem exists_perm_of_at_most_two {Q : Type} [DecidableEq Q] {E : Type} [DecidableEq E]
    (inc : Finset E) (hcard : inc.card ≤ 2) (port : E → Q) (col : E → Q)
    (hvalid : ∀ e₁ ∈ inc, ∀ e₂ ∈ inc, port e₁ = port e₂ ↔ col e₁ = col e₂) :
    ∃ π : Equiv.Perm Q, ∀ e ∈ inc, π (port e) = col e := by
  rcases Nat.lt_trichotomy inc.card 1 with h0 | h1 | hgt1
  · have hem : inc = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hem
    exact ⟨1, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  · obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
    subst heq
    refine ⟨Equiv.swap (port e) (col e), ?_⟩
    intro e' he'
    simp only [Finset.mem_singleton] at he'
    subst he'
    exact Equiv.swap_apply_left _ _
  · have h2 : inc.card = 2 := by omega
    obtain ⟨e₁, e₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    subst heq
    by_cases hp : port e₁ = port e₂
    · have hc : col e₁ = col e₂ := (hvalid e₁ (by simp) e₂ (by simp)).mp hp
      refine ⟨Equiv.swap (port e₁) (col e₁), ?_⟩
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Equiv.swap_apply_left _ _
      · rw [← hp, ← hc]
        exact Equiv.swap_apply_left _ _
    · have hc : col e₁ ≠ col e₂ := fun h => hp ((hvalid e₁ (by simp) e₂ (by simp)).mpr h)
      obtain ⟨π, hπ1, hπ2⟩ := exists_perm_two hp hc
      refine ⟨π, ?_⟩
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption

private theorem eq_of_card_two_not_split {E Q : Type} [DecidableEq E] [DecidableEq Q]
    (S : Finset E) (hcard : S.card = 2) (f : E → Q) (hns : (S.image f).card ≠ 2)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  by_contra hne
  have hsub : ({f a, f b} : Finset Q) ⊆ S.image f := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finset.mem_image_of_mem f ha
    · exact Finset.mem_image_of_mem f hb
  have hle : (S.image f).card ≤ 2 := le_trans Finset.card_image_le (le_of_eq hcard)
  have hge : 2 ≤ (S.image f).card := by
    have h2 : ({f a, f b} : Finset Q).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  omega

private theorem split_of_card_two {E Q : Type} [DecidableEq E] [DecidableEq Q]
    (S : Finset E) (hcard : S.card = 2) (f : E → Q) (hs : (S.image f).card = 2)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : f a ≠ f b := by
  intro heq
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard
  have hxy_sub : (S.image f) ⊆ {f x} := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨e, he, rfl⟩ := hq
    rw [hS] at ha hb he
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rcases he with rfl | rfl <;> simp [heq]
    · rcases he with rfl | rfl <;> simp [heq]
    · exact absurd rfl hne
  have hc : (S.image f).card ≤ 1 := le_trans (Finset.card_le_card hxy_sub) (by simp)
  omega

private theorem acyclic_color {n m : ℕ}
    (u v : Fin m → Fin n) (huv : ∀ e, u e < v e)
    (inc : Fin n → Finset (Fin m))
    (hinc : ∀ i e, e ∈ inc i ↔ u e = i ∨ v e = i)
    (hdeg : ∀ i, (inc i).card ≤ 2)
    (port : Fin n → Fin m → Fin 3)
    (V_g : Finset (Fin n)) (E_g : Finset (Fin m))
    (hV_conn : ∀ i ∈ V_g, ∀ j ∈ V_g, Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j)
    (hE_src : ∀ e ∈ E_g, u e ∈ V_g ∧ v e ∈ V_g)
    (A_g : Finset (Fin m)) (hA_sub : A_g ⊆ E_g)
    (hnotfull : (∃ i ∈ V_g, (inc i).card < 2) ∨ (∃ e ∈ E_g, e ∉ A_g)) :
    ∀ k : ℕ, ∀ F : Finset (Fin m), F ⊆ A_g → F.card = k →
      ∃ col : Fin m → Fin 3,
        ∀ i ∈ V_g, ∀ e₁ ∈ inc i ∩ F, ∀ e₂ ∈ inc i ∩ F,
          port i e₁ = port i e₂ ↔ col e₁ = col e₂ := by
  intro k
  induction k with
  | zero =>
    intro F _ hF
    have hem : F = ∅ := Finset.card_eq_zero.mp hF
    subst hem
    exact ⟨fun _ => 0, fun _ _ _ h1 => False.elim (Finset.notMem_empty _ (Finset.mem_inter.mp h1).2)⟩
  | succ k ih =>
    intro F hFA hFcard
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hleaf : ∃ i ∈ V_g, (inc i ∩ F).card = 1 := by
      by_contra hno
      push Not at hno
      let W : Finset (Fin n) := V_g.filter (fun i => (inc i ∩ F).Nonempty)
      obtain ⟨e₀, he₀⟩ := hFne
      have he₀E : e₀ ∈ E_g := hA_sub (hFA he₀)
      have hu₀ : u e₀ ∈ W := Finset.mem_filter.mpr
        ⟨(hE_src e₀ he₀E).1, ⟨e₀, Finset.mem_inter.mpr ⟨(hinc (u e₀) e₀).mpr (Or.inl rfl), he₀⟩⟩⟩
      have hWdeg : ∀ i ∈ W, (inc i).card = 2 ∧ inc i ⊆ F := by
        intro i hi
        have hiV : i ∈ V_g := (Finset.mem_filter.mp hi).1
        have hine : (inc i ∩ F).Nonempty := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (inc i ∩ F).card := Finset.card_pos.mpr hine
        have hle2 : (inc i ∩ F).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_left) (hdeg i)
        have hne1 : (inc i ∩ F).card ≠ 1 := hno i hiV
        have heq2 : (inc i ∩ F).card = 2 := by omega
        have hdeg_le : (inc i).card ≤ 2 := hdeg i
        have hc2 : (inc i).card = 2 := by
          have := Finset.card_le_card (Finset.inter_subset_left : inc i ∩ F ⊆ inc i)
          omega
        have heq_sub : inc i ∩ F = inc i :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc2, heq2])
        exact ⟨hc2, fun e he => (Finset.mem_inter.mp (heq_sub ▸ he)).2⟩
      have hW_step : ∀ p q : Fin n, (∃ e : Fin m, u e = p ∧ v e = q) → (p ∈ W ↔ q ∈ W) := by
        rintro p q ⟨e, rfl, rfl⟩
        constructor
        · intro hp
          have hsub := (hWdeg (u e) hp).2
          have heF : e ∈ F := hsub ((hinc (u e) e).mpr (Or.inl rfl))
          have hqV : v e ∈ V_g := (hE_src e (hA_sub (hFA heF))).2
          exact Finset.mem_filter.mpr ⟨hqV, ⟨e, Finset.mem_inter.mpr ⟨(hinc (v e) e).mpr (Or.inr rfl), heF⟩⟩⟩
        · intro hq
          have hsub := (hWdeg (v e) hq).2
          have heF : e ∈ F := hsub ((hinc (v e) e).mpr (Or.inr rfl))
          have hpV : u e ∈ V_g := (hE_src e (hA_sub (hFA heF))).1
          exact Finset.mem_filter.mpr ⟨hpV, ⟨e, Finset.mem_inter.mpr ⟨(hinc (u e) e).mpr (Or.inl rfl), heF⟩⟩⟩
      have hVW : ∀ i ∈ V_g, i ∈ W := by
        intro i hi
        have hrel := hV_conn (u e₀) (Finset.mem_filter.mp hu₀).1 i hi
        have hprop : ∀ a b, Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) a b → (a ∈ W ↔ b ∈ W) := by
          intro a b hab
          induction hab with
          | rel x y h => exact hW_step x y h
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hprop _ _ hrel).mp hu₀
      rcases hnotfull with ⟨i, hiV, hlt2⟩ | ⟨e, heE, heNA⟩
      · exact absurd (hWdeg i (hVW i hiV)).1 (Nat.ne_of_lt hlt2)
      · have huW : u e ∈ W := hVW (u e) (hE_src e heE).1
        have heF : e ∈ F := (hWdeg (u e) huW).2 ((hinc (u e) e).mpr (Or.inl rfl))
        exact heNA (hFA heF)
    obtain ⟨i, hiV, hcard1⟩ := hleaf
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard1
    have heMem : e ∈ inc i ∩ F := by rw [heq]; simp
    have heInc : e ∈ inc i := (Finset.mem_inter.mp heMem).1
    have heF : e ∈ F := (Finset.mem_inter.mp heMem).2
    have hFer : (F.erase e).card = k := by
      have := Finset.card_erase_of_mem heF
      omega
    obtain ⟨col', hcol'⟩ := ih (F.erase e) (Finset.Subset.trans (Finset.erase_subset _ _) hFA) hFer
    have huv_ne : u e ≠ v e := ne_of_lt (huv e)
    let j : Fin n := if u e = i then v e else u e
    have hj_ne : j ≠ i := by
      dsimp [j]
      split_ifs with h
      · intro hvi; exact huv_ne (h.trans hvi.symm)
      · exact h
    have he_inc_j : e ∈ inc j := by
      dsimp [j]
      split_ifs with h
      · exact (hinc (v e) e).mpr (Or.inr rfl)
      · exact (hinc (u e) e).mpr (Or.inl rfl)
    have hj_sub : (inc j ∩ F.erase e).card ≤ 1 := by
      have hsub : insert e (inc j ∩ F.erase e) ⊆ inc j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_inter] at hx
        rcases hx with rfl | ⟨hx1, _⟩ <;> assumption
      have hnot : e ∉ inc j ∩ F.erase e := by simp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have := hdeg j
      omega
    have hc_exists : ∃ ce : Fin 3, ∀ e' ∈ inc j ∩ F.erase e,
        port j e = port j e' ↔ ce = col' e' := by
      rcases Nat.lt_or_eq_of_le hj_sub with h0 | h1
      · have hem : inc j ∩ F.erase e = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hem]
        exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · obtain ⟨e', heq'⟩ := Finset.card_eq_one.mp h1
        by_cases hp : port j e = port j e'
        · refine ⟨col' e', ?_⟩
          intro x hx
          rw [heq', Finset.mem_singleton] at hx
          rw [hx]
          exact ⟨fun _ => rfl, fun _ => hp⟩
        · refine ⟨if col' e' = 0 then 1 else 0, ?_⟩
          intro x hx
          rw [heq', Finset.mem_singleton] at hx
          rw [hx]
          constructor
          · intro hp'; exact absurd hp' hp
          · intro hce
            exfalso
            by_cases h0 : col' e' = 0
            · simp only [h0, ↓reduceIte] at hce
              exact absurd hce (by decide)
            · simp only [h0, ↓reduceIte] at hce
              exact h0 hce.symm
    obtain ⟨ce, hce⟩ := hc_exists
    refine ⟨fun x => if x = e then ce else col' x, ?_⟩
    intro w hwV e₁ he₁ e₂ he₂
    by_cases heq12 : e₁ = e₂
    · subst heq12; simp
    by_cases h1e : e₁ = e
    · subst h1e
      have hne2 : e₂ ≠ e₁ := Ne.symm heq12
      have hce' := hce e₂
      have hw_ne_i : w ≠ i := by
        intro rfl
        have h2in : e₂ ∈ inc w ∩ F := he₂
        rw [heq, Finset.mem_singleton] at h2in
        exact hne2 h2in
      have he1inc : e₁ ∈ inc w := (Finset.mem_inter.mp he₁).1
      have hwj : w = j := by
        rcases (hinc w e₁).mp he1inc with hwu | hwv
        · dsimp [j]; split_ifs with hui
          · exact absurd (hwu.symm.trans hui) hw_ne_i
          · exact hwu.symm
        · dsimp [j]; split_ifs with hui
          · exact hwv.symm
          · exfalso; rcases (hinc i e₁).mp heInc with hiu | hiv
            · exact hui hiu
            · exact hw_ne_i (hwv.symm.trans hiv)
      subst hwj
      have h2Fer : e₂ ∈ inc j ∩ F.erase e₁ :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₂).1, Finset.mem_erase.mpr ⟨hne2, (Finset.mem_inter.mp he₂).2⟩⟩
      simp only [↓reduceIte, hne2]
      exact hce' h2Fer
    · by_cases h2e : e₂ = e
      · subst h2e
        have hw_ne_i : w ≠ i := by
          intro rfl
          have h1in : e₁ ∈ inc w ∩ F := he₁
          rw [heq, Finset.mem_singleton] at h1in
          exact h1e h1in
        have he2inc : e₂ ∈ inc w := (Finset.mem_inter.mp he₂).1
        have hwj : w = j := by
          rcases (hinc w e₂).mp he2inc with hwu | hwv
          · dsimp [j]; split_ifs with hui
            · exact absurd (hwu.symm.trans hui) hw_ne_i
            · exact hwu.symm
          · dsimp [j]; split_ifs with hui
            · exact hwv.symm
            · exfalso; rcases (hinc i e₂).mp heInc with hiu | hiv
              · exact hui hiu
              · exact hw_ne_i (hwv.symm.trans hiv)
        subst hwj
        have h1Fer : e₁ ∈ inc j ∩ F.erase e₂ :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₁).1, Finset.mem_erase.mpr ⟨h1e, (Finset.mem_inter.mp he₁).2⟩⟩
        simp only [h1e, ↓reduceIte]
        rw [eq_comm, eq_comm (a := col' e₁) (b := ce)]
        exact hce e₁ h1Fer
      · simp only [h1e, h2e, ↓reduceIte]
        exact hcol' w hwV e₁
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₁).1, Finset.mem_erase.mpr ⟨h1e, (Finset.mem_inter.mp he₁).2⟩⟩)
          e₂
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₂).1, Finset.mem_erase.mpr ⟨h2e, (Finset.mem_inter.mp he₂).2⟩⟩)

private def adjRun {n m : ℕ} (inc : Fin n → Finset (Fin m)) (split : Fin n → Prop)
    (a b : Fin m) : Prop :=
  a ≠ b ∧ ∃ v : Fin n, ¬ split v ∧ a ∈ inc v ∧ b ∈ inc v

private def sameRun {n m : ℕ} (inc : Fin n → Finset (Fin m)) (split : Fin n → Prop)
    (a b : Fin m) : Prop :=
  Relation.EqvGen (adjRun inc split) a b

private def linkSet {n m : ℕ} (inc : Fin n → Finset (Fin m)) (K : Finset (Fin n))
    (a b : Fin m) : Prop :=
  a ≠ b ∧ ∃ v ∈ K, a ∈ inc v ∧ b ∈ inc v

private theorem link_insert_split {n m : ℕ} (inc : Fin n → Finset (Fin m))
    (K : Finset (Fin n)) (w : Fin n) (a b : Fin m)
    (hwinc : ∀ e, e ∈ inc w ↔ e = a ∨ e = b) :
    ∀ x y : Fin m, Relation.EqvGen (linkSet inc (insert w K)) x y →
      Relation.EqvGen (linkSet inc K) x y ∨
      ((Relation.EqvGen (linkSet inc K) x a ∨ Relation.EqvGen (linkSet inc K) x b) ∧
       (Relation.EqvGen (linkSet inc K) y a ∨ Relation.EqvGen (linkSet inc K) y b)) := by
  intro x y hxy
  induction hxy with
  | rel x y h =>
    rcases h with ⟨hne, v, hv, hxv, hyv⟩
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hvK
    · right
      have hxab := (hwinc x).mp hxv
      have hyab := (hwinc y).mp hyv
      refine ⟨?_, ?_⟩
      · rcases hxab with rfl | rfl
        · exact Or.inl (.refl _)
        · exact Or.inr (.refl _)
      · rcases hyab with rfl | rfl
        · exact Or.inl (.refl _)
        · exact Or.inr (.refl _)
    · left
      exact .rel x y ⟨hne, v, hvK, hxv, hyv⟩
  | refl => left; exact .refl _
  | symm _ _ _ ih =>
    rcases ih with h | ⟨h1, h2⟩
    · exact Or.inl (.symm _ _ h)
    · exact Or.inr ⟨h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨h1a, h1b⟩
    · rcases ih2 with h2 | ⟨h2a, h2b⟩
      · exact Or.inl (.trans _ _ _ h1 h2)
      · right
        refine ⟨?_, h2b⟩
        rcases h2a with hya | hyb
        · exact Or.inl (.trans _ _ _ h1 hya)
        · exact Or.inr (.trans _ _ _ h1 hyb)
    · rcases ih2 with h2 | ⟨_, h2b⟩
      · right
        refine ⟨h1a, ?_⟩
        rcases h1b with hya | hyb
        · exact Or.inl (.trans _ _ _ (.symm _ _ h2) hya)
        · exact Or.inr (.trans _ _ _ (.symm _ _ h2) hyb)
      · exact Or.inr ⟨h1a, h2b⟩

private theorem run_card_and_boundary {n m : ℕ}
    (u v : Fin m → Fin n) (huv : ∀ e, u e < v e)
    (inc : Fin n → Finset (Fin m))
    (hinc : ∀ i e, e ∈ inc i ↔ u e = i ∨ v e = i)
    (split : Fin n → Prop)
    (V_g : Finset (Fin n)) (E_g : Finset (Fin m))
    (hV_deg : ∀ i ∈ V_g, (inc i).card = 2)
    (hE_src : ∀ e ∈ E_g, u e ∈ V_g ∧ v e ∈ V_g)
    (hE_mem : ∀ i ∈ V_g, ∀ e ∈ inc i, e ∈ E_g)
    (S : Finset (Fin n)) (hS_def : ∀ i, i ∈ S ↔ i ∈ V_g ∧ split i)
    {e₀ : Fin m} (he₀ : e₀ ∈ E_g)
    (R : Finset (Fin m)) (hR : ∀ e, e ∈ R ↔ e ∈ E_g ∧ sameRun inc split e₀ e)
    (V₀ : Finset (Fin n)) (hV₀ : ∀ w, w ∈ V₀ ↔ w ∈ V_g ∧ ¬ split w ∧ (inc w ∩ R).Nonempty) :
    (∀ e ∈ R, ∀ w ∈ V_g, ¬ split w → e ∈ inc w → ∀ e' ∈ inc w, e' ∈ R) ∧
    (∀ w ∈ V₀, inc w ⊆ R) ∧
    (∑ e ∈ R, (S.filter (fun w => e ∈ inc w)).card) + 2 * V₀.card = 2 * R.card ∧
    R.card ≤ V₀.card + 1 := by
  classical
  have hR_closed : ∀ e ∈ R, ∀ w ∈ V_g, ¬ split w → e ∈ inc w → ∀ e' ∈ inc w, e' ∈ R := by
    intro e he w hw hns hew e' he'w
    have he_same : sameRun inc split e₀ e := ((hR e).mp he).2
    have he'E : e' ∈ E_g := hE_mem w hw e' he'w
    refine (hR e').mpr ⟨he'E, ?_⟩
    by_cases heq : e = e'
    · subst heq; exact he_same
    · exact .trans _ _ _ he_same (.rel e e' ⟨heq, w, hns, hew, he'w⟩)
  have hV₀_sub : ∀ w ∈ V₀, inc w ⊆ R := by
    intro w hw e' he'
    have hwf := (hV₀ w).mp hw
    obtain ⟨e, he⟩ := hwf.2.2
    have heR := (Finset.mem_inter.mp he).2
    have heinc := (Finset.mem_inter.mp he).1
    exact hR_closed e heR w hwf.1 hwf.2.1 heinc e' he'
  have hsum_eq : (∑ e ∈ R, (S.filter (fun w => e ∈ inc w)).card) + 2 * V₀.card = 2 * R.card := by
    have hV_split : ∀ e ∈ R,
        (S.filter (fun w => e ∈ inc w)).card + (V₀.filter (fun w => e ∈ inc w)).card = 2 := by
      intro e he
      have heE : e ∈ E_g := ((hR e).mp he).1
      have huv_e := hE_src e heE
      have huv_ne : u e ≠ v e := ne_of_lt (huv e)
      have hVg_e : V_g.filter (fun w => e ∈ inc w) = {u e, v e} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hinc w e]
        constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rintro (rfl | rfl)
          · exact ⟨huv_e.1, Or.inl rfl⟩
          · exact ⟨huv_e.2, Or.inr rfl⟩
      have hdisj : Disjoint (S.filter (fun w => e ∈ inc w)) (V₀.filter (fun w => e ∈ inc w)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have h1' := (hS_def w).mp (Finset.mem_filter.mp h1).1
        have h2' := (hV₀ w).mp (Finset.mem_filter.mp h2).1
        exact h2'.2.1 h1'.2
      have hunion : S.filter (fun w => e ∈ inc w) ∪ V₀.filter (fun w => e ∈ inc w) =
          V_g.filter (fun w => e ∈ inc w) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, hS_def, hV₀]
        constructor
        · rintro (⟨⟨hwV, _⟩, hew⟩ | ⟨⟨hwV, _⟩, hew⟩) <;> exact ⟨hwV, hew⟩
        · rintro ⟨hwV, hew⟩
          by_cases hsp : split w
          · exact Or.inl ⟨⟨hwV, hsp⟩, hew⟩
          · exact Or.inr ⟨⟨hwV, hsp, ⟨e, Finset.mem_inter.mpr ⟨hew, he⟩⟩⟩, hew⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hVg_e, Finset.card_pair huv_ne]
    have htot : ∑ e ∈ R, ((S.filter (fun w => e ∈ inc w)).card + (V₀.filter (fun w => e ∈ inc w)).card) =
        2 * R.card := by
      calc ∑ e ∈ R, ((S.filter (fun w => e ∈ inc w)).card + (V₀.filter (fun w => e ∈ inc w)).card)
          = ∑ _e ∈ R, 2 := Finset.sum_congr rfl hV_split
        _ = R.card * 2 := by simp
        _ = 2 * R.card := Nat.mul_comm _ _
    rw [Finset.sum_add_distrib] at htot
    have hswap : ∑ e ∈ R, (V₀.filter (fun w => e ∈ inc w)).card = 2 * V₀.card := by
      calc ∑ e ∈ R, (V₀.filter (fun w => e ∈ inc w)).card
          = ∑ e ∈ R, ∑ w ∈ V₀, (if e ∈ inc w then 1 else 0) := by
            apply Finset.sum_congr rfl; intro e _; simp only [Finset.card_filter]
        _ = ∑ w ∈ V₀, ∑ e ∈ R, (if e ∈ inc w then 1 else 0) := Finset.sum_comm
        _ = ∑ w ∈ V₀, (R.filter (fun e => e ∈ inc w)).card := by
            apply Finset.sum_congr rfl; intro w _; simp only [Finset.card_filter]
        _ = ∑ _w ∈ V₀, 2 := by
            apply Finset.sum_congr rfl
            intro w hw
            have hsub := hV₀_sub w hw
            have heq : R.filter (fun e => e ∈ inc w) = inc w := by
              ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [heq]
            exact hV_deg w ((hV₀ w).mp hw).1
        _ = 2 * V₀.card := by simp [Nat.mul_comm]
    omega
  have hcomp_bound : R.card ≤ V₀.card + 1 := by
    let compSet := fun K : Finset (Fin n) =>
      R.image (fun e => R.filter (fun e' => Relation.EqvGen (linkSet inc K) e e'))
    have h_erase_card : ∀ {α : Type} [DecidableEq α] (s : Finset α) (a : α),
        s.card ≤ (s.erase a).card + 1 := by
      intro α _ s a
      by_cases ha : a ∈ s
      · rw [Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    have hstep : ∀ (K : Finset (Fin n)) (w : Fin n), w ∈ V₀ →
        (compSet K).card ≤ (compSet (insert w K)).card + 1 := by
      intro K w hwV₀
      have hwV : w ∈ V_g := ((hV₀ w).mp hwV₀).1
      have hwdeg : (inc w).card = 2 := hV_deg w hwV
      obtain ⟨a, b, hab, hwinc_eq⟩ := Finset.card_eq_two.mp hwdeg
      have hwinc_iff : ∀ e, e ∈ inc w ↔ e = a ∨ e = b := by
        intro e; rw [hwinc_eq]; simp
      have haR : a ∈ R := hV₀_sub w hwV₀ (by rw [hwinc_eq]; simp)
      let ca := R.filter (fun e' => Relation.EqvGen (linkSet inc K) a e')
      let cb := R.filter (fun e' => Relation.EqvGen (linkSet inc K) b e')
      let m_set := R.filter (fun e' => Relation.EqvGen (linkSet inc (insert w K)) a e')
      have hm_in : m_set ∈ compSet (insert w K) := Finset.mem_image_of_mem _ haR
      have hmono_link : ∀ p q, Relation.EqvGen (linkSet inc K) p q →
          Relation.EqvGen (linkSet inc (insert w K)) p q := by
        intro p q hpq
        induction hpq with
        | rel x y h =>
          rcases h with ⟨hne, v, hvK, hxv, hyv⟩
          exact .rel x y ⟨hne, v, Finset.mem_insert_of_mem hvK, hxv, hyv⟩
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hsub : ((compSet K).erase ca).erase cb ⊆ (compSet (insert w K)).erase m_set := by
        intro c hc
        have hne_b : c ≠ cb := (Finset.mem_erase.mp hc).1
        have hc1 := (Finset.mem_erase.mp hc).2
        have hne_a : c ≠ ca := (Finset.mem_erase.mp hc1).1
        have hcK := (Finset.mem_erase.mp hc1).2
        obtain ⟨e, heR, rfl⟩ := Finset.mem_image.mp hcK
        have hna : ¬ Relation.EqvGen (linkSet inc K) e a := by
          intro h
          apply hne_a
          ext x
          simp only [ca, Finset.mem_filter]
          exact and_congr_right fun _ => ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
        have hnb : ¬ Relation.EqvGen (linkSet inc K) e b := by
          intro h
          apply hne_b
          ext x
          simp only [cb, Finset.mem_filter]
          exact and_congr_right fun _ => ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
        have heq_cls : R.filter (fun e' => Relation.EqvGen (linkSet inc K) e e') =
            R.filter (fun e' => Relation.EqvGen (linkSet inc (insert w K)) e e') := by
          ext x
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ⟨hmono_link e x, fun h => ?_⟩
          rcases link_insert_split inc K w a b hwinc_iff e x h with hl | ⟨hl, _⟩
          · exact hl
          · rcases hl with h1 | h2
            · exact absurd h1 hna
            · exact absurd h2 hnb
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hcm
          have ha_mem : a ∈ m_set := Finset.mem_filter.mpr ⟨haR, .refl _⟩
          rw [← hcm] at ha_mem
          exact hna (Finset.mem_filter.mp ha_mem).2
        · rw [heq_cls]
          exact Finset.mem_image_of_mem _ heR
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hm_in] at hcard_le
      have hpos : 1 ≤ (compSet (insert w K)).card := Finset.card_pos.mpr ⟨m_set, hm_in⟩
      have he1 := h_erase_card (compSet K) ca
      have he2 := h_erase_card ((compSet K).erase ca) cb
      omega
    have hK_ind : ∀ k : ℕ, ∀ K : Finset (Fin n), K ⊆ V₀ → K.card = k →
        (compSet ∅).card ≤ (compSet K).card + k := by
      intro k
      induction k with
      | zero =>
        intro K _ hK
        have hem : K = ∅ := Finset.card_eq_zero.mp hK
        subst hem
        simp
      | succ k ih =>
        intro K hKV₀ hKcard
        obtain ⟨w, hwK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
        have hKer : (K.erase w).card = k := by
          have := Finset.card_erase_of_mem hwK
          omega
        have hrec := ih (K.erase w) (Finset.Subset.trans (Finset.erase_subset _ _) hKV₀) hKer
        have hst := hstep (K.erase w) w (hKV₀ hwK)
        rw [Finset.insert_erase hwK] at hst
        omega
    have h0_card : (compSet ∅).card = R.card := by
      have hinj : ∀ e₁ ∈ R, ∀ e₂ ∈ R,
          R.filter (fun e' => Relation.EqvGen (linkSet inc ∅) e₁ e') =
          R.filter (fun e' => Relation.EqvGen (linkSet inc ∅) e₂ e') → e₁ = e₂ := by
        intro e₁ he₁ e₂ _ heq
        have hmem : e₁ ∈ R.filter (fun e' => Relation.EqvGen (linkSet inc ∅) e₁ e') :=
          Finset.mem_filter.mpr ⟨he₁, .refl _⟩
        rw [heq] at hmem
        have hrel := (Finset.mem_filter.mp hmem).2
        have : ∀ a b, Relation.EqvGen (linkSet inc ∅) a b → a = b := by
          intro a b hab
          induction hab with
          | rel _ _ h =>
            obtain ⟨_, v, hv, _⟩ := h
            exact False.elim (Finset.notMem_empty _ hv)
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (this _ _ hrel).symm
      exact Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq => hinj e₁ he₁ e₂ he₂ heq)
    have hV₀_conn : ∀ e ∈ R, Relation.EqvGen (linkSet inc V₀) e₀ e := by
      have hpath_E : ∀ p q, Relation.EqvGen (adjRun inc split) p q → (p ∈ E_g ↔ q ∈ E_g) := by
        intro p q hpq
        induction hpq with
        | rel a' b' ha'b' =>
          rcases ha'b' with ⟨_, w', _, ha', hb'⟩
          constructor
          · intro ha'E
            have hw'V : w' ∈ V_g := by
              rcases (hinc w' a').mp ha' with h1 | h2
              · rw [← h1]; exact (hE_src a' ha'E).1
              · rw [← h2]; exact (hE_src a' ha'E).2
            exact hE_mem w' hw'V b' hb'
          · intro hb'E
            have hw'V : w' ∈ V_g := by
              rcases (hinc w' b').mp hb' with h1 | h2
              · rw [← h1]; exact (hE_src b' hb'E).1
              · rw [← h2]; exact (hE_src b' hb'E).2
            exact hE_mem w' hw'V a' ha'
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have haux : ∀ a b, Relation.EqvGen (adjRun inc split) a b →
          sameRun inc split e₀ a → Relation.EqvGen (linkSet inc V₀) a b := by
        intro a b hab hsa
        induction hab with
        | rel x y hxy =>
          rcases hxy with ⟨hne, w, hns, hxw, hyw⟩
          have hxE : x ∈ E_g := (hpath_E e₀ x hsa).mp he₀
          have hxR : x ∈ R := (hR x).mpr ⟨hxE, hsa⟩
          have hwV : w ∈ V_g := by
            rcases (hinc w x).mp hxw with h1 | h2
            · rw [← h1]; exact (hE_src x hxE).1
            · rw [← h2]; exact (hE_src x hxE).2
          have hwV₀ : w ∈ V₀ := (hV₀ w).mpr ⟨hwV, hns, ⟨x, Finset.mem_inter.mpr ⟨hxw, hxR⟩⟩⟩
          exact .rel x y ⟨hne, w, hwV₀, hxw, hyw⟩
        | refl => exact .refl _
        | symm p q hpq ih =>
          have hsp : sameRun inc split e₀ p := .trans _ _ _ hsa (.symm _ _ hpq)
          exact .symm _ _ (ih hsp)
        | trans p q r hpq _ ih1 ih2 =>
          have hsq : sameRun inc split e₀ q := .trans _ _ _ hsa hpq
          exact .trans _ _ _ (ih1 hsa) (ih2 hsq)
      intro e he
      exact haux e₀ e ((hR e).mp he).2 (.refl _)
    have hV₀_card : (compSet V₀).card = 1 := by
      have heq : compSet V₀ = {R} := by
        ext c
        simp only [compSet, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨e, heR, rfl⟩
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hxR
          exact .trans _ _ _ (.symm _ _ (hV₀_conn e heR)) (hV₀_conn x hxR)
        · rintro rfl
          refine ⟨e₀, (hR e₀).mpr ⟨he₀, .refl _⟩, ?_⟩
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact hV₀_conn x
      rw [heq]
      simp
    have hbound := hK_ind V₀.card V₀ Finset.Subset.rfl rfl
    rw [h0_card, hV₀_card] at hbound
    omega
  exact ⟨hR_closed, hV₀_sub, hsum_eq, hcomp_bound⟩

private theorem split_edges_diff_run {n m : ℕ}
    (u v : Fin m → Fin n) (huv : ∀ e, u e < v e)
    (inc : Fin n → Finset (Fin m))
    (hinc : ∀ i e, e ∈ inc i ↔ u e = i ∨ v e = i)
    (split : Fin n → Prop)
    (V_g : Finset (Fin n)) (E_g : Finset (Fin m))
    (hV_deg : ∀ i ∈ V_g, (inc i).card = 2)
    (hV_conn : ∀ i ∈ V_g, ∀ j ∈ V_g, Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j)
    (hE_src : ∀ e ∈ E_g, u e ∈ V_g ∧ v e ∈ V_g)
    (hE_mem : ∀ i ∈ V_g, ∀ e ∈ inc i, e ∈ E_g)
    (S : Finset (Fin n)) (hS_def : ∀ i, i ∈ S ↔ i ∈ V_g ∧ split i)
    (hS_ge : 2 ≤ S.card)
    {j : Fin n} (hj : j ∈ S) {e₁ e₂ : Fin m} (he₁ : e₁ ∈ inc j) (he₂ : e₂ ∈ inc j)
    (hne : e₁ ≠ e₂) : ¬ sameRun inc split e₁ e₂ := by
  classical
  intro hsame
  have hjV : j ∈ V_g := ((hS_def j).mp hj).1
  have he₁E : e₁ ∈ E_g := hE_mem j hjV e₁ he₁
  let R := E_g.filter (fun e => sameRun inc split e₁ e)
  let V₀ := V_g.filter (fun w => ¬ split w ∧ (inc w ∩ R).Nonempty)
  have hR_def : ∀ e, e ∈ R ↔ e ∈ E_g ∧ sameRun inc split e₁ e := fun e => Finset.mem_filter
  have hV₀_def : ∀ w, w ∈ V₀ ↔ w ∈ V_g ∧ ¬ split w ∧ (inc w ∩ R).Nonempty := fun w => Finset.mem_filter
  obtain ⟨_, hV₀_sub, hsum_eq, hcomp⟩ :=
    run_card_and_boundary u v huv inc hinc split V_g E_g hV_deg hE_src hE_mem S hS_def he₁E R hR_def V₀ hV₀_def
  have he₁R : e₁ ∈ R := Finset.mem_filter.mpr ⟨he₁E, .refl _⟩
  have he₂R : e₂ ∈ R := Finset.mem_filter.mpr ⟨hE_mem j hjV e₂ he₂, hsame⟩
  have hbSum_le : (∑ e ∈ R, (S.filter (fun w => e ∈ inc w)).card) ≤ 2 := by omega
  have hj_only : ∀ e ∈ R, ∀ w ∈ S, e ∈ inc w → w = j := by
    intro e heR w hwS hew
    by_contra hwj
    have hge1 : 1 ≤ (S.filter (fun x => e₁ ∈ inc x)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, he₁⟩⟩
    have hge2 : 1 ≤ (S.filter (fun x => e₂ ∈ inc x)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, he₂⟩⟩
    have hge_sum : 3 ≤ ∑ x ∈ R, (S.filter (fun y => x ∈ inc y)).card := by
      by_cases he12 : e = e₁ ∨ e = e₂
      · rcases he12 with rfl | rfl
        · have h2 : 2 ≤ (S.filter (fun y => e ∈ inc y)).card := by
            have hsub : ({j, w} : Finset (Fin n)) ⊆ S.filter (fun y => e ∈ inc y) := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hj, he₁⟩
              · exact Finset.mem_filter.mpr ⟨hwS, hew⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hwj)] at hc
            exact hc
          have hpair : ({e, e₂} : Finset (Fin m)) ⊆ R := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := fun x => (S.filter (fun y => x ∈ inc y)).card) hpair
          rw [Finset.sum_pair hne] at hs
          omega
        · have h2 : 2 ≤ (S.filter (fun y => e ∈ inc y)).card := by
            have hsub : ({j, w} : Finset (Fin n)) ⊆ S.filter (fun y => e ∈ inc y) := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hj, he₂⟩
              · exact Finset.mem_filter.mpr ⟨hwS, hew⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hwj)] at hc
            exact hc
          have hpair : ({e₁, e} : Finset (Fin m)) ⊆ R := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hs := Finset.sum_le_sum_of_subset (f := fun x => (S.filter (fun y => x ∈ inc y)).card) hpair
          rw [Finset.sum_pair hne] at hs
          omega
      · push Not at he12
        have hge3 : 1 ≤ (S.filter (fun y => e ∈ inc y)).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hew⟩⟩
        have htriple : ({e₁, e₂, e} : Finset (Fin m)) ⊆ R := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := fun x => (S.filter (fun y => x ∈ inc y)).card) htriple
        have hnot1 : e₁ ∉ ({e₂, e} : Finset (Fin m)) := by simp [hne, he12.1.symm]
        have hnot2 : e₂ ∉ ({e} : Finset (Fin m)) := by simp [he12.2.symm]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton] at hs
        omega
    omega
  let W : Finset (Fin n) := insert j V₀
  have hW_inc : ∀ w ∈ W, inc w ⊆ R := by
    intro w hw e hew
    simp only [W, Finset.mem_insert] at hw
    rcases hw with hwj | hwV₀
    · have hpair : inc j = {e₁, e₂} := by
        have hsub : ({e₁, e₂} : Finset (Fin m)) ⊆ inc j := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hV_deg j hjV])).symm
      rw [hwj, hpair] at hew
      simp only [Finset.mem_insert, Finset.mem_singleton] at hew
      rcases hew with rfl | rfl <;> assumption
    · exact hV₀_sub w hwV₀ hew
  have hW_end : ∀ e ∈ R, u e ∈ W ∧ v e ∈ W := by
    intro e heR
    have heE := (Finset.mem_filter.mp heR).1
    have huvV := hE_src e heE
    constructor
    · by_cases hsp : split (u e)
      · have hwS : u e ∈ S := (hS_def (u e)).mpr ⟨huvV.1, hsp⟩
        have heq := hj_only e heR (u e) hwS ((hinc (u e) e).mpr (Or.inl rfl))
        rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨huvV.1, hsp, ⟨e, Finset.mem_inter.mpr ⟨(hinc (u e) e).mpr (Or.inl rfl), heR⟩⟩⟩)
    · by_cases hsp : split (v e)
      · have hwS : v e ∈ S := (hS_def (v e)).mpr ⟨huvV.2, hsp⟩
        have heq := hj_only e heR (v e) hwS ((hinc (v e) e).mpr (Or.inr rfl))
        rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨huvV.2, hsp, ⟨e, Finset.mem_inter.mpr ⟨(hinc (v e) e).mpr (Or.inr rfl), heR⟩⟩⟩)
  have hW_step : ∀ p q : Fin n, (∃ e : Fin m, u e = p ∧ v e = q) → (p ∈ W ↔ q ∈ W) := by
    rintro p q ⟨e, rfl, rfl⟩
    constructor
    · intro hp; exact (hW_end e (hW_inc (u e) hp ((hinc (u e) e).mpr (Or.inl rfl)))).2
    · intro hq; exact (hW_end e (hW_inc (v e) hq ((hinc (v e) e).mpr (Or.inr rfl)))).1
  have hVW : ∀ i ∈ V_g, i ∈ W := by
    intro i hi
    have hrel := hV_conn j hjV i hi
    have hprop : ∀ a b, Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) a b → (a ∈ W ↔ b ∈ W) := by
      intro a b hab
      induction hab with
      | rel x y h => exact hW_step x y h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hprop _ _ hrel).mp (Finset.mem_insert_self _ _)
  have hS_er : (S.erase j).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj]; omega)
  obtain ⟨j', hj'⟩ := hS_er
  have hj'ne : j' ≠ j := (Finset.mem_erase.mp hj').1
  have hj'S : j' ∈ S := (Finset.mem_erase.mp hj').2
  have hj'V : j' ∈ V_g := ((hS_def j').mp hj'S).1
  have hj'W := hVW j' hj'V
  simp only [W, Finset.mem_insert] at hj'W
  rcases hj'W with rfl | hj'V₀
  · exact hj'ne rfl
  · exact (Finset.mem_filter.mp hj'V₀).2.1 ((hS_def j').mp hj'S).2

private theorem cycle_split_color {n m : ℕ}
    (u v : Fin m → Fin n) (huv : ∀ e, u e < v e)
    (inc : Fin n → Finset (Fin m))
    (hinc : ∀ i e, e ∈ inc i ↔ u e = i ∨ v e = i)
    (port : Fin n → Fin m → Fin 3)
    (split : Fin n → Prop)
    (V_g : Finset (Fin n)) (E_g : Finset (Fin m))
    (hV_deg : ∀ i ∈ V_g, (inc i).card = 2)
    (hV_conn : ∀ i ∈ V_g, ∀ j ∈ V_g, Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j)
    (hE_src : ∀ e ∈ E_g, u e ∈ V_g ∧ v e ∈ V_g)
    (hE_mem : ∀ i ∈ V_g, ∀ e ∈ inc i, e ∈ E_g)
    (S : Finset (Fin n)) (hS_def : ∀ i, i ∈ S ↔ i ∈ V_g ∧ split i)
    (hS_ge : 2 ≤ S.card)
    (hnot_sp : ∀ i ∈ V_g, ¬ split i → ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i, port i e₁ = port i e₂)
    (h_sp : ∀ i ∈ V_g, split i → ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i, e₁ ≠ e₂ → port i e₁ ≠ port i e₂) :
    ∃ col : Fin m → Fin 3,
      ∀ i ∈ V_g, ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i, port i e₁ = port i e₂ ↔ col e₁ = col e₂ := by
  classical
  let runOf := fun e : Fin m => E_g.filter (fun e' => sameRun inc split e e')
  let Runs := E_g.image runOf
  let runAdj := fun R₁ R₂ : Finset (Fin m) =>
    R₁ ≠ R₂ ∧ ∃ j ∈ S, (inc j ∩ R₁).Nonempty ∧ (inc j ∩ R₂).Nonempty
  have hrun_eq : ∀ e ∈ E_g, ∀ e' ∈ runOf e, runOf e' = runOf e := by
    intro e _ e' he'
    have hsame : sameRun inc split e e' := (Finset.mem_filter.mp he').2
    ext x
    simp only [runOf, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h => .trans _ _ _ hsame h, fun h => .trans _ _ _ (.symm _ _ hsame) h⟩
  have hnbr_le_two : ∀ R ∈ Runs, (Runs.filter (fun R' => runAdj R R')).card ≤ 2 := by
    intro R hR
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hR
    let R := runOf e₀
    let V₀ := V_g.filter (fun w => ¬ split w ∧ (inc w ∩ R).Nonempty)
    have hR_def : ∀ e, e ∈ R ↔ e ∈ E_g ∧ sameRun inc split e₀ e := fun e => Finset.mem_filter
    have hV₀_def : ∀ w, w ∈ V₀ ↔ w ∈ V_g ∧ ¬ split w ∧ (inc w ∩ R).Nonempty := fun w => Finset.mem_filter
    obtain ⟨_, _, hsum_eq, hcomp⟩ :=
      run_card_and_boundary u v huv inc hinc split V_g E_g hV_deg hE_src hE_mem S hS_def he₀ R hR_def V₀ hV₀_def
    have hbSum : (∑ e ∈ R, (S.filter (fun w => e ∈ inc w)).card) ≤ 2 := by omega
    let S_touch := S.filter (fun j => (inc j ∩ R).Nonempty)
    have hS_touch_card : S_touch.card ≤ 2 := by
      calc S_touch.card
          = ∑ _j ∈ S_touch, 1 := by simp
        _ ≤ ∑ j ∈ S_touch, (R.filter (fun e => e ∈ inc j)).card := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨e, he⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).2, (Finset.mem_inter.mp he).1⟩⟩
        _ ≤ ∑ j ∈ S, (R.filter (fun e => e ∈ inc j)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ j ∈ S, ∑ e ∈ R, (if e ∈ inc j then 1 else 0) := by
            apply Finset.sum_congr rfl; intro j _; simp only [Finset.card_filter]
        _ = ∑ e ∈ R, ∑ j ∈ S, (if e ∈ inc j then 1 else 0) := Finset.sum_comm
        _ = ∑ e ∈ R, (S.filter (fun w => e ∈ inc w)).card := by
            apply Finset.sum_congr rfl; intro e _; simp only [Finset.card_filter]
        _ ≤ 2 := hbSum
    let otherRun : Fin n → Finset (Fin m) := fun j =>
      if h : ∃ e ∈ inc j, e ∉ R then runOf h.choose else ∅
    have hsub : Runs.filter (fun R' => runAdj R R') ⊆ S_touch.image otherRun := by
      intro R' hR'
      have hR'mem := (Finset.mem_filter.mp hR').1
      have hadj := (Finset.mem_filter.mp hR').2
      obtain ⟨hne, j, hjS, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hadj
      have he₁inc := (Finset.mem_inter.mp he₁).1
      have he₁R := (Finset.mem_inter.mp he₁).2
      have he₂inc := (Finset.mem_inter.mp he₂).1
      have he₂R' := (Finset.mem_inter.mp he₂).2
      have he₂_notR : e₂ ∉ R := by
        intro he₂R
        obtain ⟨e₀', he₀', hR'eq⟩ := Finset.mem_image.mp hR'mem
        rw [← hR'eq] at he₂R'
        have h1 : runOf e₂ = R := hrun_eq e₀ he₀ e₂ he₂R
        have h2 : runOf e₂ = runOf e₀' := hrun_eq e₀' he₀' e₂ he₂R'
        exact hne (h1.symm.trans (h2.trans hR'eq))
      have hex : ∃ e ∈ inc j, e ∉ R := ⟨e₂, he₂inc, he₂_notR⟩
      have hother : otherRun j = runOf hex.choose := by
        simp only [otherRun, hex, ↓reduceDIte]
      have hchoose_eq : hex.choose = e₂ := by
        have hch_inc : hex.choose ∈ inc j := hex.choose_spec.1
        have hch_notR : hex.choose ∉ R := hex.choose_spec.2
        have hjdeg := hV_deg j ((hS_def j).mp hjS).1
        obtain ⟨a, b, hab, hjpair⟩ := Finset.card_eq_two.mp hjdeg
        have hinc_mem : ∀ x, x ∈ inc j ↔ x = a ∨ x = b := by intro x; rw [hjpair]; simp
        rcases (hinc_mem e₁).mp he₁inc with rfl | rfl
        · rcases (hinc_mem e₂).mp he₂inc with rfl | rfl
          · exact absurd he₁R he₂_notR
          · rcases (hinc_mem hex.choose).mp hch_inc with h | h
            · exact absurd (h ▸ he₁R) hch_notR
            · exact h
        · rcases (hinc_mem e₂).mp he₂inc with rfl | rfl
          · rcases (hinc_mem hex.choose).mp hch_inc with h | h
            · exact h
            · exact absurd (h ▸ he₁R) hch_notR
          · exact absurd he₁R he₂_notR
      rw [hchoose_eq] at hother
      have hR'eq2 : R' = runOf e₂ := by
        obtain ⟨e₀', he₀', hR'eq⟩ := Finset.mem_image.mp hR'mem
        rw [← hR'eq] at he₂R' ⊢
        exact (hrun_eq e₀' he₀' e₂ he₂R').symm
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjS, ⟨e₁, he₁⟩⟩, ?_⟩
      rw [hother, ← hR'eq2]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hS_touch_card)
  have hcol_ind : ∀ k : ℕ, ∀ F : Finset (Finset (Fin m)), F ⊆ Runs → F.card = k →
      ∃ f : Finset (Fin m) → Fin 3, ∀ R₁ ∈ F, ∀ R₂ ∈ F, runAdj R₁ R₂ → f R₁ ≠ f R₂ := by
    intro k
    induction k with
    | zero =>
      intro F _ hF
      have hem : F = ∅ := Finset.card_eq_zero.mp hF
      subst hem
      exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | succ k ih =>
      intro F hFRuns hFcard
      obtain ⟨R, hRF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have hFer : (F.erase R).card = k := by
        have := Finset.card_erase_of_mem hRF
        omega
      obtain ⟨f', hf'⟩ := ih (F.erase R) (Finset.Subset.trans (Finset.erase_subset _ _) hFRuns) hFer
      let nbrs := (Runs.filter (fun R' => runAdj R R')) ∩ F.erase R
      let usedCols := nbrs.image f'
      have hused_le : usedCols.card ≤ 2 :=
        le_trans Finset.card_image_le (le_trans (Finset.card_le_card Finset.inter_subset_left) (hnbr_le_two R (hFRuns hRF)))
      have hc_ex : ∃ c : Fin 3, c ∉ usedCols := by
        have hlt : usedCols.card < Fintype.card (Fin 3) := by simp; omega
        exact Finset.exists_mem_notMem_of_card_lt_card hlt |>.imp fun c hc => hc.2
      obtain ⟨c, hc_not⟩ := hc_ex
      refine ⟨fun X => if X = R then c else f' X, ?_⟩
      intro R₁ hR₁ R₂ hR₂ hadj
      by_cases h1 : R₁ = R
      · subst h1
        have h2 : R₂ ≠ R₁ := hadj.1.symm
        have h2er : R₂ ∈ F.erase R₁ := Finset.mem_erase.mpr ⟨h2, hR₂⟩
        have h2nbr : R₂ ∈ nbrs := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hFRuns hR₂, hadj⟩, h2er⟩
        simp only [↓reduceIte, h2]
        intro heq
        apply hc_not
        rw [heq]
        exact Finset.mem_image_of_mem f' h2nbr
      · by_cases h2 : R₂ = R
        · subst h2
          have hadj' : runAdj R₂ R₁ := ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.1,
            hadj.2.choose_spec.2.2, hadj.2.choose_spec.2.1⟩
          have h1er : R₁ ∈ F.erase R₂ := Finset.mem_erase.mpr ⟨h1, hR₁⟩
          have h1nbr : R₁ ∈ nbrs := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hFRuns hR₁, hadj'⟩, h1er⟩
          simp only [h1, ↓reduceIte]
          intro heq
          apply hc_not
          rw [← heq]
          exact Finset.mem_image_of_mem f' h1nbr
        · simp only [h1, h2, ↓reduceIte]
          exact hf' R₁ (Finset.mem_erase.mpr ⟨h1, hR₁⟩) R₂ (Finset.mem_erase.mpr ⟨h2, hR₂⟩) hadj
  obtain ⟨f, hf⟩ := hcol_ind Runs.card Runs Finset.Subset.rfl rfl
  refine ⟨fun e => f (runOf e), ?_⟩
  intro i hiV e₁ he₁ e₂ he₂
  have he₁E : e₁ ∈ E_g := hE_mem i hiV e₁ he₁
  have he₂E : e₂ ∈ E_g := hE_mem i hiV e₂ he₂
  by_cases hsp : split i
  · by_cases heq12 : e₁ = e₂
    · subst heq12; simp
    · have hpne : port i e₁ ≠ port i e₂ := h_sp i hiV hsp e₁ he₁ e₂ he₂ heq12
      have hiS : i ∈ S := (hS_def i).mpr ⟨hiV, hsp⟩
      have hdiff_same : ¬ sameRun inc split e₁ e₂ :=
        split_edges_diff_run u v huv inc hinc split V_g E_g hV_deg hV_conn hE_src hE_mem S hS_def hS_ge hiS he₁ he₂ heq12
      have hdiff_run : runOf e₁ ≠ runOf e₂ := by
        intro heq
        apply hdiff_same
        have hmem : e₂ ∈ runOf e₂ := Finset.mem_filter.mpr ⟨he₂E, .refl _⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hadj : runAdj (runOf e₁) (runOf e₂) :=
        ⟨hdiff_run, i, hiS,
          ⟨e₁, Finset.mem_inter.mpr ⟨he₁, Finset.mem_filter.mpr ⟨he₁E, .refl _⟩⟩⟩,
          ⟨e₂, Finset.mem_inter.mpr ⟨he₂, Finset.mem_filter.mpr ⟨he₂E, .refl _⟩⟩⟩⟩
      have hcne : f (runOf e₁) ≠ f (runOf e₂) :=
        hf (runOf e₁) (Finset.mem_image_of_mem _ he₁E) (runOf e₂) (Finset.mem_image_of_mem _ he₂E) hadj
      exact ⟨fun h => absurd h hpne, fun h => absurd h hcne⟩
  · have hpeq : port i e₁ = port i e₂ := hnot_sp i hiV hsp e₁ he₁ e₂ he₂
    have hsame : sameRun inc split e₁ e₂ := by
      by_cases heq12 : e₁ = e₂
      · subst heq12; exact .refl _
      · exact .rel e₁ e₂ ⟨heq12, i, hsp, he₁, he₂⟩
    have hrun_eq' : runOf e₁ = runOf e₂ := by
      ext x
      simp only [runOf, Finset.mem_filter]
      exact and_congr_right fun _ => ⟨fun h => .trans _ _ _ (.symm _ _ hsame) h, fun h => .trans _ _ _ hsame h⟩
    simp [hpeq, hrun_eq']

end GraphColoring

section MainProof

private theorem main (n m : Nat)
    (u v : Fin m → Fin n) (s t : Fin m → Fin 3) (tag : Fin n → Fin n)
    (huv : ∀ e, u e < v e)
    (htag : ∀ i j : Fin n, tag i = tag j ↔
      Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j)
    (hdeg_raw : ∀ i : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun e => u e = i ∨ v e = i)).card ≤ 2) :
    let V := Fin n
    let E := Fin m
    let Q := Fin 3
    let U := (Finset.univ : Finset V)
    let I := (Finset.univ : Finset E)
    let inc := fun (i : V) => I.filter (fun e => u e = i ∨ v e = i)
    let port := fun (i : V) (e : E) => if i = u e then s e else t e
    let split := fun (i : V) => ((inc i).image (port i)).card = 2
    let bad := (U.image tag).filter (fun g =>
      (∀ i : V, tag i = g → (inc i).card = 2) ∧
      (U.filter (fun i => tag i = g ∧ split i)).card = 1)
    let used := I.filter (fun e => tag (u e) ∈ bad)
    let price := if bad.Nonempty then used.card - 1 else 1
    let feasible := fun (x : E → Bool) => ∃ c : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ t e → c (u e) (s e) ≠ c (v e) j
    (∀ x : E → Bool, feasible x ↔ ∀ g ∈ bad,
      ∃ e : E, tag (u e) = g ∧ x e = true) ∧
    (∃ C : Circuit, Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = price ∧ ∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) ∧
    ∀ C : Circuit, FanInTwo C →
      (∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) → price ≤ C.size := by
  intro V E Q U I inc port split bad used price feasible
  have hdeg : ∀ i : Fin n, (inc i).card ≤ 2 := fun i => by convert hdeg_raw i
  have hinc_iff : ∀ (i : Fin n) (e : Fin m), e ∈ inc i ↔ u e = i ∨ v e = i := by
    intro i e
    simp [inc, I]
  have htag_edge : ∀ e : Fin m, tag (u e) = tag (v e) := by
    intro e
    exact (htag (u e) (v e)).mpr (.rel _ _ ⟨e, rfl, rfl⟩)
  have htag_inc : ∀ {i : Fin n} {e : Fin m}, e ∈ inc i → tag (u e) = tag i := by
    intro i e he
    rcases (hinc_iff i e).mp he with rfl | rfl
    · rfl
    · exact htag_edge e
  have hport_u : ∀ e : Fin m, port (u e) e = s e := fun e => by simp [port]
  have hport_v : ∀ e : Fin m, port (v e) e = t e := fun e => by
    have hne : v e ≠ u e := (ne_of_lt (huv e)).symm
    simp [port, hne]
  have hfeas_iff_col : ∀ x : Fin m → Bool,
      feasible x ↔ ∃ col : Fin m → Fin 3,
        ∀ i : Fin n, ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i,
          x e₁ = false → x e₂ = false → (port i e₁ = port i e₂ ↔ col e₁ = col e₂) := by
    intro x
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun e => c (u e) (s e), ?_⟩
      intro i e₁ he₁ e₂ he₂ hx₁ hx₂
      have hc' : ∀ e, x e = false → c (u e) (s e) = c (v e) (t e) := fun e hx =>
        (perm_iff_eq (c (v e)) (c (u e) (s e)) (t e)).mp (hc e hx)
      have h1 : c i (port i e₁) = c (u e₁) (s e₁) := by
        rcases (hinc_iff i e₁).mp he₁ with rfl | rfl
        · rw [hport_u]
        · rw [hport_v, ← hc' e₁ hx₁]
      have h2 : c i (port i e₂) = c (u e₂) (s e₂) := by
        rcases (hinc_iff i e₂).mp he₂ with rfl | rfl
        · rw [hport_u]
        · rw [hport_v, ← hc' e₂ hx₂]
      dsimp only
      rw [← h1, ← h2]
      exact (c i).injective.eq_iff.symm
    · rintro ⟨col, hcol⟩
      have hper : ∀ i : Fin n, ∃ π : Equiv.Perm (Fin 3),
          ∀ e ∈ (inc i).filter (fun e => x e = false), π (port i e) = col e := by
        intro i
        apply exists_perm_of_at_most_two ((inc i).filter (fun e => x e = false))
          (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (hdeg i))
          (port i) col
        intro e₁ he₁ e₂ he₂
        have h1 := Finset.mem_filter.mp he₁
        have h2 := Finset.mem_filter.mp he₂
        exact hcol i e₁ h1.1 e₂ h2.1 h1.2 h2.2
      choose c hc using hper
      refine ⟨c, fun e hx => ?_⟩
      apply (perm_iff_eq (c (v e)) (c (u e) (s e)) (t e)).mpr
      have hu : c (u e) (s e) = col e := by
        rw [← hport_u e]
        exact hc (u e) e (Finset.mem_filter.mpr ⟨(hinc_iff (u e) e).mpr (Or.inl rfl), hx⟩)
      have hv : c (v e) (t e) = col e := by
        rw [← hport_v e]
        exact hc (v e) e (Finset.mem_filter.mpr ⟨(hinc_iff (v e) e).mpr (Or.inr rfl), hx⟩)
      exact hu.trans hv.symm
  have hpart1 : ∀ x : Fin m → Bool, feasible x ↔ ∀ g ∈ bad, ∃ e : Fin m, tag (u e) = g ∧ x e = true := by
    intro x
    constructor
    · intro hfeas g hg
      obtain ⟨col, hcol⟩ := (hfeas_iff_col x).mp hfeas
      by_contra hno
      push Not at hno
      have hall_false : ∀ e : Fin m, tag (u e) = g → x e = false := by
        intro e he
        cases hx : x e
        · rfl
        · exact False.elim (hno e he hx)
      have hbadf := Finset.mem_filter.mp hg
      have hdeg_g : ∀ i : Fin n, tag i = g → (inc i).card = 2 := hbadf.2.1
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hbadf.2.2
      have hi₀_mem : i₀ ∈ U.filter (fun i => tag i = g ∧ split i) := by
        rw [hi₀_eq]; simp
      have hi₀_prop := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_deg : (inc i₀).card = 2 := hdeg_g i₀ hi₀_prop.1
      obtain ⟨e₁, e₂, he₁₂, hinc₀⟩ := Finset.card_eq_two.mp hi₀_deg
      have he₁_inc : e₁ ∈ inc i₀ := by rw [hinc₀]; simp
      have he₂_inc : e₂ ∈ inc i₀ := by rw [hinc₀]; simp
      have hpe₁₂ : port i₀ e₁ ≠ port i₀ e₂ :=
        split_of_card_two (inc i₀) hi₀_deg (port i₀) hi₀_prop.2 he₁_inc he₂_inc he₁₂
      have he₁_tag : tag (u e₁) = g := (htag_inc he₁_inc).trans hi₀_prop.1
      have he₂_tag : tag (u e₂) = g := (htag_inc he₂_inc).trans hi₀_prop.1
      have hce₁₂ : col e₁ ≠ col e₂ := by
        intro hceq
        apply hpe₁₂
        exact (hcol i₀ e₁ he₁_inc e₂ he₂_inc (hall_false e₁ he₁_tag) (hall_false e₂ he₂_tag)).mpr hceq
      let V_g := U.filter (fun i => tag i = g)
      let A := I.filter (fun e => tag (u e) = g ∧ col e = col e₁)
      have hcard_inter : ∀ i : Fin n, (A ∩ inc i).card = ∑ e ∈ A, (if e ∈ inc i then 1 else 0) := by
        intro i
        have h1 : A ∩ inc i = A.filter (fun e => e ∈ inc i) := by
          ext e; simp [Finset.mem_inter]
        rw [h1, Finset.card_filter]
      have hdouble1 : ∑ i ∈ V_g, (A ∩ inc i).card = 2 * A.card := by
        calc ∑ i ∈ V_g, (A ∩ inc i).card
            = ∑ i ∈ V_g, ∑ e ∈ A, (if e ∈ inc i then 1 else 0) := by
              apply Finset.sum_congr rfl; intro i _; exact hcard_inter i
          _ = ∑ e ∈ A, ∑ i ∈ V_g, (if e ∈ inc i then 1 else 0) := Finset.sum_comm
          _ = ∑ e ∈ A, (V_g.filter (fun i => e ∈ inc i)).card := by
              apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
          _ = ∑ _e ∈ A, 2 := by
              apply Finset.sum_congr rfl
              intro e he
              have het : tag (u e) = g := (Finset.mem_filter.mp he).2.1
              have hvt : tag (v e) = g := (htag_edge e).symm.trans het
              have hsub : V_g.filter (fun i => e ∈ inc i) = {u e, v e} := by
                ext i
                simp only [V_g, U, Finset.mem_filter, Finset.mem_univ, true_and, hinc_iff i e,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
                · rintro (rfl | rfl)
                  · exact ⟨het, Or.inl rfl⟩
                  · exact ⟨hvt, Or.inr rfl⟩
              rw [hsub, Finset.card_pair (ne_of_lt (huv e))]
          _ = 2 * A.card := by simp [Nat.mul_comm]
      have hdouble2 : (∑ i ∈ V_g, (A ∩ inc i).card) % 2 = 1 := by
        have hi₀V : i₀ ∈ V_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_prop.1⟩
        rw [← Finset.add_sum_erase V_g (fun i => (A ∩ inc i).card) hi₀V]
        have hhead : (A ∩ inc i₀).card = 1 := by
          have he₁A : e₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_tag, rfl⟩
          have he₂nA : e₂ ∉ A := by
            intro h; exact hce₁₂ (Finset.mem_filter.mp h).2.2.symm
          have heq_int : A ∩ inc i₀ = {e₁} := by
            ext e
            simp only [Finset.mem_inter, hinc₀, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hA, rfl | rfl⟩
              · rfl
              · exact False.elim (he₂nA hA)
            · rintro rfl
              exact ⟨he₁A, Or.inl rfl⟩
          rw [heq_int, Finset.card_singleton]
        have htail : (∑ i ∈ V_g.erase i₀, (A ∩ inc i).card) % 2 = 0 := by
          have heven : ∀ i ∈ V_g.erase i₀, (A ∩ inc i).card % 2 = 0 := by
            intro i hi
            have hnei : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hi_tag : tag i = g := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            have hi_ns : ¬ split i := by
              intro hsp
              have hmem : i ∈ U.filter (fun j => tag j = g ∧ split j) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_tag, hsp⟩
              rw [hi₀_eq, Finset.mem_singleton] at hmem
              exact hnei hmem
            have hi_deg : (inc i).card = 2 := hdeg_g i hi_tag
            obtain ⟨a, b, hab, hinci⟩ := Finset.card_eq_two.mp hi_deg
            have ha_inc : a ∈ inc i := by rw [hinci]; simp
            have hb_inc : b ∈ inc i := by rw [hinci]; simp
            have hpa_pb : port i a = port i b :=
              eq_of_card_two_not_split (inc i) hi_deg (port i) hi_ns ha_inc hb_inc
            have ha_tag : tag (u a) = g := (htag_inc ha_inc).trans hi_tag
            have hb_tag : tag (u b) = g := (htag_inc hb_inc).trans hi_tag
            have hcab : col a = col b :=
              (hcol i a ha_inc b hb_inc (hall_false a ha_tag) (hall_false b hb_tag)).mp hpa_pb
            by_cases haA : a ∈ A
            · have hbA : b ∈ A := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hb_tag, hcab.symm.trans (Finset.mem_filter.mp haA).2.2⟩
              have heq_int : A ∩ inc i = {a, b} := by
                ext e
                simp only [Finset.mem_inter, hinci, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
                · rintro (rfl | rfl) <;> [exact ⟨haA, Or.inl rfl⟩; exact ⟨hbA, Or.inr rfl⟩]
              rw [heq_int, Finset.card_pair hab]
            · have hbA : b ∉ A := by
                intro hb
                apply haA
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ha_tag, hcab.trans (Finset.mem_filter.mp hb).2.2⟩
              have heq_int : A ∩ inc i = ∅ := by
                ext e
                simp only [Finset.mem_inter, hinci, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false]
                rintro ⟨hA, rfl | rfl⟩
                · exact haA hA
                · exact hbA hA
              rw [heq_int, Finset.card_empty]
          rw [Finset.sum_nat_mod]
          have h0 : ∑ i ∈ V_g.erase i₀, (A ∩ inc i).card % 2 = 0 :=
            Finset.sum_eq_zero heven
          rw [h0]
        omega
      omega
    · intro hgood
      apply (hfeas_iff_col x).mpr
      have hcomp_col : ∀ g : Fin n, ∃ col_g : Fin m → Fin 3,
          ∀ i : Fin n, tag i = g → ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i,
            x e₁ = false → x e₂ = false → (port i e₁ = port i e₂ ↔ col_g e₁ = col_g e₂) := by
        intro g
        let V_g := U.filter (fun i => tag i = g)
        let E_g := I.filter (fun e => tag (u e) = g)
        let A_g := E_g.filter (fun e => x e = false)
        have hV_conn : ∀ i ∈ V_g, ∀ j ∈ V_g,
            Relation.EqvGen (fun p q => ∃ e : Fin m, u e = p ∧ v e = q) i j := by
          intro i hi j hj
          apply (htag i j).mp
          exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
        have hE_src : ∀ e ∈ E_g, u e ∈ V_g ∧ v e ∈ V_g := by
          intro e he
          have het : tag (u e) = g := (Finset.mem_filter.mp he).2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, het⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htag_edge e).symm.trans het⟩⟩
        have hE_mem : ∀ i ∈ V_g, ∀ e ∈ inc i, e ∈ E_g := by
          intro i hi e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htag_inc he).trans (Finset.mem_filter.mp hi).2⟩
        by_cases hnotfull : (∃ i ∈ V_g, (inc i).card < 2) ∨ (∃ e ∈ E_g, e ∉ A_g)
        · obtain ⟨col_g, hcol_g⟩ := acyclic_color u v huv inc hinc_iff hdeg port V_g E_g hV_conn hE_src
            A_g (Finset.filter_subset _ _) hnotfull A_g.card A_g Finset.Subset.rfl rfl
          refine ⟨col_g, fun i hi e₁ he₁ e₂ he₂ hx₁ hx₂ => ?_⟩
          have hiV : i ∈ V_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have he₁A : e₁ ∈ A_g := Finset.mem_filter.mpr ⟨hE_mem i hiV e₁ he₁, hx₁⟩
          have he₂A : e₂ ∈ A_g := Finset.mem_filter.mpr ⟨hE_mem i hiV e₂ he₂, hx₂⟩
          exact hcol_g i hiV e₁ (Finset.mem_inter.mpr ⟨he₁, he₁A⟩) e₂ (Finset.mem_inter.mpr ⟨he₂, he₂A⟩)
        · push Not at hnotfull
          have hV_deg : ∀ i ∈ V_g, (inc i).card = 2 := fun i hi => by
            have := hdeg i
            have := hnotfull.1 i hi
            omega
          by_cases hVg_ne : V_g.Nonempty
          · have hg_img : g ∈ U.image tag := by
              obtain ⟨i, hi⟩ := hVg_ne
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            have hg_not_bad : g ∉ bad := by
              intro hgb
              obtain ⟨e, het, hxt⟩ := hgood g hgb
              have heE : e ∈ E_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, het⟩
              have heA := hnotfull.2 e heE
              have hxf : x e = false := (Finset.mem_filter.mp heA).2
              rw [hxt] at hxf
              contradiction
            let S := U.filter (fun i => tag i = g ∧ split i)
            have hS_ne1 : S.card ≠ 1 := by
              intro hc1
              apply hg_not_bad
              exact Finset.mem_filter.mpr ⟨hg_img, fun i hi => hV_deg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), hc1⟩
            rcases Nat.lt_or_gt_of_ne hS_ne1 with hS0 | hS2
            · have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
              refine ⟨fun _ => 0, fun i hi e₁ he₁ e₂ he₂ _ _ => ?_⟩
              have hiV : i ∈ V_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
              have hns : ¬ split i := by
                intro hsp
                have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hsp⟩
                rw [hS_emp] at hm
                exact Finset.notMem_empty _ hm
              have hpeq := eq_of_card_two_not_split (inc i) (hV_deg i hiV) (port i) hns he₁ he₂
              simp [hpeq]
            · have hS_def : ∀ i, i ∈ S ↔ i ∈ V_g ∧ split i := by
                intro i; simp [S, V_g, and_assoc]
              have hnot_sp : ∀ i ∈ V_g, ¬ split i → ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i, port i e₁ = port i e₂ :=
                fun i hi hns e₁ he₁ e₂ he₂ => eq_of_card_two_not_split (inc i) (hV_deg i hi) (port i) hns he₁ he₂
              have h_sp : ∀ i ∈ V_g, split i → ∀ e₁ ∈ inc i, ∀ e₂ ∈ inc i, e₁ ≠ e₂ → port i e₁ ≠ port i e₂ :=
                fun i hi hsp e₁ he₁ e₂ he₂ hne => split_of_card_two (inc i) (hV_deg i hi) (port i) hsp he₁ he₂ hne
              obtain ⟨col_g, hcol_g⟩ := cycle_split_color u v huv inc hinc_iff port split V_g E_g
                hV_deg hV_conn hE_src hE_mem S hS_def hS2 hnot_sp h_sp
              refine ⟨col_g, fun i hi e₁ he₁ e₂ he₂ _ _ => ?_⟩
              exact hcol_g i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) e₁ he₁ e₂ he₂
          · refine ⟨fun _ => 0, fun i hi => ?_⟩
            exact False.elim (hVg_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      choose col_of hcol_of using hcomp_col
      refine ⟨fun e => col_of (tag (u e)) e, fun i e₁ he₁ e₂ he₂ hx₁ hx₂ => ?_⟩
      have h1 : tag (u e₁) = tag i := htag_inc he₁
      have h2 : tag (u e₂) = tag i := htag_inc he₂
      dsimp only
      rw [h1, h2]
      exact hcol_of (tag i) i rfl e₁ he₁ e₂ he₂ hx₁ hx₂
  have hbad_nonempty_used : ∀ g ∈ bad, 2 ≤ (I.filter (fun e => tag (u e) = g)).card := by
    intro g hg
    have hg_img := (Finset.mem_filter.mp hg).1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg_img
    have hdeg2 : (inc i).card = 2 := (Finset.mem_filter.mp hg).2.1 i rfl
    have hsub : inc i ⊆ I.filter (fun e => tag (u e) = tag i) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag_inc he⟩
    exact hdeg2 ▸ Finset.card_le_card hsub
  have hpart2 : ∃ C : Circuit, Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = price ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ feasible x := by
    by_cases hbad : bad.Nonempty
    · let edgesOf : Fin n → List ℕ := fun g =>
        (I.filter (fun e => tag (u e) = g)).toList.map Fin.val
      let badList : List (Fin n) := bad.toList
      have hbadList_ne : badList ≠ [] := by
        intro h
        have := Finset.toList_eq_nil.mp h
        exact absurd (this ▸ hbad) Finset.not_nonempty_empty
      have hedgesOf_ne : ∀ g ∈ badList, edgesOf g ≠ [] := by
        intro g hg heq
        have hlen := congrArg List.length heq
        simp only [edgesOf, List.length_map, List.length_nil, Finset.length_toList] at hlen
        have h2 := hbad_nonempty_used g (Finset.mem_toList.mp hg)
        omega
      have hedgesOf_lt : ∀ g ∈ badList, ∀ w ∈ edgesOf g, w < m := by
        intro g _ w hw
        simp only [edgesOf, List.mem_map] at hw
        obtain ⟨e, _, rfl⟩ := hw
        exact e.isLt
      let ors := buildOrs edgesOf badList m
      let andC := combineList GateOp.and ors.2 (m + ors.1.length)
      let C : Circuit := ⟨ors.1 ++ andC.1, andC.2⟩
      refine ⟨C, ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp only [C, List.mem_append] at hg
        rcases hg with hg1 | hg2
        · exact buildOrs_mono edgesOf badList m g hg1
        · exact combineList_mono GateOp.and (Or.inl rfl) ors.2 (m + ors.1.length) g hg2
      · change ClosedFrom m (ors.1 ++ andC.1)
        apply closedFrom_append
        · exact buildOrs_closed edgesOf badList m hedgesOf_lt
        · exact combineList_closed GateOp.and ors.2 (m + ors.1.length)
            (buildOrs_outs_lt edgesOf badList m hedgesOf_ne hedgesOf_lt)
      · have hprice : price = used.card - 1 := by simp only [price, hbad, ↓reduceIte]
        rw [hprice]
        dsimp only [C, Circuit.size]
        rw [List.length_append, buildOrs_length, combineList_length, buildOrs_out_length]
        have hpos_all : ∀ x ∈ badList.map (fun g => (edgesOf g).length), 1 ≤ x := by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨g, hg, rfl⟩ := hx
          exact Nat.pos_of_ne_zero (List.length_eq_zero_iff.not.mpr (hedgesOf_ne g hg))
        have hne_map : badList.map (fun g => (edgesOf g).length) ≠ [] := by
          intro h
          exact hbadList_ne (List.map_eq_nil_iff.mp h)
        have hsum_edges := sum_sub_one_add (badList.map (fun g => (edgesOf g).length)) hne_map hpos_all
        simp only [List.map_map, Function.comp_def, List.length_map] at hsum_edges
        rw [hsum_edges]
        have hlen_used : (badList.map (fun g => (edgesOf g).length)).sum = used.card := by
          have h1 : (badList.map (fun g => (edgesOf g).length)).sum =
              ∑ g ∈ bad, (I.filter (fun e => tag (u e) = g)).card := by
            have heq_list : badList.map (fun g => (edgesOf g).length) =
                bad.toList.map (fun g => (I.filter (fun e => tag (u e) = g)).card) := by
              congr 1; funext g; simp [edgesOf]
            rw [heq_list, Finset.sum_eq_multiset_sum]
            have hcoe : ((bad.toList.map (fun g => (I.filter (fun e => tag (u e) = g)).card) : List ℕ) : Multiset ℕ).sum =
                (Multiset.map (fun g => (I.filter (fun e => tag (u e) = g)).card) (bad.toList : Multiset (Fin n))).sum :=
              congrArg Multiset.sum (Multiset.map_coe _ _)
            rw [← Multiset.sum_coe]
            rw [hcoe, Finset.coe_toList]
          rw [h1]
          have hpart : used = bad.biUnion (fun g => I.filter (fun e => tag (u e) = g)) := by
            ext e
            simp only [used, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun h => ⟨tag (u e), h, rfl⟩, fun ⟨g, hg, he⟩ => he ▸ hg⟩
          rw [hpart, Finset.card_biUnion]
          intro g₁ _ g₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hlen_used]
      · intro x
        rw [hpart1 x]
        change (wiresFrom (ors.1 ++ andC.1) (List.ofFn x)).getD andC.2 false = true ↔ _
        rw [wiresFrom_append]
        have hlen_ors : (wiresFrom ors.1 (List.ofFn x)).length = m + ors.1.length := by
          rw [wiresFrom_length, List.length_ofFn]
        have houts_lt : ∀ w ∈ ors.2, w < (wiresFrom ors.1 (List.ofFn x)).length := by
          rw [hlen_ors]
          exact buildOrs_outs_lt edgesOf badList m hedgesOf_ne hedgesOf_lt
        have hors_ne : ors.2 ≠ [] := by
          intro h
          have hlen := congrArg List.length h
          rw [buildOrs_out_length] at hlen
          exact hbadList_ne (List.length_eq_zero_iff.mp hlen)
        have h_and := combineList_eval_and ors.2 (wiresFrom ors.1 (List.ofFn x)) hors_ne houts_lt
        rw [hlen_ors] at h_and
        change (wiresFrom andC.1 (wiresFrom ors.1 (List.ofFn x))).getD andC.2 false = true ↔ _
        rw [h_and]
        have h_all := buildOrs_eval_all edgesOf badList (List.ofFn x) hedgesOf_ne
          (by simpa [List.length_ofFn] using hedgesOf_lt)
        simp only [List.length_ofFn] at h_all
        rw [h_all]
        simp only [List.all_eq_true, List.any_eq_true, badList, Finset.mem_toList, edgesOf, List.mem_map]
        constructor
        · intro h g hg
          obtain ⟨w, ⟨e, he, rfl⟩, hw⟩ := h g hg
          refine ⟨e, (Finset.mem_filter.mp he).2, ?_⟩
          simpa [List.getD_eq_getElem?, List.getElem?_ofFn] using hw
        · intro h g hg
          obtain ⟨e, he_tag, he_x⟩ := h g hg
          refine ⟨e.val, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_tag⟩, rfl⟩, ?_⟩
          simpa [List.getD_eq_getElem?, List.getElem?_ofFn] using he_x
    · have hprice : price = 1 := by simp only [price, hbad, ↓reduceIte]
      rw [hprice]
      let C : Circuit := ⟨[⟨GateOp.and, []⟩], m⟩
      refine ⟨C, ?_, ?_, rfl, ?_⟩
      · intro g hg
        simp only [C, List.mem_singleton] at hg
        subst hg
        simp
      · intro i w hw
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        simp only [C, List.get_eq_getElem, hi0, List.getElem_cons_zero, List.not_mem_nil] at hw
      · intro x
        rw [hpart1 x]
        have heval : C.eval (List.ofFn x) = true := by
          simp [C, Circuit.eval, Circuit.wires, GateOp.eval]
        simp only [heval, true_iff]
        intro g hg
        exact False.elim (hbad ⟨g, hg⟩)
  have hpart3 : ∀ C : Circuit, FanInTwo C →
      (∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ feasible x) → price ≤ C.size := by
    intro C hfan hev
    by_cases hbad : bad.Nonempty
    · have hprice : price = used.card - 1 := by simp only [price, hbad, ↓reduceIte]
      rw [hprice]
      let f : (Fin m → Bool) → Bool := fun x => C.eval (List.ofFn x)
      have hdep : ∀ e₀ ∈ used, ∃ x : Fin m → Bool, f (Function.update x e₀ (!x e₀)) ≠ f x := by
        intro e₀ he₀
        let g₀ := tag (u e₀)
        have hg₀ : g₀ ∈ bad := (Finset.mem_filter.mp he₀).2
        let y₀ : Fin m → Bool := fun e => if tag (u e) = g₀ then false else true
        have hy₀_not : ¬ feasible y₀ := by
          rw [hpart1]
          intro h
          obtain ⟨e, he_tag, he_true⟩ := h g₀ hg₀
          dsimp [y₀] at he_true
          simp only [he_tag, ↓reduceIte] at he_true
          contradiction
        have hy₁_yes : feasible (Function.update y₀ e₀ (!y₀ e₀)) := by
          rw [hpart1]
          intro g hg
          by_cases hgg₀ : g = g₀
          · subst hgg₀
            refine ⟨e₀, rfl, ?_⟩
            simp [Function.update_self, y₀, g₀]
          · obtain ⟨e, he_tag⟩ : ∃ e : Fin m, tag (u e) = g := by
              have h2 := hbad_nonempty_used g hg
              obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun e => tag (u e) = g)).card)
              exact ⟨e, (Finset.mem_filter.mp he).2⟩
            have hne : e ≠ e₀ := fun heq => hgg₀ (he_tag.symm.trans (heq ▸ rfl))
            refine ⟨e, he_tag, ?_⟩
            rw [Function.update_of_ne hne]
            dsimp [y₀]
            simp only [show tag (u e) ≠ g₀ from he_tag ▸ hgg₀, ↓reduceIte]
        have hf0 : f y₀ = false := by
          cases h : f y₀
          · rfl
          · exact False.elim (hy₀_not ((hev y₀).mp h))
        have hf1 : f (Function.update y₀ e₀ (!y₀ e₀)) = true := (hev _).mpr hy₁_yes
        refine ⟨y₀, ?_⟩
        rw [hf0, hf1]
        decide
      have hlow := subset_support_lower m used f hdep C hfan (fun _ => rfl)
      omega
    · have hprice : price = 1 := by simp only [price, hbad, ↓reduceIte]
      rw [hprice]
      by_contra hlt
      have hsz0 : C.gates = [] := List.length_eq_zero_iff.mp (by
        change ¬ (1 ≤ C.gates.length) at hlt
        omega)
      let x₀ : Fin m → Bool := fun _ => false
      have hfeas0 : feasible x₀ := by
        rw [hpart1]
        intro g hg
        exact False.elim (hbad ⟨g, hg⟩)
      have heval0 : C.eval (List.ofFn x₀) = true := (hev x₀).mpr hfeas0
      have hget0 : (List.ofFn x₀).getD C.output false = false := by
        by_cases ho : C.output < m
        · simp [x₀, ho]
        · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [Circuit.eval, Circuit.wires, hsz0, List.foldl_nil] at heval0
      rw [hget0] at heval0
      contradiction
  exact ⟨hpart1, hpart2, hpart3⟩

end MainProof

end PEqualNP.Outside.L_lib_3142_aux

theorem PEqualNP.Outside.L_lib_3142 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := Fin 3
  let U := (Finset.univ : Finset V)
  let I := (Finset.univ : Finset E)
  ∀ (u v : E → V) (s t : E → Q) (tag : V → V),
    (∀ e, u e < v e) → Function.Injective (fun e : E => (u e, v e)) →
    let inc := fun (i : V) => I.filter (fun e => u e = i ∨ v e = i)
    (∀ i, (inc i).card ≤ 2) →
    (∀ i j : V, tag i = tag j ↔
      Relation.EqvGen (fun p q => ∃ e : E, u e = p ∧ v e = q) i j) →
    let port := fun (i : V) (e : E) => if i = u e then s e else t e
    let split := fun (i : V) => ((inc i).image (port i)).card = 2
    let bad := (U.image tag).filter (fun g =>
      (∀ i : V, tag i = g → (inc i).card = 2) ∧
      (U.filter (fun i => tag i = g ∧ split i)).card = 1)
    let used := I.filter (fun e => tag (u e) ∈ bad)
    let price := if bad.Nonempty then used.card - 1 else 1
    let feasible := fun (x : E → Bool) => ∃ c : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ t e → c (u e) (s e) ≠ c (v e) j
    (∀ x : E → Bool, feasible x ↔ ∀ g ∈ bad,
      ∃ e : E, tag (u e) = g ∧ x e = true) ∧
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size = price ∧ ∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) → price ≤ C.size) := by
  intro n m V E Q U I u v s t tag huv hinj inc hdeg htag port split bad used price feasible
  dsimp only [V, E, Q, U, I, inc, port, split, bad, used, price, feasible] at hdeg ⊢
  convert PEqualNP.Outside.L_lib_3142_aux.main n m u v s t tag huv htag (by convert hdeg)
