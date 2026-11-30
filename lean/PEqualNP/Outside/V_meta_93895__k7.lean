import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_93895__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h

private def f (x : Fin 7 → Bool) : Bool :=
  (113437880957926820494637840179689641815 : ℕ).testBit (tableIndex x)

private def witness : Circuit :=
  ⟨[⟨.and, [3,4]⟩, ⟨.and, [5,6]⟩, ⟨.and, [7,8]⟩, ⟨.or, [1,2]⟩,
    ⟨.or, [9,10]⟩, ⟨.and, [0,11]⟩, ⟨.not, [12]⟩], 13⟩

private theorem upper : HasCircuitSize 7 f 7 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

private theorem depends (i : Fin 7) : ∃ x : Fin 7 → Bool,
    f (Function.update x i (!x i)) ≠ f x := by
  let mask : Fin 7 → ℕ := ![2,1,1,113,105,89,57]
  refine ⟨fun j => (mask i).testBit j.val, ?_⟩
  revert i
  decide +kernel

private def reads (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

private def trim (g : Gate) : Gate := ⟨g.op, reads g⟩

private theorem trim_eval (g : Gate) (w : List Bool) :
    (trim g).op.eval ((trim g).inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  obtain ⟨op, l⟩ := g
  cases op <;> try rfl
  cases l <;> rfl

private theorem trim_wires (gs : List Gate) (w : List Bool) :
    (⟨gs.map trim, 0⟩ : Circuit).wires w = (⟨gs, 0⟩ : Circuit).wires w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, Circuit.wires, List.foldl_cons, trim_eval]
    exact ih _

private def cost (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

private theorem reads_bound (g : Gate) (h : g.inputs.length ≤ 2) :
    (trim g).inputs.length ≤ cost g + 1 := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [trim, reads, cost, List.length_take]

private theorem count_step {n : ℕ} (t k : ℕ) (L : List (Finset (Fin n))) (g : Gate)
    (hg : g.inputs.length ≤ k + 1) (h : Cnt t L) :
    Cnt (t + k) (L ++ [gateSupp L g]) := by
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
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + (k + 1) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have h1 := h (W.erase L.length ∪ g.inputs.toFinset)
    have h2 := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    exact (h W).trans (by omega)

private theorem count_all {n : ℕ} (gs : List Gate) (t : ℕ) (L : List (Finset (Fin n)))
    (hf : ∀ g ∈ gs, g.inputs.length ≤ 2) (h : Cnt t L) :
    Cnt (t + (gs.map cost).sum) (suppsFrom (gs.map trim) L) := by
  induction gs generalizing t L with
  | nil => simpa [suppsFrom] using h
  | cons g gs ih =>
    simpa only [List.map_cons, List.sum_cons, suppsFrom, List.foldl_cons, Nat.add_assoc] using
      ih (t + cost g) (L ++ [gateSupp L (trim g)])
        (fun a ha => hf a (List.mem_cons_of_mem _ ha))
        (count_step t (cost g) L (trim g) (reads_bound g (hf g List.mem_cons_self)) h)

private theorem cost_le (gs : List Gate) : (gs.map cost).sum ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg : cost g ≤ 1 := by cases h : g.op <;> simp [cost, h]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem cost_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    (gs.map cost).sum < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases hg : g.op = .not
    · have := cost_le gs
      simp [cost, hg]; omega
    · have hh : ∃ a ∈ gs, a.op = .not := by
        obtain ⟨a, ha, ho⟩ := h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (hg ho).elim
        · exact ⟨a, ha, ho⟩
      have hlt := ih hh
      have hc := cost_le [g]
      simp at hc
      omega

private theorem needs_not (C : Circuit) (hf : FanInTwo C)
    (he : ∀ x, C.eval (List.ofFn x) = f x) : ∃ g ∈ C.gates, g.op = .not := by
  by_contra hn
  have hmono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hgop := (hf g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgop
    rcases hgop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  let a : Fin 7 → Bool := fun _ => false
  let b : Fin 7 → Bool := fun _ => true
  have hab : LeL (List.ofFn a) (List.ofFn b) := by
    intro i hi
    by_cases h : i < 7
    · have hl : i < (List.ofFn a).length := by simpa using h
      rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn] at hi
      contradiction
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)] at hi
      contradiction
  have ha : C.eval (List.ofFn a) = true := (he a).trans (by decide)
  have hb : C.eval (List.ofFn b) = false := (he b).trans (by decide)
  have hh := wires_mono C hmono _ _ (by simp) hab C.output ha
  change C.eval (List.ofFn b) = true at hh
  rw [hb] at hh
  contradiction

private theorem lower (t : ℕ) (ht : HasCircuitSize 7 f t) : 7 ≤ t := by
  obtain ⟨C, hf, hs, he⟩ := ht
  let S := (suppsFrom (C.gates.map trim) (inputSupps 7)).getD C.output ∅
  have hall : ∀ i : Fin 7, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := depends i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x (C.gates.map trim) _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have hki : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne hki])
    change ((⟨C.gates.map trim, 0⟩ : Circuit).wires _).getD C.output false =
      ((⟨C.gates.map trim, 0⟩ : Circuit).wires _).getD C.output false at hag
    rw [trim_wires, trim_wires] at hag
    rw [← he, ← he]
    exact hag
  have hcard : S.card = 7 := by rw [Finset.eq_univ_of_forall hall]; simp
  have hc := count_all C.gates 0 (inputSupps 7) (fun g hg => (hf g hg).2) cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  change S.card ≤ _ at hc
  rw [hcard] at hc
  have hn := cost_lt C.gates (needs_not C hf he)
  change C.gates.length ≤ t at hs
  omega

end PEqualNP.Outside.V_meta_93895__k7

theorem PEqualNP.Outside.V_meta_93895__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113437880957926820494637840179689641815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113437880957926820494637840179689641815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_93895__k7.upper, PEqualNP.Outside.V_meta_93895__k7.lower⟩
