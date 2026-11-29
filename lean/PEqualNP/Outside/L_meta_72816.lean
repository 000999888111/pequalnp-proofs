import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72816

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl step w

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

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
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

def wireSupport (n : Nat) (C : Circuit) (w : Nat) : Finset (Fin n) :=
  (suppsFrom C.gates (inputSupps n)).getD w ∅

theorem card_support_le_size_succ (n : Nat) (C : Circuit) (w : Nat)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    (wireSupport n C w).card ≤ C.size + 1 := by
  have advance (gs : List Gate) (t : Nat) (L : List (Finset (Fin n)))
      (hf : ∀ g ∈ gs, g.inputs.length ≤ 2) (hc : Cnt t L) :
      Cnt (t + gs.length) (suppsFrom gs L) := by
    induction gs generalizing t L with
    | nil => simpa [suppsFrom] using hc
    | cons g gs ih =>
      have tail := ih (t+1) (L ++ [gateSupp L g]) (fun a ha => hf a (List.mem_cons_of_mem _ ha))
        (cnt_step t L g (hf g List.mem_cons_self) hc)
      rw [List.length_cons, show t + (gs.length + 1) = (t + 1) + gs.length by omega]
      exact tail
  have bound := advance C.gates 0 (inputSupps n) fan cnt_inputs {w}
  simpa only [wireSupport, Finset.singleton_biUnion, Finset.card_singleton,
    Nat.zero_add, Circuit.size] using bound

theorem wire_eq_of_agree_on_support (n : Nat) (C : Circuit) (w : Nat) (x y : Fin n → Bool)
    (agree : ∀ i ∈ wireSupport n C w, x i = y i) :
    (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false := by
  apply (agree_wiresFrom x y C.gates _ _ _ (agree_inputs x y)).2.2 w
  simpa only [wireSupport] using agree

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

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h

def table (row column : Fin 5) : Bool :=
  Nat.testBit 20565615 (5 * row.val + column.val)

def input (row column : Fin 5) (wire : Fin 10) : Bool :=
  decide (wire.val = row.val ∨ wire.val = 5 + column.val)

private theorem inputsMatch :
    ∀ row column : Fin 5, List.ofFn (input row column) = oneEach row column := by
  decide +kernel

def testPair (wire : Fin 10) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  if wire.val = 0 then (0, 2, 1, 2)
  else if wire.val < 5 then (Fin.ofNat 5 wire.val, 4, 0, 4)
  else if wire.val < 9 then (0, Fin.ofNat 5 (wire.val - 5), 0, 4)
  else (1, 4, 1, 2)

private theorem testPairWorks : ∀ wire : Fin 10,
    let (row, column, otherRow, otherColumn) := testPair wire
    table row column = true ∧ table otherRow otherColumn = false ∧
      ∀ j : Fin 10, j ≠ wire → input row column j = true → input otherRow otherColumn j = true := by
  decide +kernel

private theorem listOrder {n : Nat} (x y : Fin n → Bool)
    (h : ∀ j, x j = true → y j = true) : LeL (List.ofFn x) (List.ofFn y) := by
  intro j hj
  by_cases inside : j < n
  · have xj : x ⟨j, inside⟩ = true := by simpa [inside] using hj
    simpa [inside] using h ⟨j, inside⟩ xj
  · have outside : (List.ofFn x).length ≤ j := by
      simpa using Nat.le_of_not_gt inside
    rw [List.getD_eq_default _ _ outside] at hj
    contradiction

theorem sizeAtLeastNine (C : Circuit) (mono : Monotone2 C) (rep : Represents table C) :
    9 ≤ C.size := by
  have hMono : IsMonotoneCircuit C := by
    intro g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (mono g hg).1
  have allInputs : ∀ wire : Fin 10, wire ∈ wireSupport 10 C C.output := by
    intro wire
    by_contra missing
    generalize coords : testPair wire = pair
    rcases pair with ⟨row, column, otherRow, otherColumn⟩
    have hw := testPairWorks wire
    rw [coords] at hw
    rcases hw with ⟨positive, negative, comparable⟩
    let masked := fun j : Fin 10 => if j = wire then false else input row column j
    have same : C.eval (List.ofFn (input row column)) = C.eval (List.ofFn masked) := by
      apply wire_eq_of_agree_on_support
      intro j hj
      have different : j ≠ wire := fun eq => missing (eq ▸ hj)
      simp [masked, different]
    have ordered : LeL (List.ofFn masked) (List.ofFn (input otherRow otherColumn)) := by
      apply listOrder
      intro j hj
      have different : j ≠ wire := by
        intro eq
        simp [masked, eq] at hj
      exact comparable j different (by simpa [masked, different] using hj)
    have evalPos : C.eval (List.ofFn (input row column)) = true := by
      rw [inputsMatch, rep row column, positive]
    have evalNeg : C.eval (List.ofFn (input otherRow otherColumn)) = false := by
      rw [inputsMatch, rep otherRow otherColumn, negative]
    have maskedTrue : C.eval (List.ofFn masked) = true := same.symm.trans evalPos
    have evalTrue : C.eval (List.ofFn (input otherRow otherColumn)) = true :=
      wires_mono C hMono _ _ (by simp) ordered C.output maskedTrue
    rw [evalNeg] at evalTrue
    contradiction
  have full : wireSupport 10 C C.output = Finset.univ := Finset.eq_univ_of_forall allInputs
  have count := card_support_le_size_succ 10 C C.output (fun g hg => (mono g hg).2)
  rw [full, Finset.card_univ, Fintype.card_fin] at count
  omega

end PEqualNP.Outside.L_meta_72816

theorem PEqualNP.Outside.L_meta_72816 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565615 (5 * i.val + j.val)) C) := by
  rintro ⟨C, mono, _, small, rep⟩
  have lower := PEqualNP.Outside.L_meta_72816.sizeAtLeastNine C mono rep
  omega
