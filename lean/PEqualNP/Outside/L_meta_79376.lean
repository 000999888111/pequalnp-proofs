import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79376

open PEqualNP.CircuitLowerBounds

private def wiresFrom (gates : List Gate) (values : List Bool) : List Bool :=
  gates.foldl (fun values gate =>
    values ++ [gate.op.eval (gate.inputs.map fun i => values.getD i false)]) values

private theorem getD_snoc_ne {α : Type} (xs : List α) (x fallback : α) (j : ℕ)
    (hj : j ≠ xs.length) : (xs ++ [x]).getD j fallback = xs.getD j fallback := by
  by_cases h : j < xs.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem getD_snoc_eq {α : Type} (xs : List α) (x fallback : α) :
    (xs ++ [x]).getD xs.length fallback = x := by
  simp

private def gateSupport {n : ℕ} (supports : List (Finset (Fin n))) (gate : Gate) :
    Finset (Fin n) :=
  (gate.inputs.map fun j => supports.getD j ∅).foldr (· ∪ ·) ∅

private theorem mem_inputs_union {n : ℕ} (inputs : List ℕ) (support : ℕ → Finset (Fin n))
    (i : Fin n) :
    i ∈ (inputs.map support).foldr (· ∪ ·) ∅ ↔ ∃ j ∈ inputs, i ∈ support j := by
  induction inputs with
  | nil => simp
  | cons j inputs ih => simp [ih]

private theorem mem_gateSupport {n : ℕ} (supports : List (Finset (Fin n))) (gate : Gate)
    (i : Fin n) :
    i ∈ gateSupport supports gate ↔ ∃ j ∈ gate.inputs, i ∈ supports.getD j ∅ :=
  mem_inputs_union _ _ _

private def supportsFrom {n : ℕ} (gates : List Gate) (supports : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  gates.foldl (fun supports gate => supports ++ [gateSupport supports gate]) supports

private def rawSupports (n : ℕ) : List (Finset (Fin n)) :=
  List.ofFn fun i : Fin n => {i}

private def Agree {n : ℕ} (x y : Fin n → Bool) (supports : List (Finset (Fin n)))
    (left right : List Bool) : Prop :=
  supports.length = left.length ∧ left.length = right.length ∧
    ∀ j : ℕ, (∀ i ∈ supports.getD j ∅, x i = y i) → left.getD j false = right.getD j false

private theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (rawSupports n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [rawSupports], by simp, ?_⟩
  intro j hj
  by_cases h : j < n
  · have heq : x ⟨j, h⟩ = y ⟨j, h⟩ := hj _ (by simp [rawSupports, h])
    simp [h, heq]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gates : List Gate) :
    ∀ (supports : List (Finset (Fin n))) (left right : List Bool),
      Agree x y supports left right →
        Agree x y (supportsFrom gates supports) (wiresFrom gates left) (wiresFrom gates right) := by
  induction gates with
  | nil => intro supports left right h; exact h
  | cons gate gates ih =>
    intro supports left right h
    obtain ⟨hs, hl, hread⟩ := h
    apply ih (supports ++ [gateSupport supports gate])
      (left ++ [gate.op.eval (gate.inputs.map fun i => left.getD i false)])
      (right ++ [gate.op.eval (gate.inputs.map fun i => right.getD i false)])
    refine ⟨by simp [hs], by simp [hl], ?_⟩
    intro j hj
    by_cases h : j = supports.length
    · subst j
      rw [getD_snoc_eq] at hj
      rw [hs, getD_snoc_eq, hl, getD_snoc_eq]
      apply congrArg gate.op.eval
      apply List.map_congr_left
      intro a ha
      exact hread a (fun i hi => hj i ((mem_gateSupport supports gate i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ h] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact hread j hj

private def SupportBound {n : ℕ} (budget : ℕ) (supports : List (Finset (Fin n))) : Prop :=
  ∀ outputs : Finset ℕ, (outputs.biUnion fun j => supports.getD j ∅).card ≤ budget + outputs.card

private theorem bound_inputs {n : ℕ} : SupportBound 0 (rawSupports n) := by
  intro outputs
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j < n
  · simp [rawSupports, h]
  · rw [List.getD_eq_default _ _ (by simp [rawSupports]; omega)]
    simp

private theorem bound_step {n : ℕ} (budget : ℕ) (supports : List (Finset (Fin n))) (gate : Gate)
    (hFan : gate.inputs.length ≤ 2) (bound : SupportBound budget supports) :
    SupportBound (budget + 1) (supports ++ [gateSupport supports gate]) := by
  intro outputs
  by_cases hnew : supports.length ∈ outputs
  · let earlier := outputs.erase supports.length ∪ gate.inputs.toFinset
    have included : (outputs.biUnion fun j => (supports ++ [gateSupport supports gate]).getD j ∅)
        ⊆ (earlier.biUnion fun j => supports.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hj, hij⟩ := hi
      by_cases h : j = supports.length
      · subst j
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupport supports gate i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ h] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h, hj⟩), hij⟩
    have count : earlier.card ≤ (outputs.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hnew]
      exact Nat.add_le_add_left ((List.toFinset_card_le _).trans hFan) _
    have positive : 1 ≤ outputs.card := Finset.card_pos.2 ⟨_, hnew⟩
    have previous := bound earlier
    have subsetCount := Finset.card_le_card included
    omega
  · have unchanged : (outputs.biUnion fun j => (supports ++ [gateSupport supports gate]).getD j ∅)
        = (outputs.biUnion fun j => supports.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun h => hnew (h ▸ hj))
    rw [unchanged]
    have := bound outputs
    omega

private theorem bound_supportsFrom {n : ℕ} (gates : List Gate) :
    ∀ (budget : ℕ) (supports : List (Finset (Fin n))),
      (∀ gate ∈ gates, gate.inputs.length ≤ 2) → SupportBound budget supports →
        SupportBound (budget + gates.length) (supportsFrom gates supports) := by
  induction gates with
  | nil => intro budget supports _ h; exact h
  | cons gate gates ih =>
    intro budget supports hFan h
    have next := ih (budget + 1) (supports ++ [gateSupport supports gate])
      (fun g hg => hFan g (List.mem_cons_of_mem _ hg))
      (bound_step budget supports gate (hFan gate List.mem_cons_self) h)
    rw [List.length_cons, show budget + (gates.length + 1) = budget + 1 + gates.length by omega]
    exact next

private theorem essential_count {n : ℕ} (circuit : Circuit)
    (hFan : ∀ gate ∈ circuit.gates, gate.inputs.length ≤ 2)
    (sensitive : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ circuit.eval (List.ofFn x) ≠ circuit.eval (List.ofFn y)) :
    n ≤ circuit.gates.length + 1 := by
  let support := (supportsFrom circuit.gates (rawSupports n)).getD circuit.output ∅
  have size : support.card ≤ circuit.gates.length + 1 := by
    have h := bound_supportsFrom circuit.gates 0 (rawSupports n) hFan bound_inputs {circuit.output}
    simpa only [support, Finset.singleton_biUnion, Finset.card_singleton, zero_add] using h
  have covers : (Finset.univ : Finset (Fin n)) ⊆ support := by
    intro i _
    by_contra absent
    obtain ⟨x, y, same, different⟩ := sensitive i
    apply different
    apply (agree_wiresFrom x y circuit.gates _ _ _ (agree_inputs x y)).2.2 circuit.output
    intro j hj
    exact same j (fun equal => absent (equal ▸ hj))
  have count : n ≤ support.card := by
    simpa using Finset.card_le_card covers
  exact count.trans size

private def target (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 2155905024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

private def positiveInput (i : Fin 5) (j : Fin 5) : Bool :=
  (![(15 : ℕ), 15, 15, 15, 23] i).testBit j.val

private def negativeInput (i : Fin 5) (j : Fin 5) : Bool :=
  (![(14 : ℕ), 13, 11, 7, 7] i).testBit j.val

private theorem target_sensitive : ∀ i : Fin 5,
    (∀ j, j ≠ i → positiveInput i j = negativeInput i j) ∧
      target (positiveInput i) ≠ target (negativeInput i) := by
  decide +kernel

private def replacement : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩

private theorem replacement_allowed : ∀ gate ∈ replacement.gates,
    (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2 := by
  intro gate member
  simp only [replacement, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp

private theorem replacement_correct : ∀ x : Fin 5 → Bool,
    replacement.eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_79376

open PEqualNP.Outside.L_meta_79376 in
theorem PEqualNP.Outside.L_meta_79376 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 2155905024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 2155905024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates output hFan _ hEval
  have lower : 5 ≤ gates.length + 1 := by
    refine essential_count ⟨gates, output⟩ (fun g hg => (hFan g hg).2) ?_
    intro i
    refine ⟨positiveInput i, negativeInput i, (target_sensitive i).1, ?_⟩
    rw [hEval (positiveInput i), hEval (negativeInput i)]
    exact (target_sensitive i).2
  refine ⟨replacement.gates, replacement.output, replacement_allowed, ?_, replacement_correct⟩
  change 4 ≤ gates.length
  omega
