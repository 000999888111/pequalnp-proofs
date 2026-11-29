import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79380_aux

open PEqualNP.CircuitLowerBounds

def wireValues (gates : List Gate) (bits : List Bool) : List Bool :=
  (⟨gates, 0⟩ : Circuit).wires bits

def gateValue (gate : Gate) (values : List Bool) : Bool :=
  gate.op.eval (gate.inputs.map fun i => values.getD i false)

theorem wires_append (gates : List Gate) (gate : Gate) (bits : List Bool) :
    wireValues (gates ++ [gate]) bits =
      wireValues gates bits ++ [gateValue gate (wireValues gates bits)] := by
  simp [wireValues, Circuit.wires, gateValue, List.foldl_append]

theorem wires_length (gates : List Gate) (bits : List Bool) :
    (wireValues gates bits).length = bits.length + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates gate ih => simp [wires_append, ih, Nat.add_assoc]

theorem getD_extend (values : List Bool) (b : Bool) (i : ℕ) :
    (values ++ [b]).getD i false =
      if i = values.length then b else values.getD i false := by
  by_cases hEqual : i = values.length
  · subst i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp
  · rw [ite_eq_right hEqual]
    by_cases hEarlier : i < values.length
    · exact List.getD_append _ _ _ _ hEarlier
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_wires_append (gates : List Gate) (gate : Gate) (bits : List Bool) (i : ℕ) :
    (wireValues (gates ++ [gate]) bits).getD i false =
      if i = bits.length + gates.length then gateValue gate (wireValues gates bits)
      else (wireValues gates bits).getD i false := by
  rw [wires_append, getD_extend, wires_length]

theorem dependencies (gates : List Gate) (n : ℕ) (outputs : Finset ℕ)
    (hArity : ∀ gate ∈ gates, gate.inputs.length ≤ 2) :
    ∃ inputs : Finset ℕ, inputs.card ≤ outputs.card + gates.length ∧
      ∀ a b : List Bool, a.length = n → b.length = n →
        (∀ i ∈ inputs, a.getD i false = b.getD i false) →
        ∀ i ∈ outputs, (wireValues gates a).getD i false = (wireValues gates b).getD i false := by
  induction gates using List.reverseRecOn generalizing outputs with
  | nil => exact ⟨outputs, by simp, fun _ _ _ _ h => h⟩
  | append_singleton gates gate ih =>
    have hOld : ∀ g ∈ gates, g.inputs.length ≤ 2 :=
      fun g hg => hArity g (List.mem_append_left _ hg)
    let newWire := n + gates.length
    by_cases hUsed : newWire ∈ outputs
    · let required := outputs.erase newWire ∪ gate.inputs.toFinset
      obtain ⟨inputs, hCount, hDepends⟩ := ih required hOld
      have hRequired : required.card ≤ outputs.card + 1 := by
        have hUnion := Finset.card_union_le (outputs.erase newWire) gate.inputs.toFinset
        have hErase := Finset.card_erase_add_one hUsed
        have hReads := List.toFinset_card_le (l := gate.inputs)
        have hGate := hArity gate (by simp)
        unfold required
        omega
      refine ⟨inputs, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      intro a b ha hb hAgree i hi
      have hPrevious := hDepends a b ha hb hAgree
      rw [getD_wires_append, getD_wires_append, ha, hb]
      change (if i = newWire then _ else _) = (if i = newWire then _ else _)
      by_cases hNew : i = newWire
      · simp only [ite_eq_left hNew]
        unfold gateValue
        congr 1
        exact List.map_congr_left (fun j hj =>
          hPrevious j (Finset.mem_union_right _ (List.mem_toFinset.mpr hj)))
      · simp only [ite_eq_right hNew]
        exact hPrevious i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hNew, hi⟩))
    · obtain ⟨inputs, hCount, hDepends⟩ := ih outputs hOld
      refine ⟨inputs, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      intro a b ha hb hAgree i hi
      have hNew : i ≠ newWire := fun he => hUsed (he ▸ hi)
      rw [getD_wires_append, getD_wires_append, ha, hb]
      change (if i = newWire then _ else _) = (if i = newWire then _ else _)
      simp only [ite_eq_right hNew]
      exact hDepends a b ha hb hAgree i hi

def truth (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 2290122880 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

def probe (i : Fin 5) : ℕ := if i.val < 3 then 7 else 27

theorem probes :
    ∀ i : Fin 5,
      truth (fun j => (probe i).testBit j.val) ≠
        truth (fun j => (probe i - 2 ^ i.val).testBit j.val) ∧
      ∀ j : Fin 5, j ≠ i →
        (probe i).testBit j.val = (probe i - 2 ^ i.val).testBit j.val := by
  decide

theorem lower_bound (gates : List Gate) (output : ℕ)
    (hArity : ∀ gate ∈ gates, gate.inputs.length ≤ 2)
    (hEval : ∀ x : Fin 5 → Bool,
      (⟨gates, output⟩ : Circuit).eval (List.ofFn x) = truth x) :
    4 ≤ gates.length := by
  obtain ⟨inputs, hCount, hDepends⟩ := dependencies gates 5 {output} hArity
  have hAll : (Finset.univ : Finset (Fin 5)).image Fin.val ⊆ inputs := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    by_contra hMissing
    let a : Fin 5 → Bool := fun k => (probe i).testBit k.val
    let b : Fin 5 → Bool := fun k => (probe i - 2 ^ i.val).testBit k.val
    have hBits : ∀ k ∈ inputs, (List.ofFn a).getD k false = (List.ofFn b).getD k false := by
      intro k hk
      by_cases hIndex : k < 5
      · have hDifferent : (⟨k, hIndex⟩ : Fin 5) ≠ i := by
          intro he
          exact hMissing (congrArg Fin.val he ▸ hk)
        rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa)]
        simpa only [List.getElem_ofFn] using (probes i).2 ⟨k, hIndex⟩ hDifferent
      · have hOut : 5 ≤ k := by omega
        rw [List.getD_eq_default _ _ (by simpa using hOut),
          List.getD_eq_default _ _ (by simpa using hOut)]
    have hSame : (⟨gates, output⟩ : Circuit).eval (List.ofFn a) =
        (⟨gates, output⟩ : Circuit).eval (List.ofFn b) :=
      hDepends _ _ (by simp) (by simp) hBits output (by simp)
    rw [hEval, hEval] at hSame
    exact (probes i).1 hSame
  have hSize := Finset.card_le_card hAll
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hSize
  simp only [Finset.card_univ, Fintype.card_fin] at hSize
  simp only [Finset.card_singleton] at hCount
  omega

def witness : List Gate :=
  [⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩]

theorem witness_eval :
    ∀ x : Fin 5 → Bool, (⟨witness, 8⟩ : Circuit).eval (List.ofFn x) = truth x := by
  decide

theorem witness_arity :
    ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_79380_aux

open PEqualNP.Outside.L_meta_79380_aux in
theorem PEqualNP.Outside.L_meta_79380 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 2290122880 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 2290122880 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates output hBasis _ hEval
  have hLength := lower_bound gates output (fun gate hg => (hBasis gate hg).2) hEval
  exact ⟨witness, 8, witness_arity, hLength, witness_eval⟩
