import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99009

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.and, [3, 4]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.and, [1, 4]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.and, [0, 10]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.or, [6, 11]⟩,
  ⟨.not, [12]⟩], 14⟩

lemma earlier : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g →
    ∀ x ∈ g.inputs, x < 5 + k := by
  have check : ∀ k : Fin witness.gates.length,
      (witness.gates[k.val]).inputs.all (fun x => decide (x < 5 + k.val)) = true := by
    decide +kernel
  intro k g h
  have bound : k < witness.gates.length := by
    by_contra outside
    rw [List.getElem?_eq_none (Nat.le_of_not_gt outside)] at h
    contradiction
  rw [List.getElem?_eq_getElem bound] at h
  have eq : witness.gates[k] = g := Option.some.inj h
  subst g
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp (check ⟨k, bound⟩) x hx)

end PEqualNP.Outside.L_meta_99009

theorem PEqualNP.Outside.L_meta_99009 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (3939035840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  open PEqualNP.Outside.L_meta_99009 PEqualNP.MetaComplexity in
  refine ⟨witness, by simp [FanInTwo, witness], by decide, earlier,
    14, 13, by decide, by decide, ?_, ?_⟩ <;> decide +kernel
