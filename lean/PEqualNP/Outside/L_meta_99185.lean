import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_99185

def circuitGates : List Gate := [⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.not, [13]⟩]

def witness : Circuit := ⟨circuitGates, 18⟩

lemma beforeOutput : ∀ k g, circuitGates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  have bounded : ∀ k : Fin circuitGates.length, ∀ a ∈ (circuitGates.get k).inputs, a < 6 + k.val := by
    decide +kernel
  intro k g present
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp present
  exact bounded ⟨k, inside⟩

end PEqualNP.Outside.L_meta_99185

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_99185 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (64480543743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446687727709113344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99185.witness, ?_, by decide, PEqualNP.Outside.L_meta_99185.beforeOutput, 18, 17,
    by decide, by decide, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, PEqualNP.Outside.L_meta_99185.witness, PEqualNP.Outside.L_meta_99185.circuitGates]
