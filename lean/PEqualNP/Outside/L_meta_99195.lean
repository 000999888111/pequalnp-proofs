import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_99195

def circuitGates : List Gate := [⟨.and, [3, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [13]⟩]

def witness : Circuit := ⟨circuitGates, 16⟩

lemma beforeOutput : ∀ k g, circuitGates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  have bounded : ∀ k : Fin circuitGates.length, ∀ a ∈ (circuitGates.get k).inputs, a < 6 + k.val := by
    decide +kernel
  intro k g present
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp present
  exact bounded ⟨k, inside⟩

end PEqualNP.Outside.L_meta_99195

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_99195 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (17793667511091199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18428950404852088832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99195.witness, ?_, by decide, PEqualNP.Outside.L_meta_99195.beforeOutput, 16, 15,
    by decide, by decide, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, PEqualNP.Outside.L_meta_99195.witness, PEqualNP.Outside.L_meta_99195.circuitGates]
