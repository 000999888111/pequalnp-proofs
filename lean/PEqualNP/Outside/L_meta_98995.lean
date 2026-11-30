import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98995

open PEqualNP.CircuitLowerBounds

def witness : Circuit where
  gates := [
    ⟨.or,  [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or,  [0, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or,  [6, 8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or,  [9, 10]⟩,
    ⟨.not, [11]⟩
  ]
  output := 12

lemma readsEarlier : ∀ j : Fin witness.gates.length,
    ∀ a ∈ (witness.gates.get j).inputs, a < 5 + j.val := by decide

end PEqualNP.Outside.L_meta_98995

open PEqualNP.Outside.L_meta_98995 in
theorem PEqualNP.Outside.L_meta_98995 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (3343679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4291619520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨witness, ?_, by decide, ?_, 12, 9, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    exact readsEarlier ⟨k, hk⟩
  · decide +kernel
  · decide +kernel
