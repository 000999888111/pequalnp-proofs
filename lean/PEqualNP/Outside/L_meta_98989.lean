import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98989

open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.not, [19]⟩], 0⟩

end PEqualNP.Outside.L_meta_98989

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_98989 in
theorem PEqualNP.Outside.L_meta_98989 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6151740479777013759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446462508538440362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨C, ?_, ?_, ?_, 20, 18, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · simp [Circuit.size, C]
  · intro k g hg a ha
    have hk : k < 15 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp [C]; omega)] at hg
      cases hg
    interval_cases k <;> simp [C] at hg <;> subst hg <;> simp at ha <;> omega
  · simp [Circuit.size, C]
  · simp [Circuit.size, C]
  · decide +kernel
  · decide +kernel
