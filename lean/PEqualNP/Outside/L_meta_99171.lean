import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99171
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [7, 7]⟩, ⟨GateOp.and, [2, 2]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [19]⟩], 0⟩
end PEqualNP.Outside.L_meta_99171

theorem PEqualNP.Outside.L_meta_99171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4790842746277695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18369895636908568768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99171.C0, ?_, by decide, ?_, 20, 18, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99171.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 15 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99171.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99171.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
