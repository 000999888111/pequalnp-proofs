import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99025
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [14]⟩], 0⟩
end PEqualNP.Outside.L_meta_99025

theorem PEqualNP.Outside.L_meta_99025 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6158485020835536767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12288259052840460416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99025.C0, ?_, by decide, ?_, 15, 11, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99025.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 10 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99025.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99025.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
