import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99055
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.not, [16]⟩], 0⟩
end PEqualNP.Outside.L_meta_99055

theorem PEqualNP.Outside.L_meta_99055 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4841370340556799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18441339753415573504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99055.C0, ?_, by decide, ?_, 18, 17, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99055.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 13 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99055.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99055.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
