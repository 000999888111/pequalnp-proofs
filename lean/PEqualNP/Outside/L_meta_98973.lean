import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98973
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [13, 3]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [15, 5]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [12]⟩], 18⟩
end PEqualNP.Outside.L_meta_98973

theorem PEqualNP.Outside.L_meta_98973 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6293639738932330495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403883641404416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_98973.C0, ?_, by decide, ?_, 18, 17, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98973.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk13 : k < 13 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_98973.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_98973.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
