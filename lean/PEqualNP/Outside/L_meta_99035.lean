import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99035
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.not, [15]⟩], 0⟩
end PEqualNP.Outside.L_meta_99035

theorem PEqualNP.Outside.L_meta_99035 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23925739524282199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16909548240220358792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99035.C0, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99035.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 12 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99035.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99035.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
