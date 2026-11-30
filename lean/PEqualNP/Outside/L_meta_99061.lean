import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99061
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [16, 14]⟩], 0⟩
end PEqualNP.Outside.L_meta_99061

theorem PEqualNP.Outside.L_meta_99061 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (219127547199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446725162614844096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99061.C0, ?_, by decide, ?_, 17, 18, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99061.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 13 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99061.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99061.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
