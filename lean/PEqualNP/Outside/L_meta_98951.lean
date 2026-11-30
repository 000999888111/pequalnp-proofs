import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98951
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.not, [12]⟩], 0⟩
end PEqualNP.Outside.L_meta_98951

theorem PEqualNP.Outside.L_meta_98951 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18825701438271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18445336608631335594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98951.C0, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98951.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 12 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_98951.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_98951.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
