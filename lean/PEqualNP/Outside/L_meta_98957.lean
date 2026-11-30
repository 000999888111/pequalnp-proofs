import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98957
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [3, 0]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.not, [13]⟩], 0⟩
end PEqualNP.Outside.L_meta_98957

theorem PEqualNP.Outside.L_meta_98957 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4294507688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98957.C0, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98957.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hks : k < 13 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_98957.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_98957.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
