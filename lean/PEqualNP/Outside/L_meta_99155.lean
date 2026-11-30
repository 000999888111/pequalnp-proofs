import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99155
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [15, 0]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.not, [12]⟩], 0⟩
end PEqualNP.Outside.L_meta_99155

theorem PEqualNP.Outside.L_meta_99155 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6149488679289577471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12288247507968368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99155.C0, ?_, by decide, ?_, 17, 18, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99155.C0, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst_vars <;> simp_all
  · intro k g hk a ha
    have hk12 : k < 14 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [PEqualNP.Outside.L_meta_99155.C0]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [PEqualNP.Outside.L_meta_99155.C0] at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
