import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99051_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem C_fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem C_reads_lt : ∀ k < 13, ∀ g, C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  decide

theorem C_reads : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg
  have hk : k < C.gates.length := (List.getElem?_eq_some_iff.mp hg).1
  exact C_reads_lt k (by simpa [C] using hk) g hg

end PEqualNP.Outside.L_meta_99051_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_99051 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (26740530817759103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18420003542891790464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99051_aux.C, PEqualNP.Outside.L_meta_99051_aux.C_fan, by decide, PEqualNP.Outside.L_meta_99051_aux.C_reads, 18, 16, by decide, by decide,
    by decide +kernel, by decide +kernel⟩
