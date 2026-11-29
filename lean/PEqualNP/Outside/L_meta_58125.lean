import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58125

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_rows : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375607 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58125

theorem PEqualNP.Outside.L_meta_58125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375607 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58125.witness, PEqualNP.Outside.L_meta_58125.witness_fanInTwo, by decide, PEqualNP.Outside.L_meta_58125.witness_rows⟩
