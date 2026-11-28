import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58519

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [6, 16]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_rows : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182074 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58519

theorem PEqualNP.Outside.L_meta_58519 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182074 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58519.witness, PEqualNP.Outside.L_meta_58519.witness_fanInTwo, by decide, PEqualNP.Outside.L_meta_58519.witness_rows⟩
