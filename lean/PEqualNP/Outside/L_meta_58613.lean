import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58613

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_rows : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376509 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58613

theorem PEqualNP.Outside.L_meta_58613 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376509 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58613.witness, PEqualNP.Outside.L_meta_58613.witness_fanInTwo, by decide, PEqualNP.Outside.L_meta_58613.witness_rows⟩
