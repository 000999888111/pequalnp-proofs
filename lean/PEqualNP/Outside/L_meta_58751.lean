import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58751

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58751

theorem PEqualNP.Outside.L_meta_58751 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876585 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58751.C0, PEqualNP.Outside.L_meta_58751.ok0, by decide, by decide +kernel⟩
