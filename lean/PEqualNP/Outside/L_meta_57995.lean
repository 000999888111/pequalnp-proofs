import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57995

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57995

theorem PEqualNP.Outside.L_meta_57995 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182205 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_57995.C0, PEqualNP.Outside.L_meta_57995.ok0, by decide, by decide +kernel⟩
