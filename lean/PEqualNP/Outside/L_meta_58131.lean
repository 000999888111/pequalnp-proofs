import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58131

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [16, 15]⟩], 17⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58131

theorem PEqualNP.Outside.L_meta_58131 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376374 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58131.C0, PEqualNP.Outside.L_meta_58131.ok0, by decide, by decide +kernel⟩
