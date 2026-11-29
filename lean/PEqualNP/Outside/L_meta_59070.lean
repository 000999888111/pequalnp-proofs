import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59070

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59070

theorem PEqualNP.Outside.L_meta_59070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893748 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59070.C0, PEqualNP.Outside.L_meta_59070.ok0, by decide, by decide +kernel⟩
