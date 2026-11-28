import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58248

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58248

theorem PEqualNP.Outside.L_meta_58248 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585141 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58248.C0, PEqualNP.Outside.L_meta_58248.ok0, by decide, by decide +kernel⟩
