import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59179

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [13, 15]⟩], 16⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59179

theorem PEqualNP.Outside.L_meta_59179 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59179.C0, PEqualNP.Outside.L_meta_59179.ok0, by decide, by decide +kernel⟩
