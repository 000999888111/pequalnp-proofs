import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54942

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54942

theorem PEqualNP.Outside.L_meta_54942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (51128 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_54942.C0, PEqualNP.Outside.L_meta_54942.ok0, by decide, by decide +kernel⟩
