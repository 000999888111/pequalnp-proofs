import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58194

open PEqualNP.CircuitLowerBounds

private def wit : Circuit :=
  { gates := [
      ⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.or, [6, 2]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.and, [8, 7]⟩,
      ⟨GateOp.or, [11, 3]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.or, [8, 7]⟩,
      ⟨GateOp.and, [14, 13]⟩,
      ⟨GateOp.or, [9, 5]⟩,
      ⟨GateOp.and, [10, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩
    ]
    output := 18 }

end PEqualNP.Outside.L_meta_58194

theorem PEqualNP.Outside.L_meta_58194 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799163 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58194.wit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58194.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
