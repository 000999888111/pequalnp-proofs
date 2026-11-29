import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58313

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [9, 13]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.and, [16, 17]⟩
  ], 18⟩

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_size : wit.size ≤ 13 := by
  decide

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (274877241 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58313

theorem PEqualNP.Outside.L_meta_58313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877241 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58313.wit,
   PEqualNP.Outside.L_meta_58313.wit_fanInTwo,
   PEqualNP.Outside.L_meta_58313.wit_size,
   PEqualNP.Outside.L_meta_58313.wit_eval⟩
