import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58848

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.and, [0, 17]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [16, 18]⟩
  ], 20⟩

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_size : wit.size ≤ 15 := by
  decide

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2116926 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58848

theorem PEqualNP.Outside.L_meta_58848 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116926 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58848.wit,
   PEqualNP.Outside.L_meta_58848.wit_fanInTwo,
   PEqualNP.Outside.L_meta_58848.wit_size,
   PEqualNP.Outside.L_meta_58848.wit_eval⟩
