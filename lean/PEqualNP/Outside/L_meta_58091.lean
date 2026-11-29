import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58091

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wit : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [11, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩
  ], 18⟩

private theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem wit_size : wit.size ≤ 13 := by
  decide

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (4343992 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58091

theorem PEqualNP.Outside.L_meta_58091 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343992 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58091.wit,
   PEqualNP.Outside.L_meta_58091.wit_fanInTwo,
   PEqualNP.Outside.L_meta_58091.wit_size,
   PEqualNP.Outside.L_meta_58091.wit_eval⟩
