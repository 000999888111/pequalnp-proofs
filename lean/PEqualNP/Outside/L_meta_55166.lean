import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55166

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [10, 3]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [15, 14]⟩
  ], 16⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2198322 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_55166

theorem PEqualNP.Outside.L_meta_55166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198322 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_55166.witness, PEqualNP.Outside.L_meta_55166.witness_fan, by decide, PEqualNP.Outside.L_meta_55166.witness_eval⟩
