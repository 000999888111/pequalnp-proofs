import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59344

open PEqualNP.CircuitLowerBounds

-- The groups {0, 1} and {3, 4} each share an OR. The four accepted
-- cases are: 2 without either group; exactly one of 3 and 4 without
-- 2 or 5; a member of {0, 1} with 5; and the pair {0, 1}.
def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59344

theorem PEqualNP.Outside.L_meta_59344 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683706 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_59344.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59344.witness]
