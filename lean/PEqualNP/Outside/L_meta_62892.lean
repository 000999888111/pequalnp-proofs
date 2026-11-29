import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_62892 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.and, [14, 6]⟩,
      ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [20, 18]⟩,
      ⟨GateOp.or, [21, 19]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
