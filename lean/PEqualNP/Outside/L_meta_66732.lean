import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66732 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28099257460 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩], 27⟩, ?_, by decide, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
