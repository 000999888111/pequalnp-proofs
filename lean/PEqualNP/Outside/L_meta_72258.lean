import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72258

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def W : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [9, 17]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_72258

theorem PEqualNP.Outside.L_meta_72258 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658405 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72258.W, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_72258.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide
  · decide +kernel
