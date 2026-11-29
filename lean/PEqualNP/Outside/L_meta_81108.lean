import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81108.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [11, 21]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 23]⟩, ⟨GateOp.and, [1, 24]⟩, ⟨GateOp.or, [22, 25]⟩, ⟨GateOp.or, [20, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_81108.Helpers

theorem PEqualNP.Outside.L_meta_81108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7587890868 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81108.Helpers.witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_81108.Helpers.witness]
