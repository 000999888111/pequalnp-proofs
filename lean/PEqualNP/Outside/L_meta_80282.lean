import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80282.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [11, 22]⟩, ⟨GateOp.and, [0, 23]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [10, 25]⟩, ⟨GateOp.or, [24, 26]⟩, ⟨GateOp.or, [21, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80282.Helpers

theorem PEqualNP.Outside.L_meta_80282 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80282.Helpers.witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80282.Helpers.witness]
