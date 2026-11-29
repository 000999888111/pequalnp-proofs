import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62268

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [13, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572545 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62268

theorem PEqualNP.Outside.L_meta_62268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572545 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62268.C0, PEqualNP.Outside.L_meta_62268.m0, PEqualNP.Outside.L_meta_62268.r0, by decide, PEqualNP.Outside.L_meta_62268.e0⟩
