import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63052

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771043 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63052

theorem PEqualNP.Outside.L_meta_63052 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771043 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63052.C0, PEqualNP.Outside.L_meta_63052.m0, PEqualNP.Outside.L_meta_63052.r0, by decide, PEqualNP.Outside.L_meta_63052.e0⟩
