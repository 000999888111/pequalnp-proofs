import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63004

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768992 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63004

theorem PEqualNP.Outside.L_meta_63004 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768992 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63004.C0, PEqualNP.Outside.L_meta_63004.m0, PEqualNP.Outside.L_meta_63004.r0, by decide, PEqualNP.Outside.L_meta_63004.e0⟩
