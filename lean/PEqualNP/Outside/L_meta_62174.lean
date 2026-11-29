import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62174

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7439360 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62174

theorem PEqualNP.Outside.L_meta_62174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7439360 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62174.C0, PEqualNP.Outside.L_meta_62174.m0, PEqualNP.Outside.L_meta_62174.r0, by decide, PEqualNP.Outside.L_meta_62174.e0⟩
