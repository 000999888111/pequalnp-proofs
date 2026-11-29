import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63034

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770977 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63034

theorem PEqualNP.Outside.L_meta_63034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770977 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63034.C0, PEqualNP.Outside.L_meta_63034.m0, PEqualNP.Outside.L_meta_63034.r0, by decide, PEqualNP.Outside.L_meta_63034.e0⟩
