import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62286

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7574624 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62286

theorem PEqualNP.Outside.L_meta_62286 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7574624 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62286.C0, PEqualNP.Outside.L_meta_62286.m0, PEqualNP.Outside.L_meta_62286.r0, by decide, PEqualNP.Outside.L_meta_62286.e0⟩
