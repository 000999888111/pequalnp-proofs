import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62304

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [13, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576672 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62304

theorem PEqualNP.Outside.L_meta_62304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576672 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62304.C0, PEqualNP.Outside.L_meta_62304.m0, PEqualNP.Outside.L_meta_62304.r0, by decide, PEqualNP.Outside.L_meta_62304.e0⟩
