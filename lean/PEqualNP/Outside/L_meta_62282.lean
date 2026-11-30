import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62282

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [14, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573603 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62282

theorem PEqualNP.Outside.L_meta_62282 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573603 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62282.C0, PEqualNP.Outside.L_meta_62282.m0, PEqualNP.Outside.L_meta_62282.r0, by decide, PEqualNP.Outside.L_meta_62282.e0⟩
