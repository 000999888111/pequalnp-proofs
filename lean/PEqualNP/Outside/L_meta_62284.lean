import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62284

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573635 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62284

theorem PEqualNP.Outside.L_meta_62284 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573635 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62284.C0, PEqualNP.Outside.L_meta_62284.m0, PEqualNP.Outside.L_meta_62284.r0, by decide, PEqualNP.Outside.L_meta_62284.e0⟩
