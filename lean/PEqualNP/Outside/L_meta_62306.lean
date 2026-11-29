import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62306

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [5, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62306

theorem PEqualNP.Outside.L_meta_62306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62306.C0, PEqualNP.Outside.L_meta_62306.m0, PEqualNP.Outside.L_meta_62306.r0, by decide, PEqualNP.Outside.L_meta_62306.e0⟩
