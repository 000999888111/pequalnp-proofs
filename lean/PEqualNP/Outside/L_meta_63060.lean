import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63060

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [14, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771104 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63060

theorem PEqualNP.Outside.L_meta_63060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771104 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63060.C0, PEqualNP.Outside.L_meta_63060.m0, PEqualNP.Outside.L_meta_63060.r0, by decide, PEqualNP.Outside.L_meta_63060.e0⟩
