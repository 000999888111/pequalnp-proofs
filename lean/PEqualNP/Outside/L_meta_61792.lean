import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61792

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [11, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3179553 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61792

theorem PEqualNP.Outside.L_meta_61792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3179553 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61792.C0, PEqualNP.Outside.L_meta_61792.m0, PEqualNP.Outside.L_meta_61792.r0, by decide, PEqualNP.Outside.L_meta_61792.e0⟩
