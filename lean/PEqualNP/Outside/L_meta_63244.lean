import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63244

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [5, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999137 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63244

theorem PEqualNP.Outside.L_meta_63244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999137 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63244.C0, PEqualNP.Outside.L_meta_63244.m0, PEqualNP.Outside.L_meta_63244.r0, by decide, PEqualNP.Outside.L_meta_63244.e0⟩
