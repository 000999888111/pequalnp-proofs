import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63056

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771045 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63056

theorem PEqualNP.Outside.L_meta_63056 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771045 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63056.C0, PEqualNP.Outside.L_meta_63056.m0, PEqualNP.Outside.L_meta_63056.r0, by decide, PEqualNP.Outside.L_meta_63056.e0⟩
