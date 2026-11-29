import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73387

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.not, [15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624615 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_73387

theorem PEqualNP.Outside.L_meta_73387 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624615 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73387.C0, PEqualNP.Outside.L_meta_73387.m0, PEqualNP.Outside.L_meta_73387.r0, by decide, PEqualNP.Outside.L_meta_73387.e0⟩
