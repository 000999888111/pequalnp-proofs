import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80954

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [12, 21]⟩, ⟨GateOp.and, [2, 20]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3686755285 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80954

theorem PEqualNP.Outside.L_meta_80954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3686755285 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80954.C0, PEqualNP.Outside.L_meta_80954.m0, PEqualNP.Outside.L_meta_80954.r0, by decide, PEqualNP.Outside.L_meta_80954.e0⟩
