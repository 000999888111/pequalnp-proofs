import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67836

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [18, 7]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67231034750 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_67836

theorem PEqualNP.Outside.L_meta_67836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67231034750 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67836.C0, PEqualNP.Outside.L_meta_67836.m0, PEqualNP.Outside.L_meta_67836.r0, by decide, PEqualNP.Outside.L_meta_67836.e0⟩
