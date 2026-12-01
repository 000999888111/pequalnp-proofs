import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_123363 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
