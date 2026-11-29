import PEqualNP.Defs

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_70502 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16100583 (5 * i.val + j.val)) C := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [15]⟩], 16⟩
  refine ⟨C, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · intro j hj i hi
    change j < 7 at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C] at hi ⊢ <;> omega
  · unfold PEqualNP.Represents.Represents
    decide +kernel
