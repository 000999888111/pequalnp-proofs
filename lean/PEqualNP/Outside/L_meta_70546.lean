import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70546 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228579 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3,4]⟩, ⟨.or, [1,10]⟩, ⟨.and, [7,11]⟩, ⟨.or, [5,6]⟩, ⟨.not, [2]⟩, ⟨.and, [13,14]⟩, ⟨.or, [2,10]⟩, ⟨.and, [8,16]⟩, ⟨.or, [15,17]⟩, ⟨.or, [12,18]⟩], 19⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  all_goals dsimp only [C]; decide +kernel
