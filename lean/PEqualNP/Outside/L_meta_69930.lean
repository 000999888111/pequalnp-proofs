import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9605219 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4,8]⟩, ⟨.not, [2]⟩, ⟨.and, [5,11]⟩, ⟨.or, [0,1]⟩, ⟨.and, [6,13]⟩, ⟨.or, [2,3]⟩, ⟨.and, [7,15]⟩, ⟨.or, [14,16]⟩, ⟨.or, [12,17]⟩, ⟨.or, [10,18]⟩], 19⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  all_goals dsimp only [C]; decide +kernel
