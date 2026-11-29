import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75100 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006887 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.not, [8]⟩,
        ⟨.or,  [3, 5]⟩,
        ⟨.and, [0, 10]⟩,
        ⟨.not, [9]⟩,
        ⟨.or,  [11, 12]⟩,
        ⟨.and, [13, 14]⟩,
        ⟨.or,  [4, 8]⟩,
        ⟨.or,  [1, 2]⟩,
        ⟨.or,  [4, 17]⟩,
        ⟨.and, [16, 18]⟩,
        ⟨.or,  [15, 19]⟩
      ]
      output := 20 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide⟩
  · intro j hj i hi
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi; omega
    | n + 11 => simp [C] at hj
  · decide
  · decide
