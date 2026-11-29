import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195686 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or,  [2, 4]⟩,
        ⟨.and, [5, 10]⟩,
        ⟨.or,  [5, 6]⟩,
        ⟨.or,  [2, 3]⟩,
        ⟨.or,  [4, 7]⟩,
        ⟨.or,  [3, 11]⟩,
        ⟨.or,  [0, 1]⟩,
        ⟨.or,  [9, 16]⟩,
        ⟨.or,  [6, 14]⟩,
        ⟨.or,  [1, 15]⟩,
        ⟨.and, [12, 19]⟩,
        ⟨.and, [8, 13]⟩,
        ⟨.and, [17, 18]⟩,
        ⟨.or,  [20, 22]⟩,
        ⟨.or,  [21, 23]⟩
      ]
      output := 24 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide⟩
  · intro j hj i hi
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi; omega
    | n + 15 => simp [C] at hj
  · decide
  · decide
