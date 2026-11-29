import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64760

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [22, 19]⟩
  ]
  output := 23

end PEqualNP.Outside.L_meta_64760

open PEqualNP.Outside.L_meta_64760 in
theorem PEqualNP.Outside.L_meta_64760 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325667 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
