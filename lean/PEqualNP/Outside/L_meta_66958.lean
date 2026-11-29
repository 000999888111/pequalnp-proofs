import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66958

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.or, [18, 0]⟩,
    ⟨.or, [19, 1]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.and, [8, 18]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.and, [11, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 28]⟩,
    ⟨.or, [30, 29]⟩
  ]
  output := 31

end PEqualNP.Outside.L_meta_66958

open PEqualNP.Outside.L_meta_66958 in
theorem PEqualNP.Outside.L_meta_66958 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 23 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56628235433 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
