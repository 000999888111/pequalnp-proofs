import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67838

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [16, 4]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [28, 27]⟩
  ]
  output := 29

end PEqualNP.Outside.L_meta_67838

open PEqualNP.Outside.L_meta_67838 in
theorem PEqualNP.Outside.L_meta_67838 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 19 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4828308229 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
