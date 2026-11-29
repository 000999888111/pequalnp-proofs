import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70003

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩
  ]
  output := 20

end PEqualNP.Outside.L_meta_70003

open PEqualNP.Outside.L_meta_70003 in
theorem PEqualNP.Outside.L_meta_70003 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672834 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
