import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69781

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [14, 17]⟩
  ]
  output := 18

end PEqualNP.Outside.L_meta_69781

open PEqualNP.Outside.L_meta_69781 in
theorem PEqualNP.Outside.L_meta_69781 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7474209 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
