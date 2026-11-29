import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70485

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.not, [0]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [19, 20]⟩
  ]
  output := 21

end PEqualNP.Outside.L_meta_70485

open PEqualNP.Outside.L_meta_70485 in
theorem PEqualNP.Outside.L_meta_70485 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096418 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
