import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70070

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.not, [1]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [17, 18]⟩
  ]
  output := 19

end PEqualNP.Outside.L_meta_70070

open PEqualNP.Outside.L_meta_70070 in
theorem PEqualNP.Outside.L_meta_70070 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739329 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
