import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70443

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.not, [0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [18, 19]⟩
  ]
  output := 20

end PEqualNP.Outside.L_meta_70443

open PEqualNP.Outside.L_meta_70443 in
theorem PEqualNP.Outside.L_meta_70443 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030914 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
