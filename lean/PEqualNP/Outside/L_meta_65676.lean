import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65676

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 17]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [20, 21]⟩
  ]
  output := 22

end PEqualNP.Outside.L_meta_65676

open PEqualNP.Outside.L_meta_65676 in
theorem PEqualNP.Outside.L_meta_65676 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362435 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
