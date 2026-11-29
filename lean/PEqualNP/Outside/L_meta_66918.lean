import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66918

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [3, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [15, 20]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩
  ]
  output := 27

end PEqualNP.Outside.L_meta_66918

open PEqualNP.Outside.L_meta_66918 in
theorem PEqualNP.Outside.L_meta_66918 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34449400618 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
