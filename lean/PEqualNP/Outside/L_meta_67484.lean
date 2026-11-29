import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67484

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [16, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [12, 18]⟩,
    ⟨.and, [6, 19]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.or, [29, 28]⟩
  ]
  output := 30

end PEqualNP.Outside.L_meta_67484

open PEqualNP.Outside.L_meta_67484 in
theorem PEqualNP.Outside.L_meta_67484 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 24 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5938294397 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
