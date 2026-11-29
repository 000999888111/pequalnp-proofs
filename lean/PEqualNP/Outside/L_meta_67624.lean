import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67624

open PEqualNP.CircuitLowerBounds

-- Wires 15, 19, 21 and 23 test the four rectangles covering the table.
def witness : Circuit :=
  ⟨[⟨.or, [9, 11]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [16, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [20, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [22, 10]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_67624

open PEqualNP.Outside.L_meta_67624 in
theorem PEqualNP.Outside.L_meta_67624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23634182638 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide
  · decide
