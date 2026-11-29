import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68782

open PEqualNP.CircuitLowerBounds

-- Wires 0 to 5 are row inputs, and wires 6 to 11 are column inputs.
def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [22, 8]⟩,
    ⟨.and, [3, 23]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.or, [28, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_68782

open PEqualNP.Outside.L_meta_68782 in
theorem PEqualNP.Outside.L_meta_68782 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 21 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62413198922 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
