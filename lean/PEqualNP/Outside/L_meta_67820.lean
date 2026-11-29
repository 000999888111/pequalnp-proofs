import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67820

open PEqualNP.CircuitLowerBounds

def circuit : Circuit where
  gates := [
    -- Wires 12 and 13 select column sets {2, 5} and {0, 3}.
    ⟨.or, [8, 11]⟩, ⟨.or, [6, 9]⟩,
    -- Wire 15 selects columns {1, 2, 4} for rows 0 and 5.
    ⟨.or, [7, 8]⟩, ⟨.or, [14, 10]⟩,
    ⟨.or, [15, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [17, 10]⟩,
    ⟨.or, [12, 9]⟩, ⟨.or, [15, 6]⟩,
    -- Each row wire is paired with its accepted columns.
    ⟨.and, [0, 16]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 13]⟩,
    ⟨.and, [3, 18]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 20]⟩,
    ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 28]⟩, ⟨.or, [29, 30]⟩]
  output := 31

end PEqualNP.Outside.L_meta_67820

open PEqualNP.Outside.L_meta_67820

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_67820 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25450287222 (6 * i.val + j.val)) C := by
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
