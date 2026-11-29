import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74105

def circuit : PEqualNP.CircuitLowerBounds.Circuit := {
  gates := [
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [17, 16]⟩,
    ⟨.or, [19, 15]⟩,
    ⟨.or, [20, 5]⟩,
    ⟨.or, [21, 18]⟩]
  output := 22
}

end PEqualNP.Outside.L_meta_74105

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_74105 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983715 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74105.circuit, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_74105.circuit]
  · have h : ∀ j : Fin 13,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt
          PEqualNP.Outside.L_meta_74105.circuit j.val).inputs,
          i < 10 + j.val := by decide
    intro j hj
    exact h ⟨j, hj⟩
  · decide
