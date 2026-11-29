import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62098

open PEqualNP.CircuitLowerBounds

private def witness : Circuit where
  gates := [
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.and, [4, 19]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 24]⟩]
  output := 28

private theorem witnessMonotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  have bounded : ∀ j : Fin 17,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs,
        i < 12 + j.val := by decide +kernel
  intro j hj
  exact bounded ⟨j, hj⟩

private theorem witnessRepresents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 897168408 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_62098

theorem PEqualNP.Outside.L_meta_62098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 897168408 (6 * i.val + j.val)) C := by
  open PEqualNP.Outside.L_meta_62098 in
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide, witnessRepresents⟩
