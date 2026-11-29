import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62405

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_62405

theorem PEqualNP.Outside.L_meta_62405 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8623201 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62405.witness, PEqualNP.Outside.L_meta_62405.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
