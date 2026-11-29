import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62425

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_62425

theorem PEqualNP.Outside.L_meta_62425 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625315 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62425.witness, PEqualNP.Outside.L_meta_62425.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
