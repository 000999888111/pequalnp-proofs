import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62421

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_62421

theorem PEqualNP.Outside.L_meta_62421 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625251 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62421.witness, PEqualNP.Outside.L_meta_62421.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
