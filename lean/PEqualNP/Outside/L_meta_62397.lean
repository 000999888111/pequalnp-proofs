import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62397

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [16, 18]⟩], 19⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_62397

theorem PEqualNP.Outside.L_meta_62397 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8622177 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62397.witness, PEqualNP.Outside.L_meta_62397.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
