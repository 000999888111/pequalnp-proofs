import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67016

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.and, [6, 17]⟩,
    ⟨.and, [8, 18]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [7, 19]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [22, 26]⟩,
    ⟨.or, [23, 27]⟩], 28⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_67016

theorem PEqualNP.Outside.L_meta_67016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50042077139 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67016.witness, PEqualNP.Outside.L_meta_67016.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
