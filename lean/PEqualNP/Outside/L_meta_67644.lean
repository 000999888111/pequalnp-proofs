import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67644

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.and, [1, 19]⟩,
    ⟨.and, [2, 18]⟩,
    ⟨.and, [3, 20]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [25, 28]⟩,
    ⟨.or, [5, 29]⟩], 30⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_67644

theorem PEqualNP.Outside.L_meta_67644 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67846389155 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67644.witness, PEqualNP.Outside.L_meta_67644.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
