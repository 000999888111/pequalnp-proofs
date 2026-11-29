import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67776

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [10, 26]⟩,
    ⟨.or, [23, 27]⟩], 28⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_67776

theorem PEqualNP.Outside.L_meta_67776 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53141788059 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67776.witness, PEqualNP.Outside.L_meta_67776.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
