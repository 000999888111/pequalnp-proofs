import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63650

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_63650

theorem PEqualNP.Outside.L_meta_63650 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16132391 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63650.witness, PEqualNP.Outside.L_meta_63650.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
