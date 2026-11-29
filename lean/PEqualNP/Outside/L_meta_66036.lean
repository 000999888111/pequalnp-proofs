import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66036

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [19, 22]⟩], 23⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 circuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, circuit]

end PEqualNP.Outside.L_meta_66036

theorem PEqualNP.Outside.L_meta_66036 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428135 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66036.circuit, PEqualNP.Outside.L_meta_66036.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
