import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63540

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 circuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, circuit]

end PEqualNP.Outside.L_meta_63540

theorem PEqualNP.Outside.L_meta_63540 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030946 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63540.circuit, PEqualNP.Outside.L_meta_63540.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
