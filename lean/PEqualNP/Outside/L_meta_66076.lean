import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66076

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.or, [8, 18]⟩,
    ⟨.and, [3, 19]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.and, [4, 21]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [16, 23]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [22, 25]⟩], 26⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 circuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, circuit]

end PEqualNP.Outside.L_meta_66076

theorem PEqualNP.Outside.L_meta_66076 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20429221 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66076.circuit, PEqualNP.Outside.L_meta_66076.monotone,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
