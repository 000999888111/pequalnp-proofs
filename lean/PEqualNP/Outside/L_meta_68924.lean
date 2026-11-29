import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68924_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [18, 9]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [21, 17]⟩,
    ⟨.or, [22, 19]⟩,
    ⟨.or, [23, 20]⟩], 24⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_68924_aux

theorem PEqualNP.Outside.L_meta_68924 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10029609059 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68924_aux.witness, PEqualNP.Outside.L_meta_68924_aux.monotone, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
