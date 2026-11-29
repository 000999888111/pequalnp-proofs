import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64704_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [22, 19]⟩], 23⟩

lemma monotone : Monotone2 circuit := by
  simp [Monotone2, circuit]

end PEqualNP.Outside.L_meta_64704_aux

open PEqualNP.Outside.L_meta_64704_aux

theorem PEqualNP.Outside.L_meta_64704 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323553 (5 * i.val + j.val)) C) := by
  exact ⟨circuit, monotone, by decide, by decide, by decide +kernel⟩
