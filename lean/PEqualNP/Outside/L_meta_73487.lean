import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73487_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [2, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73487_aux

open PEqualNP.Outside.L_meta_73487_aux in
theorem PEqualNP.Outside.L_meta_73487 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620129 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
