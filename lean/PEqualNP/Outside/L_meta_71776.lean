import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71776_aux
open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [17]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [5, 20]⟩,
    ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_71776_aux

open PEqualNP.Outside.L_meta_71776_aux in
theorem PEqualNP.Outside.L_meta_71776 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495719 (5 * i.val + j.val)) C) := by
  refine ⟨circuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
