import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120014
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
    ⟨.or, [9, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.or, [18, 15]⟩], 19⟩

end PEqualNP.Outside.L_meta_120014

theorem PEqualNP.Outside.L_meta_120014 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193573 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120014.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_120014.witness, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj
    change j < 10 at hj
    interval_cases j <;> decide
  · decide +kernel
