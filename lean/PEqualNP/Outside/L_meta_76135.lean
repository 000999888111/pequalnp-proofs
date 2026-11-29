import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76135

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
    ⟨.or, [7, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [6, 14]⟩,
    ⟨.or, [8, 11]⟩, ⟨.or, [16, 12]⟩,
    ⟨.or, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [18, 19]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.and, [0, 12]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 17]⟩,
    ⟨.and, [3, 14]⟩, ⟨.and, [4, 20]⟩, ⟨.and, [5, 21]⟩,
    ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 27]⟩,
    ⟨.or, [28, 29]⟩, ⟨.or, [31, 30]⟩], 32⟩

private theorem witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_76135

open PEqualNP.Outside.L_meta_76135 in
theorem PEqualNP.Outside.L_meta_76135 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65895385816 (6 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, witnessReadsBack, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
