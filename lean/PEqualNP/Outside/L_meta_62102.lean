import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62102

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [1, 17]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 19]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [5, 22]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 23]⟩], 27⟩

private theorem witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_62102

open PEqualNP.Outside.L_meta_62102 in
theorem PEqualNP.Outside.L_meta_62102 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6107447212 (6 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, witnessReadsBack, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
