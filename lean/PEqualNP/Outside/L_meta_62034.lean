import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62034

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [1, 7]⟩,
    ⟨.or, [6, 0]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 4]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [18, 6]⟩, ⟨.or, [19, 9]⟩,
    ⟨.or, [20, 11]⟩, ⟨.and, [17, 21]⟩,
    ⟨.and, [2, 7]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [24, 23]⟩], 25⟩

private theorem witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_62034

open PEqualNP.Outside.L_meta_62034 in
theorem PEqualNP.Outside.L_meta_62034 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1799365702 (6 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, witnessReadsBack, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
