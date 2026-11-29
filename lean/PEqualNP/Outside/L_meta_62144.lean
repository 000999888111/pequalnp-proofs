import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62144

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
  ⟨.or, [0, 5]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [13, 10]⟩,
  ⟨.and, [12, 14]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.or, [8, 16]⟩,
  ⟨.and, [1, 17]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.and, [2, 19]⟩,
  ⟨.and, [3, 7]⟩,
  ⟨.or, [7, 16]⟩,
  ⟨.and, [4, 22]⟩,
  ⟨.or, [15, 18]⟩,
  ⟨.or, [20, 21]⟩,
  ⟨.or, [24, 25]⟩,
  ⟨.or, [26, 23]⟩
  ], 27⟩

lemma reads : NestedCover.ReadsBack 12 witness := by
  intro j hj i hi
  have hj' : j < 16 := by simpa [witness] using hj
  interval_cases j <;> simp [NestedCover.gateAt, witness] at hi ⊢ <;> omega

end PEqualNP.Outside.L_meta_62144

open PEqualNP.Outside.L_meta_62144

theorem PEqualNP.Outside.L_meta_62144 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21106461459 (6 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, reads, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
  · decide +kernel
