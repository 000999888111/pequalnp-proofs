import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66344

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
  ⟨.or, [6, 11]⟩,
  ⟨.or, [12, 9]⟩,
  ⟨.or, [13, 10]⟩,
  ⟨.and, [1, 11]⟩,
  ⟨.and, [2, 14]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [3, 17]⟩,
  ⟨.and, [4, 12]⟩,
  ⟨.and, [5, 10]⟩,
  ⟨.or, [15, 16]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.or, [23, 20]⟩
  ], 24⟩

lemma reads : NestedCover.ReadsBack 12 witness := by
  intro j hj i hi
  have hj' : j < 13 := by simpa [witness] using hj
  interval_cases j <;> simp [NestedCover.gateAt, witness] at hi ⊢ <;> omega

end PEqualNP.Outside.L_meta_66344

open PEqualNP.Outside.L_meta_66344

theorem PEqualNP.Outside.L_meta_66344 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, reads, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · decide +kernel
  · decide +kernel
