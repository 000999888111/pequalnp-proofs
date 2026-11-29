import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68670

def columnCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.or, [23, 19]⟩,
    ⟨.or, [24, 20]⟩,
    ⟨.or, [25, 21]⟩,
    ⟨.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_68670

open PEqualNP.Outside.L_meta_68670

theorem PEqualNP.Outside.L_meta_68670 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47134665228 (6 * i.val + j.val)) C := by
  refine ⟨columnCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [columnCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 16 at hj
    interval_cases j <;> decide
