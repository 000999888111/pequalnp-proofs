import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69114

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [8, 9]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 18]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 22]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [10, 24]⟩,
    ⟨.and, [23, 25]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [26, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_69114

open PEqualNP.Outside.L_meta_69114 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_69114 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51285551318 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 18 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
