import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66352

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [23, 26]⟩,
    ⟨.or, [24, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_66352

open PEqualNP.Outside.L_meta_66352 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_66352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41591281338 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 17 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
