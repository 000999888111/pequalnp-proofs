import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64352

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 19]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.or, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64352

open PEqualNP.Outside.L_meta_64352 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_64352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193537 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 13 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
