import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63872

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [0, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_63872

open PEqualNP.Outside.L_meta_63872 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_63872 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078435 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 12 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
