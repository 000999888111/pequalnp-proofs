import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63206

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_63206

open PEqualNP.Outside.L_meta_63206 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_63206 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950755 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 11 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
