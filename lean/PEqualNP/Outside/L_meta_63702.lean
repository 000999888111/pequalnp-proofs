import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63702

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.and, [0, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [14, 19]⟩,
    ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_63702

open PEqualNP.Outside.L_meta_63702 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_63702 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225378 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 12 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
