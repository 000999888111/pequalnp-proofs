import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80844

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [6, 8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 18]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.and, [14, 20]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80844

open PEqualNP.Outside.L_meta_80844 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_80844 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42135803255 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 15 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
