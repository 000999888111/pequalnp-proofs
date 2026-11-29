import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80948

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.and, [2, 16]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.and, [5, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [23, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_80948

open PEqualNP.Outside.L_meta_80948 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_80948 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20409450883 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 16 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
