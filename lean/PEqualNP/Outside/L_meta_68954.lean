import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68954

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [2, 24]⟩,
    ⟨.or, [16, 25]⟩,
    ⟨.or, [20, 26]⟩,
    ⟨.or, [23, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_68954

open PEqualNP.Outside.L_meta_68954 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_68954 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48339613558 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 17 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
