import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67658

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [8, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [16, 9]⟩,
    ⟨.or, [17, 7]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.and, [4, 17]⟩,
    ⟨.and, [5, 19]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [26, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67658

open PEqualNP.Outside.L_meta_67658 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_67658 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63572976724 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 19 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
