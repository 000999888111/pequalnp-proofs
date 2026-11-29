import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64452

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [17, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64452

open PEqualNP.Outside.L_meta_64452 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_64452 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263266 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 14 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
