import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80982

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [22, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_80982

open PEqualNP.Outside.L_meta_80982 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_80982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19280968448 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 14 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
