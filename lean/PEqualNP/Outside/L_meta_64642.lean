import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64642

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_64642

open PEqualNP.Outside.L_meta_64642 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_64642 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299106 (5 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 12 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
