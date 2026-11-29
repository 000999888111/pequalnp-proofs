import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68484

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 20]⟩,
    ⟨.or, [9, 21]⟩,
    ⟨.and, [5, 22]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 24]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [23, 28]⟩,
    ⟨.or, [27, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_68484

open PEqualNP.Outside.L_meta_68484 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_68484 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17042749091 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 19 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
