import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68688

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.or, [18, 8]⟩,
    ⟨.or, [19, 11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.and, [2, 16]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.and, [5, 21]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩,
    ⟨.or, [30, 26]⟩,
    ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_68688

open PEqualNP.Outside.L_meta_68688 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_68688 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16057857558 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 21 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
