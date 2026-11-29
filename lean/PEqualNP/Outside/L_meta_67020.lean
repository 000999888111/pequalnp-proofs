import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67020

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.and, [5, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 23]⟩,
    ⟨.and, [4, 24]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [18, 26]⟩,
    ⟨.or, [22, 27]⟩,
    ⟨.or, [25, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_67020

open PEqualNP.Outside.L_meta_67020 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_67020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20639386471 (6 * i.val + j.val)) C) := by
  refine ⟨candidate, ?_, ?_, by decide, by decide +kernel⟩
  · intro g mem
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 18 := hj
    interval_cases j <;> simp [gateAt, candidate] at hi <;> omega
