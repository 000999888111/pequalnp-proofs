import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72929

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [21, 17]⟩,
    ⟨.or, [22, 18]⟩,
    ⟨.or, [23, 19]⟩,
    ⟨.or, [24, 20]⟩], 25⟩

theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g mem
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72929

theorem PEqualNP.Outside.L_meta_72929 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612007 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72929.witness, PEqualNP.Outside.L_meta_72929.witness_monotone, ?_, ?_, ?_⟩ <;> decide
