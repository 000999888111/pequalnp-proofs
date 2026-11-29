import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65336_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [16, 4]⟩,
    ⟨.and, [17, 9]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65336_aux

open PEqualNP.Outside.L_meta_65336_aux

theorem PEqualNP.Outside.L_meta_65336 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448295 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 14 at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness]
