import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69997
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [18, 15]⟩,
    ⟨.or, [19, 17]⟩], 20⟩

theorem shape : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69997

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_69997 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672769 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_69997.witness, PEqualNP.Outside.L_meta_69997.shape, by decide +kernel, by decide, by decide +kernel⟩
