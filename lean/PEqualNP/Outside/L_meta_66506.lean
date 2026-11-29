import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66506
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [7, 10]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.or, [19, 7]⟩,
    ⟨.and, [2, 20]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [22, 9]⟩,
    ⟨.or, [23, 8]⟩,
    ⟨.and, [3, 24]⟩,
    ⟨.or, [18, 9]⟩,
    ⟨.and, [4, 26]⟩,
    ⟨.and, [5, 19]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [29, 21]⟩,
    ⟨.or, [30, 25]⟩,
    ⟨.or, [31, 27]⟩,
    ⟨.or, [32, 28]⟩], 33⟩

theorem shape : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66506

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_66506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53309027102 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66506.witness, PEqualNP.Outside.L_meta_66506.shape, by decide +kernel, by decide, by decide +kernel⟩
