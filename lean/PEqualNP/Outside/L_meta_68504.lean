import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.and, [1, 18]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.and, [2, 21]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [3, 23]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [4, 25]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 27]⟩,
    ⟨.and, [5, 28]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [22, 30]⟩,
    ⟨.or, [24, 31]⟩,
    ⟨.or, [26, 32]⟩,
    ⟨.or, [29, 33]⟩], 34⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_68504_aux

open PEqualNP.Outside.L_meta_68504_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_68504 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27174815135 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
