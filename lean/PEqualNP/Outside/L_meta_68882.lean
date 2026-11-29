import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [1, 17]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [2, 19]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 21]⟩,
    ⟨.or, [10, 22]⟩,
    ⟨.or, [11, 23]⟩,
    ⟨.and, [3, 24]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [11, 26]⟩,
    ⟨.and, [4, 27]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [10, 29]⟩,
    ⟨.or, [11, 30]⟩,
    ⟨.and, [5, 31]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [20, 33]⟩,
    ⟨.or, [25, 34]⟩,
    ⟨.or, [28, 35]⟩,
    ⟨.or, [32, 36]⟩], 37⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_68882_aux

open PEqualNP.Outside.L_meta_68882_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_68882 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 29 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59692987643 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
