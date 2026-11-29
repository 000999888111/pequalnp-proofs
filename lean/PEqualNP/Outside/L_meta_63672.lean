import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [16, 22]⟩,
    ⟨.or, [19, 23]⟩,
    ⟨.or, [21, 24]⟩], 25⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_63672_aux

open PEqualNP.Outside.L_meta_63672_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_63672 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166118 (5 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
