import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63676_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [23, 25]⟩], 26⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_63676_aux

open PEqualNP.Outside.L_meta_63676_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_63676 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16201063 (5 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
