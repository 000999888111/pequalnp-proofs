import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66818_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 19]⟩,
    ⟨.and, [9, 20]⟩,
    ⟨.or, [2, 19]⟩,
    ⟨.or, [3, 22]⟩,
    ⟨.and, [10, 23]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 25]⟩,
    ⟨.and, [11, 26]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [21, 28]⟩,
    ⟨.or, [24, 29]⟩,
    ⟨.or, [27, 30]⟩], 31⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66818_aux

open PEqualNP.Outside.L_meta_66818_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_66818 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40471961117 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
