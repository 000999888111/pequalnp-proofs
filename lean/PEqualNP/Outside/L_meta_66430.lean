import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [5, 22]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.or, [18, 24]⟩,
    ⟨.or, [19, 25]⟩,
    ⟨.or, [21, 26]⟩,
    ⟨.or, [23, 27]⟩], 28⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66430_aux

open PEqualNP.Outside.L_meta_66430_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_66430 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20991216337 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
