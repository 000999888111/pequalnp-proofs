import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62970_aux

open PEqualNP.Outside.L_meta_62970_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_62970 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767937 (5 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
