import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 17]⟩,
    ⟨.and, [8, 18]⟩,
    ⟨.or, [4, 18]⟩,
    ⟨.or, [5, 20]⟩,
    ⟨.and, [9, 21]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [19, 25]⟩,
    ⟨.or, [22, 26]⟩,
    ⟨.or, [23, 27]⟩,
    ⟨.or, [24, 28]⟩], 29⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67058_aux

open PEqualNP.Outside.L_meta_67058_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_67058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10388492428 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
