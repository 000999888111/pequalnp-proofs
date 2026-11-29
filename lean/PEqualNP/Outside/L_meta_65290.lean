import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [4, 19]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 21]⟩,
    ⟨.or, [18, 22]⟩,
    ⟨.or, [20, 23]⟩], 24⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_65290_aux

open PEqualNP.Outside.L_meta_65290_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_65290 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447143 (5 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
