import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 18]⟩,
    ⟨.or, [11, 19]⟩,
    ⟨.and, [2, 20]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [11, 22]⟩,
    ⟨.and, [3, 23]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [10, 25]⟩,
    ⟨.and, [4, 26]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 28]⟩,
    ⟨.or, [10, 29]⟩,
    ⟨.or, [11, 30]⟩,
    ⟨.and, [5, 31]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.or, [21, 33]⟩,
    ⟨.or, [24, 34]⟩,
    ⟨.or, [27, 35]⟩,
    ⟨.or, [32, 36]⟩], 37⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66618_aux

open PEqualNP.Outside.L_meta_66618_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_66618 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65895385816 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide, by decide +kernel⟩
