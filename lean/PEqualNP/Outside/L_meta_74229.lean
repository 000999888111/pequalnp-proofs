import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74229_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74229_aux

theorem PEqualNP.Outside.L_meta_74229 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080737 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74229_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74229_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
