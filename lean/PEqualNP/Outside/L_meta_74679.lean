import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74679_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74679_aux

theorem PEqualNP.Outside.L_meta_74679 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541743 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74679_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74679_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
