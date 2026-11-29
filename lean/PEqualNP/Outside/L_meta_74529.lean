import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74529_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [5, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_74529_aux

theorem PEqualNP.Outside.L_meta_74529 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143907 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74529_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74529_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
