import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120106_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120106_aux

theorem PEqualNP.Outside.L_meta_120106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398274 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120106_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120106_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
