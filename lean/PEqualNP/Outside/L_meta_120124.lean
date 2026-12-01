import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120124_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120124_aux

theorem PEqualNP.Outside.L_meta_120124 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398703 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120124_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120124_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
