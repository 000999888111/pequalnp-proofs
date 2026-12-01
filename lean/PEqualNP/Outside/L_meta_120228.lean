import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120228_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [5, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120228_aux

theorem PEqualNP.Outside.L_meta_120228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427875 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120228_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120228_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
