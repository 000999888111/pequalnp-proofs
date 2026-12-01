import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120116_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120116_aux

theorem PEqualNP.Outside.L_meta_120116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398439 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120116_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120116_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
