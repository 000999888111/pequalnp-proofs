import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116038_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116038_aux

theorem PEqualNP.Outside.L_meta_116038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235815 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116038_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116038_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
