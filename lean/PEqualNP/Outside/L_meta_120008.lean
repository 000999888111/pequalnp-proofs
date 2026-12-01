import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120008_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [4]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120008_aux

theorem PEqualNP.Outside.L_meta_120008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193507 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120008_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120008_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
