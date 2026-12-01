import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120164_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [5, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120164_aux

theorem PEqualNP.Outside.L_meta_120164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290791 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120164_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120164_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
