import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133958_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_133958_aux

theorem PEqualNP.Outside.L_meta_133958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563429 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133958_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133958_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
