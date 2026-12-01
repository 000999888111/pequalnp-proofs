import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120126_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120126_aux

theorem PEqualNP.Outside.L_meta_120126 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399727 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120126_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120126_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
