import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120130_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120130_aux

theorem PEqualNP.Outside.L_meta_120130 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400718 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120130_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120130_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
