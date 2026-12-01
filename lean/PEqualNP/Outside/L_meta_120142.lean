import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120142_aux

def circ : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_120142_aux

theorem PEqualNP.Outside.L_meta_120142 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400815 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120142_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120142_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
