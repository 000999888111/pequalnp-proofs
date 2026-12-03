import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133954_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [15, 18]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133954_aux

theorem PEqualNP.Outside.L_meta_133954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561317 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133954_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133954_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
