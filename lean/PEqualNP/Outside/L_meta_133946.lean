import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133946_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.not, [21]⟩], 22⟩

end PEqualNP.Outside.L_meta_133946_aux

theorem PEqualNP.Outside.L_meta_133946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560293 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133946_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133946_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
