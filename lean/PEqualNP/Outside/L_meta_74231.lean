import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74231_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [4, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [5, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74231_aux

theorem PEqualNP.Outside.L_meta_74231 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080739 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74231_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74231_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
