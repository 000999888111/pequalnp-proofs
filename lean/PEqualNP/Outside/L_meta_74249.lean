import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74249_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74249_aux

theorem PEqualNP.Outside.L_meta_74249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080935 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74249_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74249_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
