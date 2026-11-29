import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74225_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [5, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74225_aux

theorem PEqualNP.Outside.L_meta_74225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080673 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74225_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74225_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
