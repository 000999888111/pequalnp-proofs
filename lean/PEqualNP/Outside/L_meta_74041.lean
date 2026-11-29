import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74041_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74041_aux

theorem PEqualNP.Outside.L_meta_74041 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922478 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74041_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74041_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
