import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74233_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_74233_aux

theorem PEqualNP.Outside.L_meta_74233 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080741 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74233_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74233_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
