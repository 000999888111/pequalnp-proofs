import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74235_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74235_aux

theorem PEqualNP.Outside.L_meta_74235 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74235_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74235_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
