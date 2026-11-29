import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74221_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_74221_aux

theorem PEqualNP.Outside.L_meta_74221 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28108527 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74221_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74221_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
