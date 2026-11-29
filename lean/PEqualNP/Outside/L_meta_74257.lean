import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74257_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [22, 7]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_74257_aux

theorem PEqualNP.Outside.L_meta_74257 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74257_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74257_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
