import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74223_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74223_aux

theorem PEqualNP.Outside.L_meta_74223 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080609 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74223_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74223_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
