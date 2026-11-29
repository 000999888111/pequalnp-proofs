import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74033_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_74033_aux

theorem PEqualNP.Outside.L_meta_74033 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922446 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74033_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74033_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
