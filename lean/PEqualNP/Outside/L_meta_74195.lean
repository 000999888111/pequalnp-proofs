import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74195_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74195_aux

theorem PEqualNP.Outside.L_meta_74195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057643 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74195_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74195_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
