import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74185_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [13, 20]⟩, ⟨.and, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74185_aux

theorem PEqualNP.Outside.L_meta_74185 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27056847 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74185_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74185_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
