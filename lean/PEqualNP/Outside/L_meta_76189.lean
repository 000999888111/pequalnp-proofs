import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76189_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [14, 19]⟩, ⟨.and, [15, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_76189_aux

theorem PEqualNP.Outside.L_meta_76189 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76189_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76189_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
