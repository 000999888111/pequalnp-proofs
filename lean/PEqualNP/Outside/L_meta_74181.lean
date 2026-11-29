import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74181_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_74181_aux

theorem PEqualNP.Outside.L_meta_74181 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26992111 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74181_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74181_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
