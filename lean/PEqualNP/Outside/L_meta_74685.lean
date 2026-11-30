import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74685_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74685_aux

theorem PEqualNP.Outside.L_meta_74685 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74685_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74685_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
