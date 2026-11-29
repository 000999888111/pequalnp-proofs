import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70898_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 17]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_70898_aux

theorem PEqualNP.Outside.L_meta_70898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44973562171 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70898_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70898_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
