import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74589_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [16, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74589_aux

theorem PEqualNP.Outside.L_meta_74589 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213999 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74589_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74589_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
