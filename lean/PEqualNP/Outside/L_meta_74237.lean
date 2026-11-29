import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74237_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [5, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74237_aux

theorem PEqualNP.Outside.L_meta_74237 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080801 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74237_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74237_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
