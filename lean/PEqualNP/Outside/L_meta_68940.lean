import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_68940_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_68940_aux

theorem PEqualNP.Outside.L_meta_68940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60509339646 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68940_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_68940_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
