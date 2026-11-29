import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74219_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_74219_aux

theorem PEqualNP.Outside.L_meta_74219 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28107503 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74219_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74219_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
