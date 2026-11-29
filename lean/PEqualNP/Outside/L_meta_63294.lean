import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63294

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [13, 4]⟩,
    ⟨.and, [14, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 19]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_63294

theorem PEqualNP.Outside.L_meta_63294 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14002406 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_63294.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_63294.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
