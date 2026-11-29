import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62000

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [1, 5]⟩,
    ⟨.and, [16, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [4, 20]⟩,
    ⟨.or, [0, 13]⟩, ⟨.or, [22, 15]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_62000

theorem PEqualNP.Outside.L_meta_62000 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34832128255 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62000.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_62000.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
