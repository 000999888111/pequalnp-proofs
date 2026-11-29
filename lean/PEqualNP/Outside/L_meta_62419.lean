import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62419_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [0, 11]⟩,
    ⟨.or, [10, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_62419_aux

theorem PEqualNP.Outside.L_meta_62419 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625249 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62419_aux.witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_62419_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
