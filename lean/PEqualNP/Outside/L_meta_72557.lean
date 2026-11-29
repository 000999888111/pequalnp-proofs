import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72557_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.or, [16, 5]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.or, [12, 18]⟩,
    ⟨.or, [11, 19]⟩
  ], 20⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_72557_aux

theorem PEqualNP.Outside.L_meta_72557 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495585 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_72557_aux.witness, PEqualNP.Outside.L_meta_72557_aux.fit, PEqualNP.Outside.L_meta_72557_aux.reads, by decide, by decide +kernel⟩
