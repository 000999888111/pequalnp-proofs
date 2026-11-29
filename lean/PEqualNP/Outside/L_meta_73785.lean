import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73785_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.and, [9, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.or, [10, 18]⟩
  ], 19⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_73785_aux

theorem PEqualNP.Outside.L_meta_73785 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624611 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73785_aux.witness, PEqualNP.Outside.L_meta_73785_aux.fit, PEqualNP.Outside.L_meta_73785_aux.reads, by decide, by decide +kernel⟩
