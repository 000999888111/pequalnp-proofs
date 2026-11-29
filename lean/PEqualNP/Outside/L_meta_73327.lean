import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73327_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.and, [16, 2]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [18, 8]⟩,
    ⟨.and, [19, 0]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [17, 22]⟩,
    ⟨.or, [15, 23]⟩,
    ⟨.or, [12, 24]⟩
  ], 25⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_73327_aux

theorem PEqualNP.Outside.L_meta_73327 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776815 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73327_aux.witness, PEqualNP.Outside.L_meta_73327_aux.fit, PEqualNP.Outside.L_meta_73327_aux.reads, by decide, by decide +kernel⟩
