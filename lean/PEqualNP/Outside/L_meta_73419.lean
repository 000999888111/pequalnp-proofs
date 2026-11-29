import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73419_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.and, [9, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [16, 6]⟩,
    ⟨.or, [17, 5]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [11, 19]⟩,
    ⟨.or, [10, 20]⟩
  ], 21⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_73419_aux

theorem PEqualNP.Outside.L_meta_73419 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616099 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73419_aux.witness, PEqualNP.Outside.L_meta_73419_aux.fit, PEqualNP.Outside.L_meta_73419_aux.reads, by decide, by decide +kernel⟩
