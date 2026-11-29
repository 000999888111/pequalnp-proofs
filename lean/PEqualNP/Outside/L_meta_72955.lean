import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72955_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [16, 8]⟩,
    ⟨.and, [17, 0]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [19, 1]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [15, 21]⟩,
    ⟨.or, [11, 22]⟩
  ], 23⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_72955_aux

theorem PEqualNP.Outside.L_meta_72955 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614127 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_72955_aux.witness, PEqualNP.Outside.L_meta_72955_aux.fit, PEqualNP.Outside.L_meta_72955_aux.reads, by decide, by decide +kernel⟩
