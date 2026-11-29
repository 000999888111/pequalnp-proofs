import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74011_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [14, 22]⟩,
    ⟨.or, [11, 23]⟩
  ], 24⟩

lemma fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_74011_aux

theorem PEqualNP.Outside.L_meta_74011 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25937387 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_74011_aux.witness, PEqualNP.Outside.L_meta_74011_aux.fit, PEqualNP.Outside.L_meta_74011_aux.reads, by decide, by decide +kernel⟩
