import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67414
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.and, [7, 18]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_67414

theorem PEqualNP.Outside.L_meta_67414 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46330813643 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67414.C0, PEqualNP.Outside.L_meta_67414.mono, PEqualNP.Outside.L_meta_67414.reads, by decide, by decide +kernel⟩
