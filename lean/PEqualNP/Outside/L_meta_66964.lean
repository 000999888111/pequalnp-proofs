import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66964
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [11, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_66964

theorem PEqualNP.Outside.L_meta_66964 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23163134438 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66964.C0, PEqualNP.Outside.L_meta_66964.mono, PEqualNP.Outside.L_meta_66964.reads, by decide, by decide +kernel⟩
