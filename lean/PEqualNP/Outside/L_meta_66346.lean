import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66346
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_66346

theorem PEqualNP.Outside.L_meta_66346 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8882701836 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66346.C0, PEqualNP.Outside.L_meta_66346.mono, PEqualNP.Outside.L_meta_66346.reads, by decide, by decide +kernel⟩
