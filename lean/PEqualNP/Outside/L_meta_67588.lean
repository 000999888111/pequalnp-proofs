import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67588
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.and, [10, 19]⟩, ⟨GateOp.and, [11, 20]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩, ⟨GateOp.or, [30, 26]⟩], 31⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_67588

theorem PEqualNP.Outside.L_meta_67588 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59588652306 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67588.C0, PEqualNP.Outside.L_meta_67588.mono, PEqualNP.Outside.L_meta_67588.reads, by decide, by decide +kernel⟩
