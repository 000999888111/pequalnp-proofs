import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68506
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [22, 18]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_68506

theorem PEqualNP.Outside.L_meta_68506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58549554169 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68506.C0, PEqualNP.Outside.L_meta_68506.mono, PEqualNP.Outside.L_meta_68506.reads, by decide, by decide +kernel⟩
