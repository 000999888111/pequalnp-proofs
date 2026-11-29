import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72579
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_72579

theorem PEqualNP.Outside.L_meta_72579 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495719 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72579.C0, PEqualNP.Outside.L_meta_72579.mono, PEqualNP.Outside.L_meta_72579.reads, by decide, by decide +kernel⟩
