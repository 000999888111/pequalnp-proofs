import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65394
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_65394

theorem PEqualNP.Outside.L_meta_65394 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290724 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65394.C0, PEqualNP.Outside.L_meta_65394.mono, PEqualNP.Outside.L_meta_65394.reads, by decide, by decide +kernel⟩
