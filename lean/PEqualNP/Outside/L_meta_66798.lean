import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66798
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_66798

theorem PEqualNP.Outside.L_meta_66798 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 337838166 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66798.C0, PEqualNP.Outside.L_meta_66798.mono, PEqualNP.Outside.L_meta_66798.reads, by decide, by decide +kernel⟩
