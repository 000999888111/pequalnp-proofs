import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71066
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [9, 16]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [24, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩], 28⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_71066

theorem PEqualNP.Outside.L_meta_71066 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_71066.C0, PEqualNP.Outside.L_meta_71066.mono, PEqualNP.Outside.L_meta_71066.reads, by decide, by decide +kernel⟩
