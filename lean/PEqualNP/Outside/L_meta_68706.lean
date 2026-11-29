import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68706
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.and, [9, 17]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_68706

theorem PEqualNP.Outside.L_meta_68706 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11271069740 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68706.C0, PEqualNP.Outside.L_meta_68706.mono, PEqualNP.Outside.L_meta_68706.reads, by decide, by decide +kernel⟩
