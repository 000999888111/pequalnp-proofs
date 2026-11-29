import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62072
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [13, 5]⟩,
  ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.or, [17, 4]⟩,
  ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [6, 14]⟩,
  ⟨GateOp.and, [21, 18]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [9, 20]⟩, ⟨GateOp.and, [11, 16]⟩,
  ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_62072

theorem PEqualNP.Outside.L_meta_62072 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9992383647 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62072.C0, PEqualNP.Outside.L_meta_62072.mono,
    PEqualNP.Outside.L_meta_62072.reads, by decide +kernel, by decide +kernel⟩
