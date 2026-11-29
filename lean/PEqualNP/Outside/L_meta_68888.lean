import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68888
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [9, 13]⟩,
  ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [1, 2]⟩,
  ⟨GateOp.or, [18, 0]⟩, ⟨GateOp.or, [19, 3]⟩, ⟨GateOp.and, [10, 20]⟩, ⟨GateOp.and, [11, 15]⟩,
  ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [23, 17]⟩, ⟨GateOp.or, [24, 21]⟩,
  ⟨GateOp.or, [25, 22]⟩], 26⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_68888

theorem PEqualNP.Outside.L_meta_68888 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42135803255 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68888.C0, PEqualNP.Outside.L_meta_68888.mono,
    PEqualNP.Outside.L_meta_68888.reads, by decide +kernel, by decide +kernel⟩
