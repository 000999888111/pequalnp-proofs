import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68220
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [13, 6]⟩,
  ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [4, 12]⟩,
  ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 17]⟩,
  ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 19]⟩], 24⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_68220

theorem PEqualNP.Outside.L_meta_68220 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68220.C0, PEqualNP.Outside.L_meta_68220.mono,
    PEqualNP.Outside.L_meta_68220.reads, by decide +kernel, by decide +kernel⟩
