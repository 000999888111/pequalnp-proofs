import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67344
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [7, 18]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [21, 16]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_67344

theorem PEqualNP.Outside.L_meta_67344 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41574713725 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67344.C0, PEqualNP.Outside.L_meta_67344.mono, PEqualNP.Outside.L_meta_67344.reads, by decide, by decide +kernel⟩
