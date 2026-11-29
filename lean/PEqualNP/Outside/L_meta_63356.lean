import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63356
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_63356

theorem PEqualNP.Outside.L_meta_63356 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895618 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63356.C0, PEqualNP.Outside.L_meta_63356.mono, PEqualNP.Outside.L_meta_63356.reads, by decide, by decide +kernel⟩
