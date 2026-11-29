import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74035
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_74035

theorem PEqualNP.Outside.L_meta_74035 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922465 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74035.C0, PEqualNP.Outside.L_meta_74035.mono, PEqualNP.Outside.L_meta_74035.reads, by decide, by decide +kernel⟩
