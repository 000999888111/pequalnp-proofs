import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64722

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323654 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64722

theorem PEqualNP.Outside.L_meta_64722 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323654 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64722.witness, PEqualNP.Outside.L_meta_64722.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64722.witness_represents⟩
