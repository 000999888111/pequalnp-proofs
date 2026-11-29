import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67946

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [5, 20]⟩, ⟨GateOp.and, [19, 14]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [6, 24]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.and, [26, 27]⟩, ⟨GateOp.or, [25, 11]⟩, ⟨GateOp.and, [21, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [30, 28]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.and, [14, 2]⟩, ⟨GateOp.and, [33, 29]⟩, ⟨GateOp.or, [35, 32]⟩], 36⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29812314775 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_67946

theorem PEqualNP.Outside.L_meta_67946 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29812314775 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67946.witness, PEqualNP.Outside.L_meta_67946.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_67946.witness_represents⟩
