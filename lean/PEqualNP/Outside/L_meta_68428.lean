import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68428

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [19, 4]⟩, ⟨GateOp.and, [20, 10]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [22, 11]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [26, 21]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_68428

theorem PEqualNP.Outside.L_meta_68428 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_68428.witness, PEqualNP.Outside.L_meta_68428.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_68428.witness_represents⟩
