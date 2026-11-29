import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68518

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [21, 9]⟩, ⟨GateOp.or, [22, 10]⟩, ⟨GateOp.and, [20, 23]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [26, 19]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33785695380 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_68518

theorem PEqualNP.Outside.L_meta_68518 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33785695380 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_68518.witness, PEqualNP.Outside.L_meta_68518.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_68518.witness_represents⟩
