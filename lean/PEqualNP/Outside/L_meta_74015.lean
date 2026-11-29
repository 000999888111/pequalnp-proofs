import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74015

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [20, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939435 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74015

theorem PEqualNP.Outside.L_meta_74015 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939435 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74015.witness, PEqualNP.Outside.L_meta_74015.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_74015.witness_represents⟩
