import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65286

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [16, 9]⟩,
    ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 19]⟩,
    ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447078 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65286

theorem PEqualNP.Outside.L_meta_65286 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447078 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65286.witness, PEqualNP.Outside.L_meta_65286.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_65286.witness_represents⟩
