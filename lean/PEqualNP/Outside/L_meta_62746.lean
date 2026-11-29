import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62746

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706721 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62746

theorem PEqualNP.Outside.L_meta_62746 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706721 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62746.witness, PEqualNP.Outside.L_meta_62746.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62746.witness_represents⟩
