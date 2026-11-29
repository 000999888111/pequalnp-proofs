import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64752

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324706 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64752

theorem PEqualNP.Outside.L_meta_64752 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324706 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64752.witness, PEqualNP.Outside.L_meta_64752.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64752.witness_represents⟩
