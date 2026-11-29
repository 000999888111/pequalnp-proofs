import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64700

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [7, 19]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323521 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64700

theorem PEqualNP.Outside.L_meta_64700 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323521 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64700.witness, PEqualNP.Outside.L_meta_64700.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64700.witness_represents⟩
