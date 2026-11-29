import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63066

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771108 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63066

theorem PEqualNP.Outside.L_meta_63066 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771108 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63066.witness, PEqualNP.Outside.L_meta_63066.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63066.witness_represents⟩
