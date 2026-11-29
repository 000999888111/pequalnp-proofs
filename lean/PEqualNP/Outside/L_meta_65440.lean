import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65440

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [4, 19]⟩, ⟨GateOp.and, [16, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352098 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65440

theorem PEqualNP.Outside.L_meta_65440 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352098 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65440.witness, PEqualNP.Outside.L_meta_65440.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65440.witness_represents⟩
