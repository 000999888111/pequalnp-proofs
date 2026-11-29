import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63388

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [5, 17]⟩], 18⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961185 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63388

theorem PEqualNP.Outside.L_meta_63388 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961185 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63388.witness, PEqualNP.Outside.L_meta_63388.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63388.witness_represents⟩
