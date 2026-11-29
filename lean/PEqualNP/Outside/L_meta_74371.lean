import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74371 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808163 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 13]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
