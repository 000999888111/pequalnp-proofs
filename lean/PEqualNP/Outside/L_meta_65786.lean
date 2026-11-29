import PEqualNP.Defs

-- L-meta-65786: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65786_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_65786_aux

theorem PEqualNP.Outside.L_meta_65786 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 17 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395399 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65786_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65786_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
