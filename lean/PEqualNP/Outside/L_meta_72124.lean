import PEqualNP.Defs

-- L-meta-72124: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_72124_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_72124_aux

theorem PEqualNP.Outside.L_meta_72124 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612006 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72124_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_72124_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
