import PEqualNP.Defs

-- L-meta-74283: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74283_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [4, 20]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [22, 19]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74283_aux

theorem PEqualNP.Outside.L_meta_74283 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29083119 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74283_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74283_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
