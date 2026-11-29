import PEqualNP.Defs

-- L-meta-74253: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74253_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [3, 19]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74253_aux

theorem PEqualNP.Outside.L_meta_74253 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080995 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74253_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74253_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
