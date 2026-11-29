import PEqualNP.Defs

-- L-meta-70468: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_70468_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_70468_aux

theorem PEqualNP.Outside.L_meta_70468 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065761 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70468_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70468_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
