import PEqualNP.Defs

-- L-meta-70481: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_70481_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70481_aux

theorem PEqualNP.Outside.L_meta_70481 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096387 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70481_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70481_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
