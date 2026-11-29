import PEqualNP.Defs

-- L-meta-75194: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_75194_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [4, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_75194_aux

theorem PEqualNP.Outside.L_meta_75194 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142179 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75194_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75194_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
