import PEqualNP.Defs

-- L-meta-74899: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74899_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.and, [4, 21]⟩, ⟨GateOp.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74899_aux

theorem PEqualNP.Outside.L_meta_74899 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74899_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74899_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
