import PEqualNP.Defs

-- L-meta-75196: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_75196_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [14, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75196_aux

theorem PEqualNP.Outside.L_meta_75196 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142183 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75196_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75196_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
