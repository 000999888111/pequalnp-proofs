import PEqualNP.Defs

-- L-meta-76137: a monotone circuit of 19 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76137_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [7, 18]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [9, 20]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [10, 22]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [24, 4]⟩, ⟨GateOp.and, [11, 25]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [27, 21]⟩, ⟨GateOp.or, [28, 23]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76137_aux

theorem PEqualNP.Outside.L_meta_76137 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 19 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32031668408 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76137_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76137_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
