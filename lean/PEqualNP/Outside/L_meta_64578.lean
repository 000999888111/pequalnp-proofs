import PEqualNP.Defs

-- L-meta-64578: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64578_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [17, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64578_aux

theorem PEqualNP.Outside.L_meta_64578 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294977 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64578_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64578_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
