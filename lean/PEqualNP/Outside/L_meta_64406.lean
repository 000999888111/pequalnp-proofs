import PEqualNP.Defs

-- L-meta-64406: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64406_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64406_aux

theorem PEqualNP.Outside.L_meta_64406 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195687 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64406_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64406_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
