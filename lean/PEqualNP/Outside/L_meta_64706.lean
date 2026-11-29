import PEqualNP.Defs

-- L-meta-64706: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64706_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_64706_aux

theorem PEqualNP.Outside.L_meta_64706 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323554 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64706_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64706_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
