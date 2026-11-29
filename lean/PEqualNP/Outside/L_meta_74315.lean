import PEqualNP.Defs

-- L-meta-74315: a monotone circuit of 18 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74315_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [24, 19]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74315_aux

theorem PEqualNP.Outside.L_meta_74315 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 23 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32435951 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74315_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74315_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
