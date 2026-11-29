import PEqualNP.Defs

-- L-meta-74205: a monotone circuit of 18 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_74205_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [19, 9]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [24, 18]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74205_aux

theorem PEqualNP.Outside.L_meta_74205 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 19 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28105391 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74205_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_74205_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
