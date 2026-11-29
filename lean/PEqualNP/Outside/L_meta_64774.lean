import PEqualNP.Defs

-- L-meta-64774: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64774_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [8, 17]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64774_aux

theorem PEqualNP.Outside.L_meta_64774 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326722 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64774_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64774_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
