import PEqualNP.Defs

-- L-meta-64686: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64686_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64686_aux

theorem PEqualNP.Outside.L_meta_64686 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18321505 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64686_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64686_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
