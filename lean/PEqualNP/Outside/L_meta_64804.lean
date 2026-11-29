import PEqualNP.Defs

-- L-meta-64804: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64804_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [12, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64804_aux

theorem PEqualNP.Outside.L_meta_64804 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327748 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64804_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64804_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
