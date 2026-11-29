import PEqualNP.Defs

-- L-meta-64728: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64728_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [11, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64728_aux

theorem PEqualNP.Outside.L_meta_64728 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324546 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64728_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64728_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
