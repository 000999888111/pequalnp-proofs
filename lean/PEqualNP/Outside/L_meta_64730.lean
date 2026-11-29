import PEqualNP.Defs

-- L-meta-64730: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64730_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_64730_aux

theorem PEqualNP.Outside.L_meta_64730 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324577 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64730_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64730_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
