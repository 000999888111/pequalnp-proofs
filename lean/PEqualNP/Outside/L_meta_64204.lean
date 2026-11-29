import PEqualNP.Defs

-- L-meta-64204: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64204_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64204_aux

theorem PEqualNP.Outside.L_meta_64204 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129090 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64204_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64204_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
