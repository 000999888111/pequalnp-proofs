import PEqualNP.Defs

-- L-meta-64904: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64904_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.and, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64904_aux

theorem PEqualNP.Outside.L_meta_64904 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332098 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64904_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64904_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
