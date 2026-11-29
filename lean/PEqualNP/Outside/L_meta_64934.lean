import PEqualNP.Defs

-- L-meta-64934: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64934_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_64934_aux

theorem PEqualNP.Outside.L_meta_64934 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332866 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64934_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64934_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
