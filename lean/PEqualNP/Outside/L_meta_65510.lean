import PEqualNP.Defs

-- L-meta-65510: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65510_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65510_aux

theorem PEqualNP.Outside.L_meta_65510 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20357381 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65510_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65510_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
