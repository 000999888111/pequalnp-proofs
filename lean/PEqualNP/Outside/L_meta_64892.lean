import PEqualNP.Defs

-- L-meta-64892: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64892_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [15, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64892_aux

theorem PEqualNP.Outside.L_meta_64892 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331942 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64892_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64892_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
