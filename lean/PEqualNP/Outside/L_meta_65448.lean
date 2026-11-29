import PEqualNP.Defs

-- L-meta-65448: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65448_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [6, 20]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.or, [15, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65448_aux

theorem PEqualNP.Outside.L_meta_65448 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20354146 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65448_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65448_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
