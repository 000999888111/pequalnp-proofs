import PEqualNP.Defs

-- L-meta-65464: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65464_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.and, [19, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_65464_aux

theorem PEqualNP.Outside.L_meta_65464 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20355235 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65464_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65464_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
