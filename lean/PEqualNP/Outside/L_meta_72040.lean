import PEqualNP.Defs

-- L-meta-72040: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_72040_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 17]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [9, 19]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_72040_aux

theorem PEqualNP.Outside.L_meta_72040 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607819 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72040_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_72040_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
