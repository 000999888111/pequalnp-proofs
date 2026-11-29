import PEqualNP.Defs

-- L-meta-76103: a monotone circuit of 16 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76103_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [8, 19]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [10, 22]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [24, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_76103_aux

theorem PEqualNP.Outside.L_meta_76103 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68307526694 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76103_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76103_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
