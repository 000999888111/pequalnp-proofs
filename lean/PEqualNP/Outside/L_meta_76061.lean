import PEqualNP.Defs

-- L-meta-76061: a monotone circuit of 20 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76061_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [3, 21]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [4, 23]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [5, 25]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [27, 20]⟩, ⟨GateOp.or, [28, 22]⟩, ⟨GateOp.or, [29, 24]⟩, ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_76061_aux

theorem PEqualNP.Outside.L_meta_76061 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 22 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16083475971 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76061_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76061_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
