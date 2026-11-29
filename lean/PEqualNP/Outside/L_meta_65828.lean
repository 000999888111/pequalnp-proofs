import PEqualNP.Defs

-- L-meta-65828: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65828_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_65828_aux

theorem PEqualNP.Outside.L_meta_65828 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419682 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65828_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65828_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
