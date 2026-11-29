import PEqualNP.Defs

-- L-meta-65462: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65462_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [8, 19]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.and, [18, 21]⟩, ⟨GateOp.or, [17, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65462_aux

theorem PEqualNP.Outside.L_meta_65462 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20355203 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65462_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65462_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
