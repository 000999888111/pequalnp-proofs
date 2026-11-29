import PEqualNP.Defs

-- L-meta-65108: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65108_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [11, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65108_aux

theorem PEqualNP.Outside.L_meta_65108 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398438 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65108_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65108_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
