import PEqualNP.Defs

-- L-meta-65460: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65460_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [6, 18]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65460_aux

theorem PEqualNP.Outside.L_meta_65460 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20355202 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65460_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65460_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
