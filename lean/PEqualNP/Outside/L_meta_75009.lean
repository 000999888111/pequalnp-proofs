import PEqualNP.Defs

-- L-meta-75009: a monotone circuit of 7 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_75009_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [15, 4]⟩], 16⟩

end PEqualNP.Outside.L_meta_75009_aux

theorem PEqualNP.Outside.L_meta_75009 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742625 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75009_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75009_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
