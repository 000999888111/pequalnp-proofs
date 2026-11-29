import PEqualNP.Defs

-- L-meta-70075: a monotone circuit of 8 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_70075_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70075_aux

theorem PEqualNP.Outside.L_meta_70075 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 8 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739363 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70075_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70075_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
