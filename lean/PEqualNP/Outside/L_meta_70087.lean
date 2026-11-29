import PEqualNP.Defs

-- L-meta-70087: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_70087_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70087_aux

theorem PEqualNP.Outside.L_meta_70087 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739491 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70087_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70087_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
