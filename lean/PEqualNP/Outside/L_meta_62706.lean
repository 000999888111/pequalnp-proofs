import PEqualNP.Defs

-- L-meta-62706: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_62706_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_62706_aux

theorem PEqualNP.Outside.L_meta_62706 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673955 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62706_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_62706_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
