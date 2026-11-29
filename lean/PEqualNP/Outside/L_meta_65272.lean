import PEqualNP.Defs

-- L-meta-65272: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65272_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_65272_aux

theorem PEqualNP.Outside.L_meta_65272 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446981 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65272_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65272_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
