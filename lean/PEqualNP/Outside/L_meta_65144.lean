import PEqualNP.Defs

-- L-meta-65144: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65144_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65144_aux

theorem PEqualNP.Outside.L_meta_65144 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398702 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65144_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65144_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
