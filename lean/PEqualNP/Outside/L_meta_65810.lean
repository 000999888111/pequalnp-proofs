import PEqualNP.Defs

-- L-meta-65810: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65810_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_65810_aux

theorem PEqualNP.Outside.L_meta_65810 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20416545 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65810_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65810_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
