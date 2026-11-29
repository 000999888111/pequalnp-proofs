import PEqualNP.Defs

-- L-meta-65490: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65490_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_65490_aux

theorem PEqualNP.Outside.L_meta_65490 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356259 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65490_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65490_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
