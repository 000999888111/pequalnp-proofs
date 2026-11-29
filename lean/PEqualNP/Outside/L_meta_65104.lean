import PEqualNP.Defs

-- L-meta-65104: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65104_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65104_aux

theorem PEqualNP.Outside.L_meta_65104 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398434 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65104_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65104_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
