import PEqualNP.Defs

-- L-meta-65480: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65480_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [5, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_65480_aux

theorem PEqualNP.Outside.L_meta_65480 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356193 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65480_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65480_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
