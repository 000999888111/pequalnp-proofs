import PEqualNP.Defs

-- L-meta-65046: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65046_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_65046_aux

theorem PEqualNP.Outside.L_meta_65046 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397378 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65046_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65046_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
