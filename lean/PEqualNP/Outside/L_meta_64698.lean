import PEqualNP.Defs

-- L-meta-64698: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64698_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64698_aux

theorem PEqualNP.Outside.L_meta_64698 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323489 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64698_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64698_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
