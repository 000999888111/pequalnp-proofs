import PEqualNP.Defs

-- L-meta-64258: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64258_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64258_aux

theorem PEqualNP.Outside.L_meta_64258 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160771 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64258_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64258_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
