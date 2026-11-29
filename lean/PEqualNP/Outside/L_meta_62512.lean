import PEqualNP.Defs

-- L-meta-62512: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_62512_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_62512_aux

theorem PEqualNP.Outside.L_meta_62512 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9635873 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62512_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_62512_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
