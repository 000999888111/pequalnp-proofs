import PEqualNP.Defs

-- L-meta-64962: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64962_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [8, 15]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [16, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_64962_aux

theorem PEqualNP.Outside.L_meta_64962 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333031 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64962_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64962_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
