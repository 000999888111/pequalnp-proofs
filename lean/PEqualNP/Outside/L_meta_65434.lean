import PEqualNP.Defs

-- L-meta-65434: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65434_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [4, 19]⟩, ⟨GateOp.and, [15, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65434_aux

theorem PEqualNP.Outside.L_meta_65434 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352065 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65434_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65434_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
