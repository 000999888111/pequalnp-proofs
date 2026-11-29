import PEqualNP.Defs

-- L-meta-65116: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65116_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65116_aux

theorem PEqualNP.Outside.L_meta_65116 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398534 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65116_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65116_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
