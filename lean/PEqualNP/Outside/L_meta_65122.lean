import PEqualNP.Defs

-- L-meta-65122: a monotone circuit of 11 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65122_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_65122_aux

theorem PEqualNP.Outside.L_meta_65122 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398657 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65122_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65122_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
