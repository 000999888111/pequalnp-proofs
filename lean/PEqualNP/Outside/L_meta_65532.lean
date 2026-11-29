import PEqualNP.Defs

-- L-meta-65532: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65532_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_65532_aux

theorem PEqualNP.Outside.L_meta_65532 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358369 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65532_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65532_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
