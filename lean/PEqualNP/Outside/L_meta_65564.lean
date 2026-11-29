import PEqualNP.Defs

-- L-meta-65564: a monotone circuit of 15 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65564_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [7, 20]⟩, ⟨GateOp.or, [15, 21]⟩, ⟨GateOp.and, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_65564_aux

theorem PEqualNP.Outside.L_meta_65564 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359394 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65564_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65564_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
