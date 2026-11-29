import PEqualNP.Defs

-- L-meta-65526: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65526_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [15, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65526_aux

theorem PEqualNP.Outside.L_meta_65526 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358340 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65526_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65526_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
