import PEqualNP.Defs

-- L-meta-76187: a monotone circuit of 20 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76187_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [2, 19]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [21, 12]⟩, ⟨GateOp.and, [3, 22]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [5, 25]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [27, 20]⟩, ⟨GateOp.or, [28, 23]⟩, ⟨GateOp.or, [29, 24]⟩, ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_76187_aux

theorem PEqualNP.Outside.L_meta_76187 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 20 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10350060899 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76187_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76187_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
