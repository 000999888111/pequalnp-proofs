import PEqualNP.Defs

-- L-meta-76133: a monotone circuit of 19 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76133_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [5, 24]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [26, 19]⟩, ⟨GateOp.or, [27, 21]⟩, ⟨GateOp.or, [28, 23]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76133_aux

theorem PEqualNP.Outside.L_meta_76133 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 22 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66122031917 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76133_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76133_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
