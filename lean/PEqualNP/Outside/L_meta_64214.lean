import PEqualNP.Defs

-- L-meta-64214: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_64214_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [16, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_64214_aux

theorem PEqualNP.Outside.L_meta_64214 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129123 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64214_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64214_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
