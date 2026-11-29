import PEqualNP.Defs

-- L-meta-65228: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65228_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_65228_aux

theorem PEqualNP.Outside.L_meta_65228 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444967 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65228_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65228_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
