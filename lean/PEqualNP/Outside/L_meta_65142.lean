import PEqualNP.Defs

-- L-meta-65142: a monotone circuit of 10 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65142_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_65142_aux

theorem PEqualNP.Outside.L_meta_65142 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 10 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398695 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65142_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65142_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
