import PEqualNP.Defs

-- L-meta-65016: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65016_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_65016_aux

theorem PEqualNP.Outside.L_meta_65016 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18394337 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65016_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65016_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
