import PEqualNP.Defs

-- L-meta-65126: a monotone circuit of 14 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65126_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_65126_aux

theorem PEqualNP.Outside.L_meta_65126 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398659 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65126_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65126_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
