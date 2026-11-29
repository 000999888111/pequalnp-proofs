import PEqualNP.Defs

-- L-meta-65066: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65066_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65066_aux

theorem PEqualNP.Outside.L_meta_65066 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397510 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65066_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65066_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
