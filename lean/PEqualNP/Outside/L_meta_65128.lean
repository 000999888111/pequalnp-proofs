import PEqualNP.Defs

-- L-meta-65128: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65128_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [15, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65128_aux

theorem PEqualNP.Outside.L_meta_65128 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398662 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65128_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65128_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
