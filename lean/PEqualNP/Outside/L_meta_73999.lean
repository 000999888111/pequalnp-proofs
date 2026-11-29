import PEqualNP.Defs

-- L-meta-73999: a monotone circuit of 16 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_73999_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [4, 20]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [22, 16]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_73999_aux

theorem PEqualNP.Outside.L_meta_73999 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 18 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73999_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73999_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
