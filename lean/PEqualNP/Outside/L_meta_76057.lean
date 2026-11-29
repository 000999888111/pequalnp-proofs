import PEqualNP.Defs

-- L-meta-76057: a monotone circuit of 16 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76057_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.and, [7, 18]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [9, 20]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_76057_aux

theorem PEqualNP.Outside.L_meta_76057 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 17 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29021278723 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76057_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76057_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
