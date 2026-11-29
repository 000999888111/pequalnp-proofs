import PEqualNP.Defs

-- L-meta-76063: a monotone circuit of 17 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76063_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [19, 8]⟩, ⟨GateOp.or, [20, 10]⟩, ⟨GateOp.and, [3, 21]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 23]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [25, 18]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_76063_aux

theorem PEqualNP.Outside.L_meta_76063 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 17 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 157270797 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76063_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76063_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
