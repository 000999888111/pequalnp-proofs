import PEqualNP.Defs

-- L-meta-76066: a monotone circuit of 17 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76066_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [4, 20]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [5, 22]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [24, 18]⟩, ⟨GateOp.or, [25, 19]⟩, ⟨GateOp.or, [26, 21]⟩, ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_76066_aux

theorem PEqualNP.Outside.L_meta_76066 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 19 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15423850636 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76066_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76066_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
