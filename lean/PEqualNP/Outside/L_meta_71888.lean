import PEqualNP.Defs

-- L-meta-71888: a monotone circuit of 13 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_71888_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [17, 9]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_71888_aux

theorem PEqualNP.Outside.L_meta_71888 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560289 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71888_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_71888_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
