import PEqualNP.Defs

-- L-meta-76338: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 36 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_76338_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_76338_aux

theorem PEqualNP.Outside.L_meta_76338 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2696075776 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76338_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_76338_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
