import PEqualNP.Defs

-- L-meta-65378: a monotone circuit of 9 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65378_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_65378_aux

theorem PEqualNP.Outside.L_meta_65378 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290593 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65378_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65378_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
