import PEqualNP.Defs

-- L-meta-70480: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_70480_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70480_aux

theorem PEqualNP.Outside.L_meta_70480 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096385 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70480_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70480_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
