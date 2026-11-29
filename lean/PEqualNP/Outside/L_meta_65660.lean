import PEqualNP.Defs

-- L-meta-65660: a monotone circuit of 12 gates found by exact SAT synthesis (CaDiCaL) on the 25 inputs
-- with one row and one column on; Represents and ReadsBack are checked by decide.

namespace PEqualNP.Outside.L_meta_65660_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_65660_aux

theorem PEqualNP.Outside.L_meta_65660 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362371 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65660_aux.circ, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65660_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
