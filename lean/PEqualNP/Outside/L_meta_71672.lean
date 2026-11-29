import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71672_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 15]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [8, 17]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem legal : FanInTwo witness := by
  intro gate member
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_71672_aux

theorem PEqualNP.Outside.L_meta_71672 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430309 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_71672_aux.witness, PEqualNP.Outside.L_meta_71672_aux.legal, by decide, by decide, by decide +kernel⟩
