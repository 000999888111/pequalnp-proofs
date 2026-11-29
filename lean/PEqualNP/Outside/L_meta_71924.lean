import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71924_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [7, 13]⟩,
    ⟨GateOp.or, [8, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [2, 16]⟩,
    ⟨GateOp.and, [12, 17]⟩], 18⟩

theorem legal : FanInTwo witness := by
  intro gate member
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_71924_aux

theorem PEqualNP.Outside.L_meta_71924 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561127 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_71924_aux.witness, PEqualNP.Outside.L_meta_71924_aux.legal, by decide, by decide, by decide +kernel⟩
