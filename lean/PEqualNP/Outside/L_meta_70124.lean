import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70124

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  decide

theorem sz : C.size ≤ 13 := by
  decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_70124

theorem PEqualNP.Outside.L_meta_70124 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788037 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70124.C, PEqualNP.Outside.L_meta_70124.fan, PEqualNP.Outside.L_meta_70124.back, PEqualNP.Outside.L_meta_70124.sz, PEqualNP.Outside.L_meta_70124.rep⟩
