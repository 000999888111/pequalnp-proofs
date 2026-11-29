import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63792

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  decide

theorem sz : C.size ≤ 11 := by
  decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235683 (5 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_63792

theorem PEqualNP.Outside.L_meta_63792 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235683 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63792.C, PEqualNP.Outside.L_meta_63792.mono,
   PEqualNP.Outside.L_meta_63792.back, PEqualNP.Outside.L_meta_63792.sz,
   PEqualNP.Outside.L_meta_63792.rep⟩
