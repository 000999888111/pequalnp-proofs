import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67190_aux

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [14, 7]⟩,
        ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [16, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [18, 9]⟩,
        ⟨GateOp.and, [1, 19]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [23, 9]⟩, ⟨GateOp.and, [4, 24]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [26, 20]⟩,
        ⟨GateOp.or, [27, 22]⟩, ⟨GateOp.or, [28, 25]⟩ ]
    output := 29 }

theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem sz : C.size ≤ 18 := by decide

set_option maxRecDepth 10000 in
theorem rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3088014211 (6 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_67190_aux

theorem PEqualNP.Outside.L_meta_67190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3088014211 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67190_aux.C, PEqualNP.Outside.L_meta_67190_aux.mono,
    PEqualNP.Outside.L_meta_67190_aux.back, PEqualNP.Outside.L_meta_67190_aux.sz,
    PEqualNP.Outside.L_meta_67190_aux.rep⟩
