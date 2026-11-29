import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67074
-- A circuit of 18 gates, checked here on the 36 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_67074

theorem PEqualNP.Outside.L_meta_67074 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31557400624 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67074.CC, PEqualNP.Outside.L_meta_67074.gatesOk, PEqualNP.Outside.L_meta_67074.back, by decide, by decide +kernel⟩
