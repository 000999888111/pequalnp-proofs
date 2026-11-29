import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66544
-- A circuit of 20 gates, checked here on the 36 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [0, 20]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_66544

theorem PEqualNP.Outside.L_meta_66544 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47653016167 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66544.CC, PEqualNP.Outside.L_meta_66544.gatesOk, PEqualNP.Outside.L_meta_66544.back, by decide, by decide +kernel⟩
