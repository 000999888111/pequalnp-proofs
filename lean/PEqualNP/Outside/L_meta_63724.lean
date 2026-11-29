import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63724
-- A circuit of 8 gates, checked here on the 25 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [5, 16]⟩], 17⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_63724

theorem PEqualNP.Outside.L_meta_63724 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227553 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63724.CC, PEqualNP.Outside.L_meta_63724.gatesOk, PEqualNP.Outside.L_meta_63724.back, by decide, by decide +kernel⟩
