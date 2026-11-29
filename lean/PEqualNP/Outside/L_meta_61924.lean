import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61924
-- A circuit of 8 gates found by exact SAT search (rep5.py), checked here on the 25 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

theorem gatesOk : PEqualNP.MetaComplexity.FanInTwo CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_61924

theorem PEqualNP.Outside.L_meta_61924 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5377090 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_61924.CC, PEqualNP.Outside.L_meta_61924.gatesOk, PEqualNP.Outside.L_meta_61924.back, by decide, by decide +kernel⟩
