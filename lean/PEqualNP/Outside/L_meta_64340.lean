import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64340
-- A circuit of 8 gates found by exact SAT search (rep5.py), checked here on the 25 one-row-one-column inputs.

def CC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem gatesOk : PEqualNP.MetaComplexity.Monotone2 CC := by
  intro g hg
  simp only [CC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 CC := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_64340

theorem PEqualNP.Outside.L_meta_64340 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193441 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64340.CC, PEqualNP.Outside.L_meta_64340.gatesOk, PEqualNP.Outside.L_meta_64340.back, by decide, by decide +kernel⟩
