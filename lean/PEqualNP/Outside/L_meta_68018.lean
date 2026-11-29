import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68018

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 5]⟩], 24⟩

theorem witness_mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_68018

theorem PEqualNP.Outside.L_meta_68018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67716441984 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68018.witness,
    PEqualNP.Outside.L_meta_68018.witness_mono,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
