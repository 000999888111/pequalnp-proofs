import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67368
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [25, 10]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 27]⟩], 30⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_67368

open PEqualNP.Outside.L_meta_67368 in
theorem PEqualNP.Outside.L_meta_67368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22814352070 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
