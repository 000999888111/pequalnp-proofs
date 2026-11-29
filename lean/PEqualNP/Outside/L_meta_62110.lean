import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62110
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩], 27⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_62110

open PEqualNP.Outside.L_meta_62110 in
theorem PEqualNP.Outside.L_meta_62110 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66749732358 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
