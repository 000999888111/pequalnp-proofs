import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62052
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 28]⟩], 31⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_62052

open PEqualNP.Outside.L_meta_62052 in
theorem PEqualNP.Outside.L_meta_62052 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28931586861 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
