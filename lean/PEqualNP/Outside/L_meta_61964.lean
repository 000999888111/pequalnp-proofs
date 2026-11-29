import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61964
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [0, 18]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [27, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [28, 29]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 30]⟩], 34⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_61964

open PEqualNP.Outside.L_meta_61964 in
theorem PEqualNP.Outside.L_meta_61964 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30961589099 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
