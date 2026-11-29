import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61970
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [20, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [24, 6]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_61970

open PEqualNP.Outside.L_meta_61970 in
theorem PEqualNP.Outside.L_meta_61970 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21156636082 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
