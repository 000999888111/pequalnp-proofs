import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61974
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [27, 8]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 28]⟩], 32⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_61974

open PEqualNP.Outside.L_meta_61974 in
theorem PEqualNP.Outside.L_meta_61974 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31501006574 (6 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
