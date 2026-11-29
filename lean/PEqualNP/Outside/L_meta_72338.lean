import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72338
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_72338

open PEqualNP.Outside.L_meta_72338 in
theorem PEqualNP.Outside.L_meta_72338 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661610 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
