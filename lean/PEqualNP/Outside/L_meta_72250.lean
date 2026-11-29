import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72250
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [5, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_72250

open PEqualNP.Outside.L_meta_72250 in
theorem PEqualNP.Outside.L_meta_72250 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658377 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
