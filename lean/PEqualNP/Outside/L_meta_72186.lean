import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72186
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [23, 16]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_72186

open PEqualNP.Outside.L_meta_72186 in
theorem PEqualNP.Outside.L_meta_72186 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656362 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
