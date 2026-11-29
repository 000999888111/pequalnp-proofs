import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64608
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones rectangles; each rectangle is (OR of its rows) AND
(OR of its columns), and the rectangles are joined by ORs. -/
def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 21]⟩], 24⟩

theorem mono2 : PEqualNP.MetaComplexity.Monotone2 C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_64608

open PEqualNP.Outside.L_meta_64608 in
theorem PEqualNP.Outside.L_meta_64608 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296035 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
