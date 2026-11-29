import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71746
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones blocks, (OR of rows) AND (OR of columns), joined by ORs;
OR groups shared by several blocks are built once. -/
def C : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 6]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_71746

open PEqualNP.Outside.L_meta_71746 in
theorem PEqualNP.Outside.L_meta_71746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495554 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
