import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70463
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones blocks, (OR of rows) AND (OR of columns), joined by ORs;
OR groups shared by several blocks are built once. -/
def C : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [15, 5]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_70463

open PEqualNP.Outside.L_meta_70463 in
theorem PEqualNP.Outside.L_meta_70463 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032998 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
