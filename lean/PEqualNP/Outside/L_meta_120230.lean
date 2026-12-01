import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120230_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 15]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120230_aux

theorem PEqualNP.Outside.L_meta_120230 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428193 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120230_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120230_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
