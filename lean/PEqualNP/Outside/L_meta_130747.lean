import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130747_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 10]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 18]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.and, [19, 23]⟩,
    ⟨.and, [14, 21]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [24, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_130747_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_130747 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130747_aux.witness, ?_, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_130747_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
