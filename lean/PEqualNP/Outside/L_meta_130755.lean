import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130755

def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [11, 2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.and, [12, 17]⟩,
    ⟨.or, [7, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.not, [24]⟩,
    ⟨.or, [23, 25]⟩], 26⟩

theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel

theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel

theorem upperSize : upperCircuit.size ≤ 15 := by
  decide +kernel

theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 2901559154 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_130755

open PEqualNP.Outside.L_meta_130755 in
theorem PEqualNP.Outside.L_meta_130755 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2901559154 (6 * i.val + j.val)) C)) := by
  exact ⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩
