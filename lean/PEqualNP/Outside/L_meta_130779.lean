import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130779

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [17, 15]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [18, 21]⟩,
    ⟨.or, [13, 19]⟩,
    ⟨.or, [14, 23]⟩,
    ⟨.or, [22, 20]⟩,
    ⟨.not, [24]⟩,
    ⟨.or, [25, 26]⟩], 27⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
theorem witBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by
  decide +kernel

theorem witSize : wit.size ≤ 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 4996053884 (6 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_130779

theorem PEqualNP.Outside.L_meta_130779 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4996053884 (6 * i.val + j.val)) C)) := by
  exact ⟨PEqualNP.Outside.L_meta_130779.wit, PEqualNP.Outside.L_meta_130779.witFan, PEqualNP.Outside.L_meta_130779.witBack, PEqualNP.Outside.L_meta_130779.witNot, PEqualNP.Outside.L_meta_130779.witSize, PEqualNP.Outside.L_meta_130779.witRep⟩
