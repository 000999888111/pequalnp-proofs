import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70412
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [4, 11]⟩,
  ⟨.and, [10, 5]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [16, 8]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.or, [20, 17]⟩], 21⟩

theorem fanIn : FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ordered : NestedCover.ReadsBack 10 witness := by
  intro j hj
  have small : j < 12 := hj
  match j with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | k+12 => omega

theorem correct : PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
    Nat.testBit 15999139 (5 * i.val + j.val)) witness := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

end PEqualNP.Outside.L_meta_70412

theorem PEqualNP.Outside.L_meta_70412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15999139 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_70412.witness, PEqualNP.Outside.L_meta_70412.fanIn,
    PEqualNP.Outside.L_meta_70412.ordered, by decide, PEqualNP.Outside.L_meta_70412.correct⟩
