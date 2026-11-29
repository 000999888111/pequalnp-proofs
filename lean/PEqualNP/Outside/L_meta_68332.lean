import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68332
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [0,8]⟩,
  ⟨.or, [9,12]⟩,
  ⟨.or, [3,13]⟩,
  ⟨.or, [9,11]⟩,
  ⟨.or, [7,15]⟩,
  ⟨.or, [3,16]⟩,
  ⟨.or, [6,12]⟩,
  ⟨.or, [5,18]⟩,
  ⟨.or, [4,19]⟩,
  ⟨.and, [17,20]⟩,
  ⟨.or, [10,21]⟩,
  ⟨.or, [2,22]⟩,
  ⟨.and, [14,23]⟩,
  ⟨.or, [1,24]⟩], 25⟩
theorem fanIn : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem ordered : NestedCover.ReadsBack 12 witness := by
  intro j hj
  have small : j < 14 := hj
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
  | 12 => decide +kernel
  | 13 => decide +kernel
  | k+14 => omega
theorem correct : PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
    Nat.testBit 8729710586 (6*i.val+j.val)) witness := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.L_meta_68332

theorem PEqualNP.Outside.L_meta_68332 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8729710586 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68332.witness, PEqualNP.Outside.L_meta_68332.fanIn,
    PEqualNP.Outside.L_meta_68332.ordered, by decide, PEqualNP.Outside.L_meta_68332.correct⟩
