import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64478
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [3,5]⟩,
  ⟨.or, [9,10]⟩,
  ⟨.or, [6,8]⟩,
  ⟨.or, [4,12]⟩,
  ⟨.and, [11,13]⟩,
  ⟨.or, [1,7]⟩,
  ⟨.or, [0,15]⟩,
  ⟨.or, [6,10]⟩,
  ⟨.or, [2,17]⟩,
  ⟨.and, [16,18]⟩,
  ⟨.or, [14,19]⟩], 20⟩
theorem fanIn : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem ordered : NestedCover.ReadsBack 10 witness := by
  intro j hj
  have small : j < 11 := hj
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
  | k+11 => omega
theorem cells : PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
    Nat.testBit 18288739 (5*i.val+j.val)) witness := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
theorem eleven : witness.size = 11 := by decide
theorem counterexample : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 18288739 (5*i.val+j.val)) C :=
  ⟨witness,fanIn,ordered,eleven.le,cells⟩
end PEqualNP.Outside.L_meta_64478

theorem PEqualNP.Outside.L_meta_64478 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288739 (5 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_64478.counterexample
