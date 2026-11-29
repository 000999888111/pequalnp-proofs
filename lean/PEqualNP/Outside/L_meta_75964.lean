import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_75964
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [8, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [9, 22]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 24]⟩, ⟨.or, [5, 25]⟩, ⟨.and, [10, 26]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [13, 28]⟩, ⟨.and, [11, 29]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [21, 31]⟩, ⟨.or, [23, 32]⟩, ⟨.or, [27, 33]⟩, ⟨.or, [30, 34]⟩], 35⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65420070795 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_75964

theorem PEqualNP.Outside.L_meta_75964 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65420070795 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_75964.checked
