import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_75974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [4, 22]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [18, 25]⟩, ⟨.or, [21, 26]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [24, 28]⟩], 29⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20123876415 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_75974

theorem PEqualNP.Outside.L_meta_75974 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20123876415 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_75974.checked
