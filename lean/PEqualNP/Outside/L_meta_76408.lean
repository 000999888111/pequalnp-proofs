import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76408
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [8, 18]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [9, 20]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 22]⟩, ⟨.and, [10, 23]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [11, 25]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [19, 26]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [21, 30]⟩], 31⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14240833978 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_76408

theorem PEqualNP.Outside.L_meta_76408 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14240833978 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_76408.checked
