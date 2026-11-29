import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_72130
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [16, 25]⟩], 26⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612014 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_72130

theorem PEqualNP.Outside.L_meta_72130 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612014 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_72130.checked
