import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_72218
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 17]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [2, 22]⟩, ⟨.and, [11, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658242 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_72218

theorem PEqualNP.Outside.L_meta_72218 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658242 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_72218.checked
