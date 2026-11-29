import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_71754
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [12, 19]⟩], 20⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495585 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_71754

theorem PEqualNP.Outside.L_meta_71754 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495585 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_71754.checked
