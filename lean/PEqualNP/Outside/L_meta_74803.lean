import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_74803
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.not, [18]⟩], 19⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983919 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_74803

theorem PEqualNP.Outside.L_meta_74803 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983919 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_74803.checked
