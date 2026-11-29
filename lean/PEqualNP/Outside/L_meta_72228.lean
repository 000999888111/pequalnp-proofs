import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_72228
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 17]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658275 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_72228

theorem PEqualNP.Outside.L_meta_72228 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658275 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_72228.checked
