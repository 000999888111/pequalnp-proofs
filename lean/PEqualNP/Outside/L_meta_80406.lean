import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80406
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [23, 26]⟩, ⟨.or, [25, 27]⟩], 28⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4055833707 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_80406

theorem PEqualNP.Outside.L_meta_80406 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4055833707 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_80406.checked
