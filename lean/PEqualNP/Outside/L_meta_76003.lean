import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76003
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [7, 19]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [14, 21]⟩, ⟨.and, [8, 22]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 24]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [10, 26]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [25, 30]⟩, ⟨.or, [27, 31]⟩, ⟨.or, [28, 32]⟩], 33⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57794331038 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_76003

theorem PEqualNP.Outside.L_meta_76003 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57794331038 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_76003.checked
