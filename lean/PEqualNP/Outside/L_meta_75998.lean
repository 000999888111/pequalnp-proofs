import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_75998
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [2, 21]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 28]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [25, 30]⟩, ⟨.or, [27, 31]⟩], 32⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41763142711 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_75998

theorem PEqualNP.Outside.L_meta_75998 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41763142711 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_75998.checked
