import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76118
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 19]⟩, ⟨.and, [8, 20]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [9, 22]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [10, 24]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [21, 26]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [25, 28]⟩, ⟨.or, [13, 24]⟩, ⟨.and, [11, 30]⟩, ⟨.or, [29, 31]⟩], 32⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64383576644 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_76118

theorem PEqualNP.Outside.L_meta_76118 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64383576644 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_76118.checked
