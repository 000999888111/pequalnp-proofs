import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_72350
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661711 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_72350

theorem PEqualNP.Outside.L_meta_72350 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661711 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_72350.checked
