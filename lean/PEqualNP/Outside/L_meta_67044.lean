import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67044_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [6, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [4, 20]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [1, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [21, 25]⟩, ⟨.or, [5, 26]⟩], 27⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68155826122 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67044_aux

theorem PEqualNP.Outside.L_meta_67044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68155826122 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67044_aux.main
