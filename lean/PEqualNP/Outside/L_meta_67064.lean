import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67064_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [0, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [8, 18]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [14, 23]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 25]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [24, 28]⟩, ⟨.and, [26, 27]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [31, 32]⟩, ⟨.or, [30, 33]⟩, ⟨.or, [29, 34]⟩], 35⟩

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
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29590283525 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67064_aux

theorem PEqualNP.Outside.L_meta_67064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29590283525 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67064_aux.main
