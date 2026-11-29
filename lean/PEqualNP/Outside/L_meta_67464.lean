import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67464_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [4, 21]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 19]⟩, ⟨.and, [5, 17]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [24, 26]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [22, 27]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [30, 31]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30779216339 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67464_aux

theorem PEqualNP.Outside.L_meta_67464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30779216339 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67464_aux.main
