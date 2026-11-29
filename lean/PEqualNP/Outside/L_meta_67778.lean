import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67778_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [5, 21]⟩, ⟨.and, [1, 22]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [23, 30]⟩], 31⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43467506599 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67778_aux

theorem PEqualNP.Outside.L_meta_67778 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43467506599 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67778_aux.main
