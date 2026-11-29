import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66938_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 17]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [18, 26]⟩, ⟨.or, [21, 27]⟩], 28⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67210840644 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66938_aux

theorem PEqualNP.Outside.L_meta_66938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67210840644 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66938_aux.main
