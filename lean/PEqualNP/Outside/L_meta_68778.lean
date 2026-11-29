import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68778_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [9, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [21, 27]⟩], 28⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53324320828 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68778_aux

theorem PEqualNP.Outside.L_meta_68778 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53324320828 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68778_aux.main
