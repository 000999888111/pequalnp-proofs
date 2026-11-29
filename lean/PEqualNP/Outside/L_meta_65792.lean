import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65792_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [18, 22]⟩], 23⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395427 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_65792_aux

theorem PEqualNP.Outside.L_meta_65792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395427 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_65792_aux.main
