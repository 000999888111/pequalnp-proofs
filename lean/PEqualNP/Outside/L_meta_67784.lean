import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67784_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [5, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [21, 25]⟩, ⟨.and, [23, 24]⟩, ⟨.and, [19, 26]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [29, 30]⟩, ⟨.or, [27, 31]⟩, ⟨.or, [28, 32]⟩], 33⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67784_aux

theorem PEqualNP.Outside.L_meta_67784 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67784_aux.main
