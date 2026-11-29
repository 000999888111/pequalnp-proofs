import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66476_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [14, 24]⟩], 25⟩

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
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4033515536 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66476_aux

theorem PEqualNP.Outside.L_meta_66476 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4033515536 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66476_aux.main
