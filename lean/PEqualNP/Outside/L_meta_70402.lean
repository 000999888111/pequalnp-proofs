import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70402_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.not, [8]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.not, [21]⟩], 22⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) C :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70402_aux

theorem PEqualNP.Outside.L_meta_70402 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70402_aux.main
