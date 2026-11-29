import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70063_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [11, 19]⟩], 20⟩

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
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9738403 (5 * i.val + j.val)) C :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70063_aux

theorem PEqualNP.Outside.L_meta_70063 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9738403 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70063_aux.main
