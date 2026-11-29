import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67916_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [4, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 23]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [11, 24]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [25, 27]⟩, ⟨.or, [26, 28]⟩], 29⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20311217700 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67916_aux

theorem PEqualNP.Outside.L_meta_67916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20311217700 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67916_aux.main
