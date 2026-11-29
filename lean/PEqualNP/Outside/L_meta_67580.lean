import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67580_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [9, 17]⟩, ⟨.and, [11, 18]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [25, 26]⟩], 27⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43522461999 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67580_aux

theorem PEqualNP.Outside.L_meta_67580 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43522461999 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67580_aux.main
