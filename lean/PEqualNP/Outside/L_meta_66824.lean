import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66824_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [6, 18]⟩, ⟨.and, [7, 19]⟩, ⟨.and, [8, 17]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [21, 25]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [28, 29]⟩], 30⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42074042405 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66824_aux

theorem PEqualNP.Outside.L_meta_66824 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42074042405 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66824_aux.main
