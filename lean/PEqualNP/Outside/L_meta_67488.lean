import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67488_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 19]⟩, ⟨.and, [8, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [10, 20]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [21, 25]⟩, ⟨.or, [23, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52014494886 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67488_aux

theorem PEqualNP.Outside.L_meta_67488 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52014494886 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67488_aux.main
