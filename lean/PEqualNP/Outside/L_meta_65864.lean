import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65864_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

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
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421761 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_65864_aux

theorem PEqualNP.Outside.L_meta_65864 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421761 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_65864_aux.main
