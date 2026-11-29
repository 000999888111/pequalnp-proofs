import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65774_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [5, 15]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 24]⟩], 25⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395301 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_65774_aux

theorem PEqualNP.Outside.L_meta_65774 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395301 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_65774_aux.main
