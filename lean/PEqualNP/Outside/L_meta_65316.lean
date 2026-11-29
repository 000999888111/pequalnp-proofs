import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65316_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [18, 22]⟩], 23⟩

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
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447271 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_65316_aux

theorem PEqualNP.Outside.L_meta_65316 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447271 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_65316_aux.main
