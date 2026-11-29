import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67188_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [15, 22]⟩, ⟨.or, [3, 23]⟩], 24⟩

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
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8673563617 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67188_aux

theorem PEqualNP.Outside.L_meta_67188 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8673563617 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67188_aux.main
