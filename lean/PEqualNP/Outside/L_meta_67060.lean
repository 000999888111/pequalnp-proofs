import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67060_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [1, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [14, 21]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [17, 20]⟩, ⟨.and, [19, 24]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64627457913 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67060_aux

theorem PEqualNP.Outside.L_meta_67060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64627457913 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67060_aux.main
