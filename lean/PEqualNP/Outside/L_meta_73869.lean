import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73869

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [3, 16]⟩,
    ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [13, 20]⟩,
    ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [22, 24]⟩,
    ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.and, [26, 27]⟩], 28⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690123 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73869

theorem PEqualNP.Outside.L_meta_73869 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690123 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73869.main_aux
