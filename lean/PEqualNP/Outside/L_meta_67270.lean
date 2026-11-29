import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67270

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.or, [5, 24]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.and, [21, 26]⟩], 27⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51858441587 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67270

theorem PEqualNP.Outside.L_meta_67270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51858441587 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67270.main_aux
