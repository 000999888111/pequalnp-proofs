import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67358

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.and, [15, 22]⟩,
    ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [23, 26]⟩,
    ⟨GateOp.and, [21, 24]⟩, ⟨GateOp.or, [1, 27]⟩, ⟨GateOp.or, [25, 29]⟩, ⟨GateOp.or, [28, 30]⟩], 31⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58943721470 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67358

theorem PEqualNP.Outside.L_meta_67358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58943721470 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67358.main_aux
