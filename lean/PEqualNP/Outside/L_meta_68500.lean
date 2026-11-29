import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68500

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [6, 14]⟩,
    ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [16, 23]⟩, ⟨GateOp.or, [20, 24]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [10, 28]⟩, ⟨GateOp.or, [27, 29]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54043616885 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68500

theorem PEqualNP.Outside.L_meta_68500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54043616885 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68500.main_aux
