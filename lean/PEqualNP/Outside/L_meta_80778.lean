import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80778

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.or, [1, 20]⟩, ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6892890194 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80778

theorem PEqualNP.Outside.L_meta_80778 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6892890194 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80778.main_aux
