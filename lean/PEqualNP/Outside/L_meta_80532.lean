import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80532

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [2, 19]⟩, ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [14, 23]⟩, ⟨GateOp.or, [13, 24]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [4, 26]⟩,
    ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [22, 27]⟩, ⟨GateOp.or, [5, 29]⟩, ⟨GateOp.or, [1, 22]⟩,
    ⟨GateOp.or, [20, 28]⟩, ⟨GateOp.and, [25, 32]⟩, ⟨GateOp.and, [21, 31]⟩, ⟨GateOp.and, [30, 31]⟩,
    ⟨GateOp.or, [33, 34]⟩, ⟨GateOp.or, [35, 36]⟩], 37⟩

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
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17042749091 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80532

theorem PEqualNP.Outside.L_meta_80532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17042749091 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80532.main_aux
