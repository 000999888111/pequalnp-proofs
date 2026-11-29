import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68262

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [10, 16]⟩,
    ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [7, 20]⟩,
    ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.and, [15, 24]⟩,
    ⟨GateOp.and, [19, 22]⟩, ⟨GateOp.or, [14, 28]⟩, ⟨GateOp.or, [21, 27]⟩, ⟨GateOp.or, [25, 30]⟩,
    ⟨GateOp.or, [26, 29]⟩, ⟨GateOp.and, [31, 32]⟩], 33⟩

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
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55415291803 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68262

theorem PEqualNP.Outside.L_meta_68262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55415291803 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68262.main_aux
